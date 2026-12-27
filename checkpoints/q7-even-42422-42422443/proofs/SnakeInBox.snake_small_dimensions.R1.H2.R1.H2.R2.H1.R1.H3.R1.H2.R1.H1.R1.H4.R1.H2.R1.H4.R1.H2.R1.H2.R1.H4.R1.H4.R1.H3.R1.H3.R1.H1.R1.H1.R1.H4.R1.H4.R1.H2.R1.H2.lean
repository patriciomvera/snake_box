import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s37407 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359083) (lf 7969822190140798730272) (lf 548869)) (node (lf 3288670245) (lf 9298276000423524368428) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1135032458745249878) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 8560009903114404757516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 1135001673023848492) (lf 1153022670817132582) (lf 1006739467)) (node (lf 26941189316623) (lf 102260219002934) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369429) (lf 1022413881966198798) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 8117288046444081840142) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 125353251864654) (lf 891817192441036862) (lf 14161191059)) (node (lf 12684927125) (lf 1035930175722340410) (lf 12684927125) (lf 12684927125)) (node (lf 1585320401323098144) (lf 140752723378208) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 141304157634800) (lf 7010510426915794632724) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 12819112091) (lf 131950321844336) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969377509408) (lf 9298276018015710412876) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8855486620552901755048) (lf 1022431477910601798) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 8117423158830949711894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3375481) (lf 1153025968949411872) (lf 1597579)) (node (lf 8560118009301034123428) (lf 8855274920576303972398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1117019159478976608) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419347121) (lf 7231952416195958210572) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 81000834017446539126980612) (lf 1116988374025961518) (lf 7231952435987167510576) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 6443089974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 1022421578950361108) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 936852086116188174) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 84023517546404981246148614) (lf 131950321729620) (lf 140751985410136) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1135009369000951866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 130307766132901) (lf 1022424878693253158) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 1044938477575929876) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 94563234922540) (lf 1564815) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 125351037239374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 5460875833932270125068) (lf 1941731) (lf 1941731)) (node (lf 3293509) (lf 6494001596149522546714) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3359103) (lf 8560280130087163756576) (lf 188423)) (node (lf 6862972516324592599178) (lf 1135002771931119662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1135032458879664228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 1153029266142167052) (lf 974947) (lf 974947))) (node (node (lf 11745239183) (lf 131950321729590) (lf 7674701315354766327856) (lf 11745239183)) (node (lf 91882494582086001678942224) (lf 136347495612470) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564262040) (lf 1022424877619511318) (lf 14564262040) (lf 14564262040)) (node (lf 9445854497302812360888) (lf 5903633724897170210836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563877015) (lf 9060728918) (lf 8560262135479863541828) (lf 14563877015)) (node (lf 11585104751532957843482) (lf 112155823816780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135805324288167) (lf 124807187726392) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375389) (lf 5903651740395191353366) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 918828890439909420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 6443155540) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645)) (node (lf 3162451) (lf 140750106083354) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1187975) (lf 94566926155820) (lf 7674701308757696561188) (lf 1187975)) (node (lf 130304007577765) (lf 1035923578652721198) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 1022408384273760268) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007157) (lf 1153002877996924942) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 936852088934760504) (lf 11879456911)) (node (lf 3959840803) (lf 1117024657037197366) (lf 3959840803) (lf 3959840803)) (node (lf 6510321749) (lf 1022435873004388378) (lf 6510321749) (lf 6510321749)) (node (lf 141304224522429) (lf 6125039689778361270292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627467) (lf 1080989263820882020) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 1035940071327055948) (lf 4228341815) (lf 4228341815)) (node (lf 62129454227529) (lf 120958896332892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391789) (lf 7305658333195195957270) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 1080958476085805100) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1135033558256894036) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 846761401736445964) (lf 7584211047) (lf 7584211047)) (node (lf 3408225) (lf 846768000148488224) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 882808891795603488) (lf 286739)) (node (lf 7046832169) (lf 918829986595913774) (lf 7046832169) (lf 7046832169)) (node (lf 1663115) (lf 1117024657037197398) (lf 1663115) (lf 1663115)) (node (lf 13577312605488242360368) (lf 6494001588452941152268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403029131) (lf 95666437537838) (lf 7231979452087373643814) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1116994970222805046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 1022425976594284558) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 846767998940528654) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 138547391594574) (lf 1044939579771912254) (lf 12013756563)) (node (lf 1098981675520901284) (lf 102260353433658) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 827491) (lf 124807187562532) (lf 827491) (lf 827491)) (node (lf 3326211) (lf 7010555462912068419604) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 138547525828732) (lf 1319063) (lf 1319063)) (node (lf 175925618933792) (lf 6443139150) (lf 175925618933792) (lf 175925618933792)) (node (lf 909421) (lf 140752723689542) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 1153040261929697302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 1153029267484344352) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 918829986730311726) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1135039055815114848) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789224625) (lf 936852085981970444) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 918813498284261508) (lf 95666572345390) (lf 8560118009296671146032) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 138546787237942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769431) (lf 1022435872601735188) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 7969849201842958352398) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797335) (lf 138547525812308) (lf 8560181067388035842110) (lf 2214797335)) (node (lf 3825655849) (lf 1080966172667281466) (lf 3825655849) (lf 3825655849)) (node (lf 9003074085041039229092) (lf 1022438072832983078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 8117423157731438084116) (lf 3260687) (lf 3260687))) (node (node (lf 6509830169) (lf 1026915279751790636) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 138546787385422) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 7010402336126691033100) (lf 1958091) (lf 1958091)) (node (lf 3227975) (lf 846773497304055834) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3473791) (lf 8560036937906308562980) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1026916379263664174) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12322920481182758551622) (lf 1117019159881777254) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111830139851395718072385586) (lf 1153035863212032012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 8456159237) (lf 7969876242132420296752) (lf 1140973581)) (node (lf 132503030849681) (lf 126450683084854) (lf 132503030849681) (lf 132503030849681)) (node (lf 136354006106264) (lf 1022438071759241238) (lf 136354006106264) (lf 136354006106264)) (node (lf 9445854496202495295672) (lf 8117243013746342936596) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416458905) (lf 126452897726560) (lf 1153035867104346182) (lf 12416458905)) (node (lf 103916399648923) (lf 1135019264605536332) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805189808295) (lf 1022431476971077688) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178789) (lf 8117261029244364079126) (lf 3178789) (lf 3178789))) (node (node (lf 10773096719422698307588) (lf 1080958476085739564) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 126457260597382) (lf 125351037239380) (lf 126457260597382) (lf 126457260597382)) (node (lf 7315497005) (lf 8117234002149041668108) (lf 7315497005) (lf 7315497005)) (node (lf 3473749) (lf 1153025968546758682) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1187973) (lf 94564442800133) (lf 1153042461892509732) (lf 1187973)) (node (lf 103915460010125) (lf 95665968119854) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912656949392) (lf 1022421578413490188) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566565) (lf 1153003977508569102) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940557) (lf 102263642112058) (lf 7674701319752812838968) (lf 14026940557)) (node (lf 12550824099) (lf 136347898544182) (lf 12550824099) (lf 12550824099)) (node (lf 68725718556749) (lf 1022407286104293408) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139544861982818492) (lf 7010483405318030360596) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1812111373) (lf 125353252077668) (lf 1812111373) (lf 1812111373)) (node (lf 8523341879) (lf 112158642454604) (lf 8523341879) (lf 8523341879)) (node (lf 108807751488355205487591464) (lf 1022424880303865918) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408175) (lf 7010555464011580047382) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120685952419553286) (lf 1026915279752134700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 131949851967572) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 8117261023746805940236) (lf 8523735143) (lf 8523735143)) (node (lf 3539297) (lf 8117315077937450762272) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 990895282852692000) (lf 1138821)) (node (lf 12416524455) (lf 1135002771930923054) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 136347898544214) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 846773496364531724) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476787339) (lf 95666437734446) (lf 1153025969352065062) (lf 11476787339)) (node (lf 97318524510351) (lf 112155958018102) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632852) (lf 1022399588717477908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 7010555459613533536270) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704458261) (lf 8926265428) (lf 140750643232836) (lf 5704458261)) (node (lf 1098981675520786580) (lf 1080966172667183162) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1859779) (lf 1022435873675477028) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 7231952420594004721684) (lf 3383707) (lf 3383707))) (node (node (lf 12819062935) (lf 783720898397323308) (lf 12819062935) (lf 12819062935)) (node (lf 13624713411) (lf 8456405070) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 140752723771472) (lf 909411) (lf 909411)) (node (lf 3440961) (lf 6789122479731647971354) (lf 3440961) (lf 3440961)))) (node (node (node (lf 303109) (lf 3219847) (lf 1153030366995988512) (lf 303109)) (node (lf 11611234467) (lf 8855355985369596788782) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 138546921832544) (lf 121509793800333) (lf 121509793800333)) (node (lf 8892402629997261095088) (lf 140750105968652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1171471) (lf 8926167094) (lf 891816092124102704) (lf 1171471)) (node (lf 3288719405) (lf 125351037141046) (lf 3288719405) (lf 3288719405)) (node (lf 66526426865737) (lf 1022401787874983958) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641238745) (lf 1153030365788028942) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825410069) (lf 6443155463) (lf 1153035866567475262) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 9150611983537613340730) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892455) (lf 124807187660848) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 1153030366190682132) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 837764094328520748) (lf 6509830161) (lf 6509830161)) (node (lf 1026930679425286276) (lf 1117019159478976590) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1663147) (lf 5682263784414951669772) (lf 1663147) (lf 1663147)) (node (lf 3375437) (lf 846777895350632474) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 783720902088310828) (lf 8117360116132747804708) (lf 204817)) (node (lf 97318390292645) (lf 95665968021550) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1135039055949430896) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 1153042460281896972) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 8117504237917893689392) (lf 2214731789)) (node (lf 1080961229026328744) (lf 8456503350) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832787659) (lf 1022407285701640218) (lf 14832787659) (lf 14832787659)) (node (lf 2072701) (lf 6493947549655459119124) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 138546787385351) (lf 8560280156475442823248) (lf 1269787)) (node (lf 846779546229620890) (lf 1026932871938080844) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870067985174806694) (lf 140752723574840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 846764700942467094) (lf 3309861) (lf 3309861))) (node (node (lf 11342749859) (lf 1026915279752036396) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 138546787385428) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 5903633720499123699724) (lf 16175177901) (lf 16175177901)) (node (lf 3473751) (lf 1153040262198132762) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253521) (lf 1026915281966759980) (lf 8117360117232259432486) (lf 1253521)) (node (lf 6936768500368374268044) (lf 1035923580263383086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 7010456380421731205134) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 7969876246530466807864) (lf 1204243)) (node (lf 12416606357) (lf 918836584336949306) (lf 12416606357) (lf 12416606357)) (node (lf 16980353229) (lf 124807187529760) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832075838) (lf 7969714097152671875092) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6241394709) (lf 1135033558861054054) (lf 6241394709) (lf 6241394709)) (node (lf 69823216705583) (lf 1117004865827766348) (lf 69823216705583) (lf 69823216705583)) (node (lf 136905372803303) (lf 1044959920871243838) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 7969822184643240591382) (lf 3260721) (lf 3260721))) (node (node (lf 1035920284480454790) (lf 1135001672419639340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 125351037239382) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 6789122472035066576908) (lf 8523735087) (lf 8523735087)) (node (lf 3457381) (lf 7010555469509138186272) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 7674701306558673305632) (lf 1138823)) (node (lf 15637749925) (lf 837765193840148526) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 1117018059967332448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347177) (lf 8117360102938608271372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7453250302387237781643) (lf 1035923580733145134) (lf 8117540261217354580006) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1135019264605519926) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 1022408384810631188) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 1153018271159943182) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 125351037140999) (lf 990906279848018000) (lf 1237015)) (node (lf 31339772698647) (lf 102261024538682) (lf 31339772698647) (lf 31339772698647)) (node (lf 64328208785445) (lf 1022413883576811558) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260681) (lf 882808890990297108) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 9150368781461153497132) (lf 1564827) (lf 1564827)) (node (lf 8338874188302428700867) (lf 131948912230478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007659) (lf 140751984681048) (lf 1007659) (lf 1007659)) (node (lf 3178821) (lf 7969714100451206758426) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3441021) (lf 1153035864554209312) (lf 1351813)) (node (lf 12550791339) (lf 95663283617838) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 9298240002412830916708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 8117423153333391573004) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 9060483126) (lf 1044938479454978096) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 8456405046) (lf 3288702993) (lf 3288702993)) (node (lf 103972048106303450790821912) (lf 1022413882503069718) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141303956185273) (lf 8117540248023215046670) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5973155865) (lf 136347495612423) (lf 1153049060707205182) (lf 5973155865)) (node (lf 1531963) (lf 1080966173606936634) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 1022435874480783408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 1153040261795479572) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 918828887621337132) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 131949851967566) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 6493920523659648335884) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 936852086921494554) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 8117396144929766834212) (lf 598041)) (node (lf 95119232770189) (lf 1116988373153267758) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 1022399588180606988) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 6124985643284297842702) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1026922978682372154) (lf 8560280138883256778800) (lf 5436088337)) (node (lf 1080961228892078224) (lf 1080990361923141686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 120960373571738) (lf 124807187480602) (lf 120960373571738) (lf 120960373571738)) (node (lf 1711436586065690716) (lf 7969687075554907602964) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550627467) (lf 8456503303) (lf 1153049062720471132) (lf 12550627467)) (node (lf 139100906021037) (lf 1135019264605585484) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 124807858847814) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227943) (lf 8117288050842128351254) (lf 3227943) (lf 3227943))) (node (node (lf 15369347237) (lf 1135001672419541036) (lf 15369347237) (lf 15369347237)) (node (lf 5973286981) (lf 1117018059967332436) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 5903651734897633214476) (lf 16980484301) (lf 16980484301)) (node (lf 3293529) (lf 7010501426313609642016) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646745) (lf 1080958476085460999) (lf 7305739406784581795878) (lf 1646745)) (node (lf 8707709974640019669132) (lf 1116988373556199470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470386349580669698066) (lf 1022398488803180558) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2007269) (lf 846764700405596174) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 112159112544332) (lf 1153040264211398712) (lf 5570224147)) (node (lf 12685090965) (lf 918836587021303866) (lf 12685090965) (lf 12685090965)) (node (lf 53332555735073) (lf 1022431475360464928) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304157634800) (lf 6493992585651732906004) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1279072873855795212) (lf 126452897923174) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 4228325425) (lf 1035940072937799756) (lf 4228325425) (lf 4228325425)) (node (lf 136905372803273) (lf 1022435875822960708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178809) (lf 990895282181603350) (lf 3178809) (lf 3178809))) (node (node (lf 2751782949) (lf 8855473077860397006892) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 138546787385430) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7305631306099873546252) (lf 16040911023) (lf 16040911023)) (node (lf 3457383) (lf 1153018272367902752) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 8117396142730743578656) (lf 155659)) (node (lf 3825541157) (lf 1116987274044571692) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 1080990361923141718) (lf 1679563) (lf 1679563)) (node (lf 13577312605488510992432) (lf 1153009474932572172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812045835) (lf 1135001673158066220) (lf 855787294433984550) (lf 1812045835)) (node (lf 34637904994319) (lf 102260353220662) (lf 34637904994319) (lf 34637904994319)) (node (lf 46734814781461) (lf 1022418280012775438) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 8560009904213916385294) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 125353386082382) (lf 936853188714823742) (lf 10403111059)) (node (lf 16443220133) (lf 1080966172667134010) (lf 16443220133) (lf 16443220133)) (node (lf 1585320401323032608) (lf 1022408385884373028) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162371) (lf 8117315071340380995604) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1135043454465704056) (lf 1319067) (lf 1319067)) (node (lf 175926021652528) (lf 1117004866230616140) (lf 175926021652528) (lf 175926021652528)) (node (lf 9150634525732254580904) (lf 1022435875957178438) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440955) (lf 1153025968278323222) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3408249) (lf 7674728328156437577760) (lf 1335443)) (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1135033558256894048) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057660081) (lf 8117396131735627300876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112711552835723) (lf 1135002772535476270) (lf 7674674293757002055728) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 126450682937398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 1022424877485293588) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956299993) (lf 990895281644732430) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 83573018345606) (lf 136348368306260) (lf 140752253845596) (lf 83573018345606)) (node (lf 93696104730989123407757334) (lf 102263037804602) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705812644037) (lf 1022425978204897318) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162383) (lf 140750106034196) (lf 3162383) (lf 3162383))) (node (node (lf 855771900466610318) (lf 94563637575724) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681115941660810297348) (lf 126450683084878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941707) (lf 5903597691702104670220) (lf 1941707) (lf 1941707)) (node (lf 3342661) (lf 7010510430214329516058) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3383707) (lf 1153042461624074272) (lf 319495)) (node (lf 1417261) (lf 95665967972398) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 9298240003512342544486) (lf 44535523139599) (lf 44535523139599)) (node (lf 974931) (lf 8117459182130410602508) (lf 974931) (lf 974931))) (node (node (lf 11745222795) (lf 136348368306230) (lf 7969849220534656024624) (lf 11745222795)) (node (lf 97318524526737) (lf 138546787303478) (lf 97318524526737) (lf 97318524526737)) (node (lf 16644776088) (lf 1022425977131155478) (lf 16644776088) (lf 16644776088)) (node (lf 9445854497302812229816) (lf 6789077440436839301140) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805780629) (lf 125353251864672) (lf 1153040265016705092) (lf 10805780629)) (node (lf 11585104749883086422042) (lf 112155958034508) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108608413863) (lf 1022421581366280248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391773) (lf 6125012669280108625942) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 94563637772332) (lf 1351717) (lf 1351717)) (node (lf 109964519030918) (lf 131948912230484) (lf 109964519030918) (lf 109964519030918)) (node (lf 7315693613) (lf 7305577262904345001996) (lf 7315693613) (lf 7315693613)) (node (lf 3375445) (lf 7674701303260138422298) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253511) (lf 94563637493767) (lf 8560145024297365651492) (lf 1253511)) (node (lf 103915728511117) (lf 1080959575597514798) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178579145) (lf 1022413881831981068) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389599349) (lf 6124994650483552600078) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940559) (lf 1135009369739460666) (lf 972880885953790008) (lf 14026940559)) (node (lf 1532083) (lf 1135039055815114806) (lf 1532083) (lf 1532083)) (node (lf 68725987057741) (lf 1022438072027676698) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609204256988) (lf 6493974571253223391252) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2214813717) (lf 1117018060839911524) (lf 2214813717) (lf 2214813717)) (node (lf 4228341807) (lf 1080976068271849548) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642281) (lf 124809335242844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 7674593214670058078230) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 1116987273641639980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 126452293746772) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 7010456379322219577356) (lf 8523751535) (lf 8523751535)) (node (lf 3440993) (lf 7010510433512864399392) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 891816091050360864) (lf 548883)) (node (lf 7046897705) (lf 95663283421230) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1135039055815114838) (lf 1679437) (lf 1679437)) (node (lf 13577312604388730732592) (lf 7010510422517748121612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476770955) (lf 95666571755566) (lf 7674701309857208188966) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1135009369000722486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 1022431474152505358) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 8117315068041846112270) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 9060728910) (lf 140750240579646) (lf 14161240211)) (node (lf 1098981675520901268) (lf 102261024522298) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 843875) (lf 1022421580024102948) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 8117360107336654782484) (lf 3416479) (lf 3416479))) (node (node (lf 12819112079) (lf 783720896786710572) (lf 12819112079) (lf 12819112079)) (node (lf 1597507) (lf 131948912214094) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 1022435876628267088) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 8560280124589605617686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3506553) (lf 7674737335355692335136) (lf 1089541)) (node (lf 3959775267) (lf 918829987132964910) (lf 3959775267) (lf 3959775267)) (node (lf 130306960662733) (lf 131949851967584) (lf 130306960662733) (lf 130306960662733)) (node (lf 141303419117745) (lf 972880883000999948) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7527046280383705464964) (lf 102263507337270) (lf 1153022671488221232) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 8456355894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348761) (lf 1022438071625023508) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775325369) (lf 8117423154432903200782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410071) (lf 8926511188) (lf 1153030369009254462) (lf 3825410071)) (node (lf 3825655833) (lf 1116994970223116346) (lf 3825655833) (lf 3825655833)) (node (lf 8707908163813707907236) (lf 1044959919260631078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326223) (lf 1153025968144105492) (lf 3326223) (lf 3326223))) (node (node (lf 270353) (lf 1135001672419295276) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 8456503374) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958059) (lf 7674485122781442850828) (lf 1958059) (lf 1958059)) (node (lf 3260743) (lf 7010555466210603302938) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3506559) (lf 846773497975144484) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1080959575597416494) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12322920481182758551566) (lf 1135033558391292006) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 8117540246923703418892) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 8926511158) (lf 1153029268558086192) (lf 2214731791)) (node (lf 132503030833321) (lf 131948912312374) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810643) (lf 1044959918186889238) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 1153003977911222292) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 136347495694343) (lf 8560262136579375169606) (lf 14563942553)) (node (lf 105015911211163) (lf 112158642389068) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394310) (lf 1022435875017654328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 1153006177068728342) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 94566456344620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457193447558) (lf 126450683084884) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177957) (lf 8559955859918876213260) (lf 16175177957) (lf 16175177957)) (node (lf 3490133) (lf 8117504225823265783834) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253509) (lf 94566926254124) (lf 6789194543922755797030) (lf 1253509)) (node (lf 130304812884133) (lf 9150611976940543574062) (lf 130304812884133) (lf 130304812884133)) (node (lf 131955422757008) (lf 1022424876948422668) (lf 131955422757008) (lf 131955422757008)) (node (lf 8389566549) (lf 5903651735997144842254) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879587985) (lf 112159112200268) (lf 7969849224932702535736) (lf 11879587985)) (node (lf 12550824083) (lf 138546921832502) (lf 12550824083) (lf 12550824083)) (node (lf 6241820749) (lf 1022408385615937568) (lf 6241820749) (lf 6241820749)) (node (lf 1720444884832141422) (lf 7231844334202947633172) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6241345557) (lf 125352782102535) (lf 6241345557) (lf 6241345557)) (node (lf 8523341871) (lf 1026932871938179148) (lf 8523341871) (lf 8523341871)) (node (lf 108807751488355205353373736) (lf 1022431477373730878) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440943) (lf 1153018271696814102) (lf 3440943) (lf 3440943))) (node (node (lf 127005338427555) (lf 1035922479141093420) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1135043453861691476) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1153006176397639692) (lf 7449927759) (lf 7449927759)) (node (lf 3375461) (lf 8560036935707285307424) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1044938478381236256) (lf 1204357)) (node (lf 15637749927) (lf 95665967775790) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 138546921832534) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303419363537) (lf 7010555458514021908492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13624270987) (lf 95666437783598) (lf 8117450189224807006246) (lf 13624270987)) (node (lf 105015240155303) (lf 112156629106742) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726246480931749908) (lf 1022401787740766228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16645021926) (lf 7674638246268285353998) (lf 16645021926) (lf 16645021926))) (node (node (lf 10182981044251920580612) (lf 6443139079) (lf 990900782289879110) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 1116994970223018042) (lf 31339772796967) (lf 31339772796967)) (node (lf 1859747) (lf 1022438072698765348) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 8117396136133673811988) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 783720898799976492) (lf 1269911) (lf 1269911)) (node (lf 14161584323) (lf 6443155534) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 990910671921840216) (lf 909387) (lf 909387)) (node (lf 3473729) (lf 846764701210902554) (lf 3473729) (lf 3473729)))) (node (node (node (lf 565253) (lf 3375485) (lf 7969930276531855818784) (lf 565253)) (node (lf 12550774955) (lf 9298077843139431333934) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 8855473108646722584676) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107209818288) (lf 7231979437793722482700) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 43433863553039) (lf 8926183478) (lf 936852088397889584) (lf 43433863553039)) (node (lf 62125695688749) (lf 131948912214070) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426865689) (lf 1022405086409916438) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641238713) (lf 7969930266636251168782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972893717) (lf 125353386082390) (lf 8117540274411494113342) (lf 5972893717)) (node (lf 16711622825) (lf 1026922978078392378) (lf 16711622825) (lf 16711622825)) (node (lf 57731273252903) (lf 1022421580829409328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 8117504222524730900500) (lf 3326229) (lf 3326229))) (node (node (lf 10805772432) (lf 837764094462738476) (lf 10805772432) (lf 10805772432)) (node (lf 1026932878448541828) (lf 1135033558256894030) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071986468854513834) (lf 5903624713299868942348) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3457357) (lf 8117396139432208695322) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 783720896249823239) (lf 1153018272636338212) (lf 335889)) (node (lf 103915728511147) (lf 95663954772014) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192783) (lf 1135043453995942008) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 1153049057351761932) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 102263507550266) (lf 1153035865627951152) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 1117018059967332406) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728715) (lf 1022408385213284378) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 846761402273316884) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959644179) (lf 138547525812320) (lf 1153042464845299792) (lf 3959644179)) (node (lf 855786745484361882) (lf 1035940071327039564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 104466221916222) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 7010483406417541988374) (lf 3326245) (lf 3326245))) (node (node (lf 11611185315) (lf 1035922479140995116) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 8456503380) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 6124994649384040972300) (lf 16980484325) (lf 16980484325)) (node (lf 3490135) (lf 1153042461221421082) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384593) (lf 1035922481221517356) (lf 8560081975002093977638) (lf 1384593)) (node (lf 8707709976289488486564) (lf 9298239972726016966702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1022438071088152588) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 8117261024846317568014) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1080976069681348684) (lf 1153029269094957112) (lf 1543675923)) (node (lf 12685041813) (lf 918836585008037946) (lf 12685041813) (lf 12685041813)) (node (lf 16913244364) (lf 1022421579755667488) (lf 16913244364) (lf 16913244364)) (node (lf 14093884496544902529086) (lf 8117288049742616723476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6241394701) (lf 1135033558995271782) (lf 6241394701) (lf 6241394701)) (node (lf 69823216672815) (lf 1135019264605683788) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789404841) (lf 140752723623998) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 1153022669743390742) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583082487942) (lf 94566456492076) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 126450683084886) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 846764700271378444) (lf 7449731119) (lf 7449731119)) (node (lf 3506533) (lf 7674638256163890004000) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 7969849211738563002400) (lf 1204359)) (node (lf 12416589993) (lf 837765193974366254) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1135032458745249888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057856721) (lf 1153018271025725452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1155085) (lf 1035923580867362862) (lf 8560280133385698639910) (lf 1155085)) (node (lf 131404458762415) (lf 112158642372662) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419557713788998) (lf 1022413882368851988) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164280) (lf 8117396132835138928654) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 47832447000599) (lf 125353386082388) (lf 1044949475376562256) (lf 47832447000599)) (node (lf 65424767508503) (lf 1035930175722405946) (lf 65424767508503) (lf 65424767508503)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 936852086518841364) (lf 3293449) (lf 3293449))) (node (node (lf 12819030159) (lf 9297942734051098345516) (lf 12819030159) (lf 12819030159)) (node (lf 1613893) (lf 136347495612494) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 140752723837016) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 8117288053041151606810) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3473789) (lf 8117540257918819696672) (lf 1613957)) (node (lf 11745452171) (lf 95663954706478) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1080989263351119972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 1153025967607234572) (lf 958563) (lf 958563))) (node (node (lf 9961593105863934074886) (lf 125353251864630) (lf 140750106263600) (lf 9961593105863934074886)) (node (lf 7583703085) (lf 6443155510) (lf 7583703085) (lf 7583703085)) (node (lf 103972048137830297584074776) (lf 1022418280549646358) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956054201) (lf 1153040261392826382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268893333) (lf 138546787303429) (lf 7969930296323065118788) (lf 10268893333)) (node (lf 32439015923739) (lf 9298276008120105762874) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407277777095) (lf 1022438073504071728) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277079) (lf 8560280123490093989908) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 918828887755554860) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1135043453861691470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 6789068428839538032652) (lf 7584194637) (lf 7584194637)) (node (lf 3244369) (lf 972880883940524058) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598057) (lf 837764097751072812) (lf 855787294299766820) (lf 598057)) (node (lf 103915460059277) (lf 1135002771931185198) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 1022401787203895308) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 6493920524759159963662) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035930177802911802) (lf 1153042462697816112) (lf 5436219409)) (node (lf 1466419) (lf 1117019159478976566) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 1022424877887946778) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 8117261028144852451348) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 9060728928) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 112158642438220) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642343) (lf 124808529936464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 1153009475603660822) (lf 3260711) (lf 3260711))) (node (node (lf 8412490009117514285188) (lf 94566456393772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1135032458745249876) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 6125012663782550487052) (lf 16980484269) (lf 16980484269)) (node (lf 3342681) (lf 8117306070738196004896) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646761) (lf 1080958477629521964) (lf 7674674288259443916838) (lf 1646761)) (node (lf 8707709976289488437388) (lf 1135002772065714222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1022399588314824718) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7010483402019495477262) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 112159246762060) (lf 8560280143281303289912) (lf 10134659219)) (node (lf 12416491669) (lf 102260219166778) (lf 12416491669) (lf 12416491669)) (node (lf 53332287299617) (lf 1022435873407041568) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249042680) (lf 7231862348601457147924) (lf 17249042680) (lf 17249042680))) (node (node (lf 1279072873855746060) (lf 1135039055815114757) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 4228325409) (lf 9150666036628746534988) (lf 4228325409) (lf 4228325409)) (node (lf 136905372803241) (lf 1022438074846249028) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277113) (lf 140750106050582) (lf 3277113) (lf 3277113))) (node (node (lf 3288670247) (lf 1035922480751755308) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 8456503382) (lf 5302231115) (lf 5302231115)) (node (lf 131957436235950) (lf 7674566187574735667212) (lf 131957436235950) (lf 131957436235950)) (node (lf 3211625) (lf 846777895753285664) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286731) (lf 3457387) (lf 1153022670414479392) (lf 286731)) (node (lf 7046766629) (lf 1135001672554086444) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1135033558256894038) (lf 13758980235) (lf 13758980235)) (node (lf 111225344864161882050265136) (lf 7231862344203410636812) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812062219) (lf 94566926499884) (lf 936852087726800934) (lf 1812062219)) (node (lf 34637770711055) (lf 102261024309302) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133264076869) (lf 124807187382286) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 126450682937349) (lf 972881985733853246) (lf 12013723795)) (node (lf 16443023509) (lf 1116994970222968890) (lf 16443023509) (lf 16443023509)) (node (lf 1585320401054597152) (lf 1022413883442593828) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195139) (lf 1153012774004375572) (lf 3195139) (lf 3195139))) (node (node (lf 10805764239) (lf 136348368355448) (lf 10805764239) (lf 10805764239)) (node (lf 175926021652512) (lf 1135019264740130892) (lf 175926021652512) (lf 175926021652512)) (node (lf 9150666052579047833768) (lf 1022438074980466758) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473723) (lf 8117450180428713984022) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3424633) (lf 7969876233336327274528) (lf 1597587)) (node (lf 3154485291) (lf 9297996778346138517550) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 126452293746784) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419314385) (lf 1153022669072302092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 112711552868493) (lf 1135002772669693998) (lf 7969822198936891752496) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 131948912164918) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426882133) (lf 1022425976996937748) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299961) (lf 140750105985038) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1253401) (lf 136347495596039) (lf 140753059151976) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 1026922976333529146) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 128108474179749) (lf 1022431475763118118) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 94563771793452) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 131948912312398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941675) (lf 6124958620587021942796) (lf 1941675) (lf 1941675)) (node (lf 3162439) (lf 8117315074638915878938) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3408255) (lf 1153049058693939232) (lf 581639)) (node (lf 26941055082509) (lf 95663283666990) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 1080990362862747750) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 7969930265536739541004) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 138547391594550) (lf 8117423173124600873008) (lf 783705509597364358)) (node (lf 132503030849709) (lf 8456421430) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354006106264) (lf 1022431474689376278) (lf 136354006106264) (lf 136354006106264)) (node (lf 9187586568371679461560) (lf 7010438369321756573716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393365) (lf 125353386082400) (lf 1153042464039993412) (lf 12416393365)) (node (lf 105016045559979) (lf 112156629123148) (lf 105016045559979) (lf 105016045559979)) (node (lf 135805726941351) (lf 1022424879901212728) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490077) (lf 846761402407534614) (lf 3490077) (lf 3490077))) (node (node (lf 55528357404707) (lf 94563771990060) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035937878814244998) (lf 138546787303508) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 7674512144379207122956) (lf 8389501005) (lf 8389501005)) (node (lf 3391829) (lf 7969849208440028119066) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1384583) (lf 94567060373548) (lf 1153025969217847332) (lf 1384583)) (node (lf 130304812916909) (lf 1116988373153349678) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178579089) (lf 1022418279878557708) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131109) (lf 7305586271203111387150) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715085) (lf 102263037575173) (lf 990895284463304760) (lf 10805715085)) (node (lf 1466531) (lf 131949851967542) (lf 1466531) (lf 1466531)) (node (lf 6510321741) (lf 1044959918455324698) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609204256956) (lf 6789122476433113088020) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 2214813709) (lf 1135032458745249797) (lf 2214813709) (lf 2214813709)) (node (lf 8523341883) (lf 1117004865827684428) (lf 8523341883) (lf 8523341883)) (node (lf 108807456308923179341512744) (lf 127558584074344) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522861) (lf 1153012774138593302) (lf 3522861) (lf 3522861))) (node (node (lf 88859811084653856798556166) (lf 1135001672419557420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1117024657037197396) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 7674539165976971395084) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 7674593220167616217120) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 936852087324147744) (lf 548899)) (node (lf 11342766245) (lf 95663954509870) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 131949851967574) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363561) (lf 8117315066942334484492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624254603) (lf 837765197128482862) (lf 7969849215037097885734) (lf 13624254603)) (node (lf 97318524510375) (lf 102263037575222) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632900) (lf 1044959917650018318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 9060401236) (lf 936856487249707076) (lf 7748434236364146507923)) (node (lf 1098979476094877844) (lf 1026922976333430842) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 1153018271562596372) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 6862972516317008347180) (lf 1319055) (lf 1319055)) (node (lf 4765294659) (lf 136347495596110) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 1022438075651555408) (lf 1007725) (lf 1007725)) (node (lf 3375425) (lf 6125039693076896153626) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3539321) (lf 7969885240535582031904) (lf 106501)) (node (lf 3959775243) (lf 918829987267182638) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 1135043453861691488) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464107210014928) (lf 990895281510514700) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 918828891447050372) (lf 112159112134710) (lf 855787295105073200) (lf 918828891447050372)) (node (lf 1450033) (lf 5772050486) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1044959918052671508) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283625) (lf 1153025967741452302) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5972893719) (lf 9060728916) (lf 7969930293024530235454) (lf 5972893719)) (node (lf 8120639543) (lf 1135009369001033786) (lf 8120639543) (lf 8120639543)) (node (lf 9003056068993060733092) (lf 140752723427366) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178773) (lf 1153029266679037972) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 94566456148012) (lf 6509830161) (lf 6509830161)) (node (lf 918844288368394372) (lf 1117018059967332430) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 8117206980551277395980) (lf 1859787) (lf 1859787)) (node (lf 3293511) (lf 8117360110635189665818) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 3539327) (lf 7010555471708161441828) (lf 1630343)) (node (lf 11068532857727317475340) (lf 1116988373153251374) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 9298276037806919712880) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1153040261258608652) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 8456159239) (lf 1153030368069730352) (lf 3288473615)) (node (lf 132503030833297) (lf 136347495694390) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810635) (lf 140752723296278) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 5903651739295679725588) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 138546787385349) (lf 8560262142076933308496) (lf 14564139161)) (node (lf 855787295844221098) (lf 112155958083660) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9076870068535266394278) (lf 1022438074040942648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 6125039690877872898070) (lf 3227941) (lf 3227941))) (node (node (lf 10773348921001831055364) (lf 94563772039212) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 131948912312404) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 1153002877862707212) (lf 16980517101) (lf 16980517101)) (node (lf 3359063) (lf 1153035864151556122) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384581) (lf 94564442800135) (lf 846773498109362214) (lf 1384581)) (node (lf 130303739076749) (lf 1026916381008625710) (lf 130303739076749) (lf 130303739076749)) (node (lf 131955422724240) (lf 1022425976460066828) (lf 131955422724240) (lf 131955422724240)) (node (lf 7852564565) (lf 6125012664882062114830) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027071633) (lf 1026932874152804428) (lf 8117423177522647384120) (lf 14027071633)) (node (lf 12685090995) (lf 918836583800078394) (lf 12685090995) (lf 12685090995)) (node (lf 8389369941) (lf 1022413883174158368) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 7305631310497920057364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6241345549) (lf 125353386295396) (lf 6241345549) (lf 6241345549)) (node (lf 34638576148527) (lf 1035940071327137868) (lf 34638576148527) (lf 34638576148527)) (node (lf 132506789404901) (lf 1022435875420307518) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457327) (lf 846777895082197014) (lf 3457327) (lf 3457327))) (node (node (lf 783718705347707014) (lf 1080958476085887020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 136347898544212) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 6125039685380314759180) (lf 7449927727) (lf 7449927727)) (node (lf 3391845) (lf 1153012774809681952) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 140750106132512) (lf 1335429)) (node (lf 11879653541) (lf 7527109347266800336942) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1035953265466703968) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419363505) (lf 7231916387398939181068) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11476885643) (lf 95666572017710) (lf 7969930279830390702118) (lf 11476885643)) (node (lf 97318524477583) (lf 1026932871938015286) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400518164) (lf 1022405086275698708) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 7969786151448175050766) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 9060483156) (lf 140750777450566) (lf 10268876947)) (node (lf 34638441930791) (lf 1135009369000935482) (lf 34638441930791) (lf 34638441930791)) (node (lf 1876069) (lf 1044959919126413348) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1153022669609173012) (lf 3211529) (lf 3211529))) (node (node (lf 12819062927) (lf 783720898934194220) (lf 12819062927) (lf 12819062927)) (node (lf 13624729795) (lf 125351037157454) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 1022438076188426328) (lf 909355) (lf 909355)) (node (lf 3522881) (lf 7010483408616565243930) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3391869) (lf 8117504229121800667168) (lf 1155205)) (node (lf 11611234443) (lf 918829989951537198) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 9150621013826612281444) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818464106941382832) (lf 7674701295563557027852) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9961448974183116652550) (lf 9060401206) (lf 972880885416919088) (lf 9961448974183116652550)) (node (lf 7583703087) (lf 136347495596086) (lf 7583703087) (lf 7583703087)) (node (lf 66526963769417) (lf 1022407285433204758) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641107641) (lf 8117504219226196017166) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825475609) (lf 126450683002885) (lf 1153040264614051902) (lf 3825475609)) (node (lf 16711622809) (lf 1035930177333149754) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798918) (lf 1022424879364341808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 1153035863748902932) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 837764095133827116) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 1117024657037197390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 1153022670011826202) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 783720902222528556) (lf 7010591500505180471332) (lf 598033)) (node (lf 97318390292621) (lf 1026916379263680558) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412305) (lf 1022395190134030348) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023635) (lf 5682263785514463297550) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 102263641866298) (lf 8117540266714912718896) (lf 5435957261)) (node (lf 1080961229026328720) (lf 1135032458745249846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728667) (lf 1022413882771505178) (lf 1728667) (lf 1728667)) (node (lf 1711436586065756268) (lf 7010456383720266088468) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627475) (lf 8456503301) (lf 8560280160873489334360) (lf 12550627475)) (node (lf 12685107373) (lf 1080976068271833164) (lf 12685107373) (lf 12685107373)) (node (lf 62129454243941) (lf 124807321976894) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 7674566193072293806102) (lf 3162407) (lf 3162407))) (node (node (lf 15369281699) (lf 1080958476085788716) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 1035953265466703956) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 7010438364923710062604) (lf 15906676941) (lf 15906676941)) (node (lf 3178841) (lf 1153049058291286042) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646737) (lf 1035922481355735084) (lf 1153018272770555942) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1080959576537169966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 1044959917515800588) (lf 5704933443) (lf 5704933443)) (node (lf 16980549861) (lf 1153006176531857422) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 1117004866700378188) (lf 1153035866164822072) (lf 1812111379)) (node (lf 12013838485) (lf 8855355991966666555450) (lf 12013838485) (lf 12013838485)) (node (lf 53332555800657) (lf 1022424878290599968) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224751857) (lf 8560009907512451268628) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6241296397) (lf 126452293746693) (lf 6241296397) (lf 6241296397)) (node (lf 12819325103) (lf 112158642536524) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803301) (lf 1022425980218163268) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 855787293360242710) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583015338118) (lf 8855464070661142249516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 131948912312406) (lf 15638143177) (lf 15638143177)) (node (lf 16175194343) (lf 7010483400919983849484) (lf 16175194343) (lf 16175194343)) (node (lf 3408231) (lf 7969786161343779700768) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 8117423164328507850784) (lf 1204363)) (node (lf 15637815465) (lf 837765194645454894) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 125352782102624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057856689) (lf 846777894411108364) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3020038157) (lf 1080959577006932014) (lf 846777896827027504) (lf 3020038157)) (node (lf 131403519221903) (lf 5637783606) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788950) (lf 1022418280415428628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466033208) (lf 1153022669206519822) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10256632912558071889926) (lf 126450682986501) (lf 140751448539216) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 1080966172667199546) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678076773038304280612) (lf 124807187578918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 972880883537870868) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 783720901618548780) (lf 1237135) (lf 1237135)) (node (lf 55531042086981) (lf 138546787303502) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133264657432618) (lf 1044959922884509788) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 1153009475872096282) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3506557) (lf 8560262115688654241824) (lf 1105927)) (node (lf 12550758563) (lf 1035923578652573742) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 9298276031209849946212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 7305793435686459179020) (lf 958547) (lf 958547))) (node (node (lf 9961593105863866925062) (lf 126452763508790) (lf 7231979457584931782704) (lf 9961593105863866925062)) (node (lf 7583703081) (lf 126450683002934) (lf 7583703081) (lf 7583703081)) (node (lf 103972048137830297449857048) (lf 124807187447830) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 8560280120191559106574) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780631) (lf 138547391594582) (lf 8560226106682844512324) (lf 10805780631)) (node (lf 11585104751532957909034) (lf 1116994970625966138) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407277777063) (lf 1044959919931719728) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293463) (lf 1153042460818767892) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 918828888426643500) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 136347898544206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 846758103201513484) (lf 7584194605) (lf 7584194605)) (node (lf 3293521) (lf 990895282450038810) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79791760605869320014184452) (lf 918828890909671468) (lf 936852087592583204) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 95665968037934) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 1022405085738827788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 7010429358823966933006) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 1080966174076698682) (lf 1153049059767681072) (lf 9731956877)) (node (lf 3959873587) (lf 1135033558256894006) (lf 3959873587) (lf 3959873587)) (node (lf 53332555767885) (lf 1022425977399590938) (lf 53332555767885) (lf 53332555767885)) (node (lf 1711436585663037532) (lf 8559982885914686996500) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1532059) (lf 1035953267547095140) (lf 1532059) (lf 1532059)) (node (lf 138551150198956) (lf 112156629188684) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243913) (lf 118759873077336) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 8117306065240637866006) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 94564443144236) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 125352782102612) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 6493947545257412608012) (lf 15906480301) (lf 15906480301)) (node (lf 3318163) (lf 1153011675298037792) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 1116987274514333740) (lf 8117396146029278461990) (lf 7379454317793767374980)) (node (lf 1433647) (lf 918836583665713206) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1022401787338113038) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 9060384846) (lf 1153042463234687032) (lf 10403094675)) (node (lf 16443187365) (lf 102260353384506) (lf 16443187365) (lf 16443187365)) (node (lf 1585320401323098192) (lf 1022438072430329888) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249042672) (lf 8117306064141126238228) (lf 17249042672) (lf 17249042672))) (node (node (lf 10805797015) (lf 1135039056419192944) (lf 10805797015) (lf 10805797015)) (node (lf 4228259873) (lf 9298239989218691383372) (lf 4228259873) (lf 4228259873)) (node (lf 9150666052579048063176) (lf 1044959921273897028) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309881) (lf 7674701301061115166742) (lf 3309881) (lf 3309881))) (node (node (lf 3825541159) (lf 9298239971626505338924) (lf 3825541159) (lf 3825541159)) (node (lf 5302214723) (lf 1035953265466703958) (lf 5302214723) (lf 5302214723)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 7010591498306157215776) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548875) (lf 3285391) (lf 855787294031331360) (lf 548875)) (node (lf 3825606697) (lf 837765192095285294) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 126452293746774) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510795824) (lf 8117306059743079727116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 94567060717612) (lf 140750106181670) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1080966172666970166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076821) (lf 1022424877082640398) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 1153011674090078222) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 126452897726542) (lf 990896384243367998) (lf 14161207443)) (node (lf 846777896962130068) (lf 102263037739066) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12986944727638820388896) (lf 1022418281489170468) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260675) (lf 846773496901402644) (lf 3260675) (lf 3260675))) (node (node (lf 12819112087) (lf 138547391611004) (lf 12819112087) (lf 12819112087)) (node (lf 175926021586976) (lf 5772050510) (lf 175926021586976) (lf 175926021586976)) (node (lf 9150666052578913616040) (lf 1044959921408114758) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3449251) (lf 8117450185926272122912) (lf 1597603)) (node (lf 3959791659) (lf 837765196658720814) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 1117024657037197408) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419314353) (lf 855787292689154060) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 774698310208405636) (lf 95666438127662) (lf 8117396151526836600880) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 136347495546934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 1022431474555158548) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 7674701296663068655630) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677910037) (lf 138547391594580) (lf 1153029269497610302) (lf 1677910037)) (node (lf 1515577) (lf 1035930175722487866) (lf 1515577) (lf 1515577)) (node (lf 9003074085041039229124) (lf 1022435873809694758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303))) (node (node (lf 270361) (lf 94564442882092) (lf 270361) (lf 270361)) (node (lf 112713432342723) (lf 136347495694414) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958115) (lf 6493893502061884063756) (lf 1958115) (lf 1958115)) (node (lf 3211591) (lf 1153012774407028762) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 3441023) (lf 7010510435711887654948) (lf 1171591)) (node (lf 11068262641749675245580) (lf 95663954755630) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 43435743043599) (lf 9298276032309361573990) (lf 43435743043599) (lf 43435743043599)) (node (lf 811059) (lf 8117504218126684389388) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 138547525812278) (lf 1153025970023153712) (lf 1187857)) (node (lf 132503030849705) (lf 125351037239350) (lf 132503030849705) (lf 132503030849705)) (node (lf 136354006106264) (lf 1022435872735952918) (lf 136354006106264) (lf 136354006106264)) (node (lf 9445854497302006923448) (lf 7969669061156398088212) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14563877013) (lf 126450683084805) (lf 7969930297422576746566) (lf 14563877013)) (node (lf 105016045559963) (lf 1080976068271784012) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143297191) (lf 1022425979412856888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522845) (lf 7010456384819777716246) (lf 3522845) (lf 3522845))) (node (node (lf 55528357437477) (lf 94564443078700) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 8456421460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 7969660049559096819724) (lf 8389500973) (lf 8389500973)) (node (lf 3424597) (lf 8117423161029972967450) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646727) (lf 94566926172204) (lf 8560280132286187012132) (lf 1646727)) (node (lf 130304007577741) (lf 1135002771931267118) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422757064) (lf 124807187365900) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121131093) (lf 8117243010447808053262) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456909) (lf 102263507894330) (lf 140750106329144) (lf 11879456909)) (node (lf 1466515) (lf 1135043453861691446) (lf 1466515) (lf 1466515)) (node (lf 8389402717) (lf 140752723329050) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609204125884) (lf 846764700808249364) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6241394715) (lf 1135032459349426276) (lf 6241394715) (lf 6241394715)) (node (lf 4228309039) (lf 1135019264605601868) (lf 4228309039) (lf 4228309039)) (node (lf 108807751456828358694338600) (lf 17181728956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 846773497035620374) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 94566456410156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1135039055815114836) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 7969687071156861091852) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 7969741125347505913888) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 972880884343177248) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1116988373153005614) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 1135043453861691478) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507192074449) (lf 1153012773467504652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 918829990421299246) (lf 8117423167627042734118) (lf 10403045515)) (node (lf 105015240155307) (lf 112155823800374) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762089264516544363790356) (lf 140752723230734) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 846773496498749454) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 6443139077) (lf 990899682778251332) (lf 1220629)) (node (lf 1098981675118133396) (lf 1035930175722389562) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 846777894947979284) (lf 3547567) (lf 3547567))) (node (node (lf 1564833) (lf 7527055302971760164908) (lf 1564833) (lf 1564833)) (node (lf 13356277955) (lf 138546787287118) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 6493974574551758274586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3187075) (lf 8117459193125526880288) (lf 172037)) (node (lf 11745468587) (lf 918829987938271278) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 136347898544224) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107210014896) (lf 1044938477039058956) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 918828891648401540) (lf 8926117942) (lf 882808892869345328) (lf 918828891648401540)) (node (lf 26941189365801) (lf 6443139126) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287332377) (lf 140752723279892) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956283577) (lf 1153029266276384782) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214797333) (lf 6443155461) (lf 8117504245614475083838) (lf 2214797333)) (node (lf 8120639513) (lf 102263037886522) (lf 8120639513) (lf 8120639513)) (node (lf 9003074083391570215076) (lf 1022418282294476848) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195157) (lf 8117459186528457113620) (lf 3195157) (lf 3195157))) (node (node (lf 794657) (lf 837764093925867564) (lf 794657) (lf 794657)) (node (lf 8412634141899923931268) (lf 1080990361923141710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 1152999579327774732) (lf 1859755) (lf 1859755)) (node (lf 3342663) (lf 1153018271965249562) (lf 3342663) (lf 3342663)))) (node (node (node (lf 139271) (lf 783720896249823237) (lf 7231916400593078714404) (lf 139271)) (node (lf 11068532859376786243596) (lf 1135002771931168814) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412365) (lf 1117024657439916144) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 8560280119092047478796) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 9060728886) (lf 7969930285327948841008) (lf 5435957263)) (node (lf 797232803100295312) (lf 138546787385398) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1810587) (lf 1022405086678351898) (lf 1810587) (lf 1810587)) (node (lf 1007675) (lf 6125012668180596998164) (lf 1007675) (lf 1007675))) (node (node (lf 7969822190145161576596) (lf 138547391594592) (lf 1153040265822011472) (lf 7969822190145161576596)) (node (lf 855787295844221082) (lf 112156629172300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 6789122477532624715798) (lf 3260709) (lf 3260709))) (node (node (lf 10773348923201055662084) (lf 94564443127852) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4899528773) (lf 136347495694420) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 5682272791614206427148) (lf 16175177933) (lf 16175177933)) (node (lf 3424599) (lf 8117540254620284813338) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 94567060471852) (lf 7010555472807673069606) (lf 1646725)) (node (lf 130304812884109) (lf 9298194936729743179822) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080978823225868432) (lf 1022431474018287628) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980582645) (lf 6493947546356924235790) (lf 16980582645) (lf 16980582645))) (node (node (lf 14027202705) (lf 1026932874287022156) (lf 1153025970560024632) (lf 14027202705)) (node (lf 12416606373) (lf 918836584202731578) (lf 12416606373) (lf 12416606373)) (node (lf 8389369933) (lf 1022418281220735008) (lf 8389369933) (lf 8389369933)) (node (lf 1720444884832141374) (lf 7674566191972782178324) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214764557) (lf 1117019160351539302) (lf 2214764557) (lf 2214764557)) (node (lf 69823216705591) (lf 1080976068271931468) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835916005) (lf 1022438074443595838) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178801) (lf 7674674279463350894614) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 1116987273641721900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 138546921832532) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 6493974566855176880140) (lf 8523735119) (lf 8523735119)) (node (lf 3424613) (lf 846773497706709024) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7305766425083811184672) (lf 1597573)) (node (lf 12416524453) (lf 837765193437495342) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 1080989262411497568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507191877809) (lf 7674638245168773726220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624369291) (lf 1026916381478387758) (lf 1153035864956862502) (lf 13624369291)) (node (lf 131403519221927) (lf 1117004865827602486) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106587159) (lf 1022407285298987028) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 8117360104038119899150) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83572884127876) (lf 125353251864660) (lf 972891881338503248) (lf 83572884127876)) (node (lf 34638441930775) (lf 102263037788218) (lf 34638441930775) (lf 34638441930775)) (node (lf 57731139018789) (lf 140752723410980) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 855787293226024980) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 783720899605282860) (lf 1269903) (lf 1269903)) (node (lf 14161600707) (lf 126450683002958) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 7674566195271317061658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3416479) (lf 8560226086891635212320) (lf 1220741)) (node (lf 11745452195) (lf 95663149400110) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1035953267077333092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818463007429755056) (lf 7969849200743446724620) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9961593089371192508422) (lf 8926265398) (lf 990895283926433840) (lf 9961593089371192508422)) (node (lf 3288703017) (lf 138546787287094) (lf 3288703017) (lf 3288703017)) (node (lf 103971162662587912732344344) (lf 1022408384944848918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303956185305) (lf 1153035863346249742) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972959257) (lf 126452897726550) (lf 1153042463637340222) (lf 5972959257)) (node (lf 136351858360472) (lf 9298239979323086733370) (lf 136351858360472) (lf 136351858360472)) (node (lf 108203214782563847118798886) (lf 1022431476434206768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 8117540251321749930004) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 837764097147093036) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1135039055815114830) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 6124985642184786214924) (lf 7584194661) (lf 7584194661)) (node (lf 3359055) (lf 855787293628678170) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335897) (lf 94566925910060) (lf 7231952429390097743908) (lf 335897)) (node (lf 103915460059301) (lf 1080959575597432878) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192781) (lf 1022398488668962828) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 5903624714399380570126) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1026922978548154426) (lf 1153040263674527792) (lf 3288604689)) (node (lf 1080961229026295952) (lf 125352782102582) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1663131) (lf 1022418280818081818) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756252) (lf 7674539170375017906196) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1269907) (lf 8926511200) (lf 1153042465382170712) (lf 1269907)) (node (lf 16980091067) (lf 1117004865827668044) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755045) (lf 124807724630084) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211559) (lf 7969714098252183502870) (lf 3211559) (lf 3211559))) (node (node (lf 11611218085) (lf 1116987273641623596) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 1080989262411497556) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 8117243009348296425484) (lf 15906676909) (lf 15906676909)) (node (lf 3277145) (lf 6493992592248802672672) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384601) (lf 1080958477495304236) (lf 846777896155938854) (lf 1384601)) (node (lf 8707709976289488486540) (lf 9298276001523035996206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 140752723214348) (lf 5704933395) (lf 5704933395)) (node (lf 2072821) (lf 6493974567954688507918) (lf 2072821) (lf 2072821))) (node (node (lf 1812127763) (lf 1135019265209892940) (lf 8117540271112959230008) (lf 1812127763)) (node (lf 12685090981) (lf 9298077849736501100602) (lf 12685090981) (lf 12685090981)) (node (lf 53332555800609) (lf 1022425977802244128) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304157634800) (lf 1153009475469443092) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1279072873855795220) (lf 126452763705446) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12819316910) (lf 1026932873683042380) (lf 12819316910) (lf 12819316910)) (node (lf 136904835899593) (lf 1022431477776384068) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473719) (lf 936852086653059094) (lf 3473719) (lf 3473719))) (node (node (lf 1384489) (lf 1026915281496997932) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 136347495694422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194287) (lf 7231844329804901122060) (lf 16175194287) (lf 16175194287)) (node (lf 3424615) (lf 8117360113933724549152) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 8560145022098342395936) (lf 1335435)) (node (lf 15637881001) (lf 8412553062806469427246) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 1080990361923141728) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419347153) (lf 7010591487311040937996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5167751181) (lf 1080959577141149742) (lf 7010591507102250238000) (lf 5167751181)) (node (lf 131404458746023) (lf 5772001334) (lf 131404458746023) (lf 131404458746023)) (node (lf 12618104419007622332438) (lf 124807187431444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496542763149099064) (lf 855787292823371790) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10256777027746147745798) (lf 126452897726548) (lf 990910677894529112) (lf 10256777027746147745798)) (node (lf 93696104730989123407855654) (lf 1116994970223034426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 107598678076771388835266596) (lf 1022421580158320678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 990895282047385620) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 837764092583657516) (lf 1564823) (lf 1564823)) (node (lf 97926090784102505085681668) (lf 8456421454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958125) (lf 140753059471464) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 8117306067439661121562) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3539325) (lf 1153040262600785952) (lf 122887)) (node (lf 12550758539) (lf 1080959575597367342) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1117018060370149476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 8117450174931155845132) (lf 958515) (lf 958515))) (node (node (lf 96216999387275) (lf 126452897726518) (lf 7305766433879904206896) (lf 96216999387275)) (node (lf 7583703057) (lf 131948912230454) (lf 7583703057) (lf 7583703057)) (node (lf 16644776136) (lf 1022421579084578838) (lf 16644776136) (lf 16644776136)) (node (lf 9445854497302812360920) (lf 1153049057485979662) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416393367) (lf 8926511190) (lf 1153035866970128452) (lf 12416393367)) (node (lf 11585104751532957909018) (lf 1135009369135480890) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135805324288199) (lf 140752723509296) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326231) (lf 1153049057888632852) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 8855355984270085161004) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 138546921832526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 7010429357724455305228) (lf 8389501029) (lf 8389501029)) (node (lf 3342673) (lf 1044938477978583066) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1106053) (lf 94563637493765) (lf 140750106165284) (lf 1106053)) (node (lf 97318390243469) (lf 1026916379263762478) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1108019663920054450) (lf 8117234003248553295886) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805715087) (lf 1116994971095728186) (lf 855787295641944120) (lf 10805715087)) (node (lf 3691405347) (lf 126452293746742) (lf 3691405347) (lf 3691405347)) (node (lf 68725987057749) (lf 1022431474957811738) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 1153006176934510612) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 1035953267681312868) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1026932871938097228) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 124809066807384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375405) (lf 846767999477399574) (lf 3375405) (lf 3375405))) (node (node (lf 56628540153895) (lf 1026915279752052780) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 1080990361923141716) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 6789095450437302304780) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 6494001599448057430048) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 1135001672419213317) (lf 8560118003799113007142) (lf 1138699)) (node (lf 34637904994343) (lf 102259816349750) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972369477) (lf 1022405085873045518) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 9060401230) (lf 882809993186279486) (lf 12013707411)) (node (lf 16443187349) (lf 102261024473146) (lf 16443187349) (lf 16443187349)) (node (lf 12986944727638820388896) (lf 1044959918857977888) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 17249009904) (lf 6494001592850987663380) (lf 17249009904) (lf 17249009904))) (node (node (lf 10805797007) (lf 1135039055815114759) (lf 10805797007) (lf 10805797007)) (node (lf 3825606689) (lf 1080976069211586636) (lf 3825606689) (lf 3825606689)) (node (lf 9150666052579048063144) (lf 140752723673156) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 7969849206241004863510) (lf 3359035) (lf 3359035))) (node (node (lf 7046766631) (lf 1080958477025542188) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 1117018059967332438) (lf 5302214667) (lf 5302214667)) (node (lf 62129454063665) (lf 8117288045344570212364) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342697) (lf 7674674284960909033504) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p37407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143429346f1929e242422684030de1149e33885750a4d459e15691668de317bc3668035007610fc96592770de21bac4b8836b0cf6143c2b885f50a9a228c317828d0b654b2e26d92c99082210c3ef84c28fe320443f852c78bd214d238bc81f0e2e017294ed29d00b94a8e02e92a303914b1633485bf0a120c340e1851d0daa1fbe3f7882710714b0e95692ab0d854b063ea8735905e1cd2955c1492555206641b88190c9123fe222849911fd1cbe418872ea57f03cc08f52bd8772309295dd2a9256229ea95cc36115d54a9e54592a715d51dd64138774a56f209c40d86488e4720bc39152b586ca0da454552b38ff21e12958c36d15d51f46345849b0fa214d238fc8310e3d4abe0f08acea55b052c955c0eb00f94aa61b792a786e228424a2c0ed00f9250e4a1894500f94a9602e81cb25471d2c38a471980ba1c643eb52a1826e13ec94fc05d08c24a7638b881f0f754a6e02382aa8e9b207c3a6529992d225b403e5297a2da0e0a94ac14d00f94a4e131835ca5230b14947c5f7054d4a361cb83c2a51749d426c85b308fa11ec11a823100514a260d79010a50f0bac174922ca50b1b3c1b787e48f9f209c3e752078f2e1e223fcc8110ff116762ce92070f094816367836f24094a0e420877f25031b343768645067949fe8d08832a4fb1b3c1b09204a4f748942d952158b7a485293cc8370fc11ede42187b6a413142c90452778d0a17a437552758b5a196426c5273877214d2938c4e50b92027c601526f82ce05c476a526d90861e32935c5f1249d49a61588386a4cf0fbc03e522f889a154c3165163a2be0d448b182e9245d49962e686fea4c71c6402e515f8b6208f411f915e8efb1f743be47118e221d7a930c1650495497e2f186eaa4bb17dc3194805900a167292dc6cb0d0e1bba385c70b106949662288606a4af059c1c352558cd2494e38888330da9494611c85b2a49f1b34378524d847e05841a8524b8bde1bc2924c6cb0b8e0ac436c9247870e491641a88370f1d11ae23587b68fcb1a24377470d8e1a1f92921c5e324831a24375523782ba0d42261c1af0a051276251849c897f171c91b86ea85ab12fc03c84c285a30b5403982d0a47f17c4366868906e61bb2369c6cd0da648f6907923b8d9a1a1491cc5e90dd914e628585388dbb19ac36e5237a41e1b6291ac213041a14a2919c50f0a2607ba400c71110021672917c2eb081248ba918c09702be48be2038028a45b10142008028a4570aec30152298aaa14da913d20b108d489628885130051488e34386ea8f6720443d952218b7a11441fd809f083105660aa81590051487e301921d906a20dc40550558416081482a521ba2d6202290cc5e3242f1b3437652158576181a909c2392401484628686750ba614a2907d1ff108147f6366822523f948363b5920b904e1fda904c3b90a711f463fc88110fa147f61b582b10de647f4143520790222012902c2dd0679480e239849aa40305741a946eb8d9a1baa8ffc84310651db6408876ca3fb1db44088848a3f707b42fc81f0a3f3012c0f685f923791c664038718a3ef0e3c1e24311809614f414b81ee860f0c1c3288310a3eb03ac0d951f38d4a0cda053c03504c6029a8f8c10101fe197a8f7c2e3069947b62fb80af014e173c046823b0b6547ae8f4902d07a240ca8f4c3d307ba40aa8f3c037028a01f28e5c54307d2472a8f2c50f0a8e16ca8f1c1b903b619e418551e18372076a8efc30b060e19cc33c82190b050e560268394a3bb083c1068272872b0e541e151dba2ba0f248ecc3e307ca10da8ebc2330b6547560fd82091fd5472e02591ca9faf08241028fd6a3a7012c108807ca3a3135c2d951cf845e17748e6c4030b65472e0f88027078d47261f2846ca38f18942375045a08a17fc81c51c584c60b628e1c269237d470619b8673061d161635c8627066e01e42c251bf806a029a3a5c8310e9546ee02591baa37b083402581b903e146ee0f8801500f946e6025820f03e51e9641787a4a36f08cc13c827306a2022407380a8a36b174c33a86e4a3670fcc03e51b18b161b6c8d7c8330e221dfc40b833d0b2e19222c5c58b0b1e192419e91ad9036209c3c151ab8b36106a8d4c0710981469e23984a3093546960d78500a347055c0ad8028a343210c3bf519fa2fa1bb28ccd18509f911ae42187de88cf119c03a846a9807113c1fd8418975f31140d78baf1082300c38887df23314676272919b889e140a8ccd1990a02128c5ef519989c22f7a8cbc2b122cd45de2e49176a32b1b341b885f104521bc48be8340a3270b8c1875191894613f28c7c50d0a4d46362d286e8a3171ce440f8726a313100c26c4baf8d9a300c5d786870bde1baa8c3c5d908061ba432784d88f2b21341c3870f8e1e1e528c2d16b0fbd460e2678350a3031b642c7833c87530ea4014517f8d9a45fa8bcc6cd22f21c4441991750f021c2c422917f8dde1bc431c85890da945d619f863f22e945f6422917b906e1e028bcc6cd0efe210419f86450ddd45de04f824ca2eb0d042c786d4a2e712b434e48038b3a211441b8802a2e30b741a1516f856217c41b583830dda45b63c6916b908621028b4c5c70db1459e0d78386a2cb027c6f9516389b219741a8516182a2457e26c847b08fa00a28aec3950795456e1fd83b9089115fe038807705b115f62be807b0afd) (ReplayFast.packedGroup 6 0x47de02691f6a44717bc91151e1841a47828e5c213239507b602581ec83df012c0f741f1809607c20fac04b03e90f2e02683ca878b01341e243c3809a0f0a1e4c04d07914576026915c83e7012c0f941db8072076a8c3c4f1230d02b601a80ac815300d405441c18a2607021ccc5110731045e01b8116818b011c06245518a1e1542091c049024502ae01a80aa815f00d405745298a1a14a2296c50d0a59153e287854e8a9b143c2a6454b8a1e152a1d7c03b075d0eb601d83ac876700ec1d943b180760ec21dac03b076914ae286852a8a5f143429745278b96149a3fbc5d10fed29ce02592328e071c0c0074093812616ca1e3c3c7056a0aec4cd43c794e60ac44fe4397878e14441cb865ea5ff197c08692faa5fb405488e84fb22414bee2d785ad0132489297cd06d213a0c647b352f78bd214da97ac22f01c603a415291bd04e94bce32686530d7d4bc6023804b05494bbe756828121214b7e7d781651c351b2681385171fb51b1e363864b0d9149e671c8f2902de4072936c14b036549561f383ed073137a60b1816f1bd148e67778e57088a3bb2909cdf51dd205d480e5201a02e39ec222901890e7142c2f6868d10e546ee3348fdf84521e061b88780906b49e441a487383c214da3c0c5f10eff1b2c91c471191a213a446946ed8e221dfa36ac6690b7e120e36586d48703143c96f429387021fdc24186cb0076149c7ef87810526235c438822706ca22ec34492050f121e5c42686ed0bde2402149c4830f020e043fb8fdf0076149c2df8669052621cc844c36906ca22aa439c6cb0b7e19a436a883310861dfc01c803b0b3a4194439857123750a4e3fb86cb0daa20cc421877f0076149c1af859d10e6143c348829290e749b443992d111b51e0624183810fee3f7c365803b0a4e239c4b48885119616fc334878125a13f7e3b383809c1f0dd4909476786ea08e417192008ec720443b142938bee15c42a6829324a50e0601d85270ece0e0428783772112467c6b943818ece143c241803b0a4e383c1c0495d992a3174420c169199d0e061c08fde8ecf120c01d85270ece4bc402f801500da467c0f6837725be424497785f10d9649b434481e10dda257442085bf24a94bc63b3803b0a4e017c00a806d03da4b7c707ce0f06d20dac4444e0f80be01b400a81ed1c1e4bbe44b889925db16fc334859c9c1f1b2c01b80391c1e22f433982e325661a241868355064e45bc4394e0f806e00e491d884110861e3433982e3061a0c9c70781a507094ace01b80390ce6464a707c037006a49b40f08f051c1e05bc7f6526d917619a497247678ece017c036801503da4b7c01d85272113017c036801503da00e401d88cb114e25a44bb837711ce0d9c28485ed0d1a078484490470452145c93e92b30a6d1d9e02f806d002a07b496f92ed0703069401b80391196229c4bb83670ce60b8c2f681e1061e0c341aa8327110a08941588287070249b43b352ed80be01b400a81ed25be3f7a975cf8f1dc605a46f74fdf80be01b400a81ed00d200dc01a80391196229c4bb867305c607841878355059e22141588e091dfe05bc7ef52e9a2da0e12973c5bf06d21672972c8bb117a16fc2ce52e3845249f236bc6cb0dad4b867c68ded02d23b8296fc5710d224b3296bc2530b654a0e77b8e0302d23e72929c571247b17d431752398daa47fe8ff92829943328488451bba272145c89347b990221ee28cfc36b06ca2232650c51721fd206e40d8df302d23e4a40dc16302de37823c0d2530efd1bc641f870f07051676365923d0da9120e2ce85a70cb61934378857112e2154c01d852712ce01ac0348037007201b403787810fee220446291bb0d1a467c18686bd124e120c470837524723282241c66d0b86142436792d105ba1dfc3c18843104e1fac40d851b0c92120c23f8ca8994300dc01a8ca118d205bc679523984720b8c155817f06a516763c087f7110217dc378857112e200ec293896700d601a401b803900da01bc33988c52376167491c830d05c6467c47092d10f121e5c426923b130d48e64408673118a1a342a986bd0d52467c96b82a3047248e296bc68d1102170c01b837511c21b3c16e92d10efe1e0c42188270fd6206c49385090cda146c3248471090611fc32f82ed1e39167637885710076149c4b387810fee22042fb859ca473238436792d10f121e5c4269239130d1676034806d00d601bc8dd88c512e216748cfc369130d1676462868d0b8614242ce89870d9a17a496b88e1233e4b4296bc2e304720d4c0cb82aa8b3b0a3c1ba85b311c2261c1fc86cf044e4b442f4859ca5a3089c93e47f7806a00e4162822f04e91e06378857112e2228c2f685530076149c4b3850925a2231434681e10a6e1fd43fb8837104e1e043b592df25ae22048b3c2b122cd4b7e4518069006a00e403682ad059e0a1c111822904f24b761aa88e0a5b716ac31952d98eda1e128d6d1ad0c914b5e01a803904ea088c11988e124fa231296ac1f91a554b4e148829906a54b461b58986a59f16ac13a4dc1806e00d401d8dcb0a2e3702966c5f50a991bc63788986a59746843c646f18de224228c8c4dd2321459e11282868de31bc44a746f38d0e480a378c6f30bee1bc431646f38bde1b3445188c50d120dcc379884110861e3445183730de2459c31b46f180d201bc37884688a4f)) (q (ReplayFast.packedGroup 6 0x208aa05c7c70d3550262c49216a80f1c6c41054058c8a0cf2a01c0cd01963fcaa00c085016d4ffe06c80cf1ced43261ee83d721914ff6017803300623bea9fdc5f104521dfa9fcc3dd1b1d1ef63cd87bca7ef05141874d839b06349c2998d96a7eb1d4438a53f38e2a4fc63cd856aa7df01e403d8336a7db30bc2ab8c1ca7c701cc9f153eb827e0cda9f4c5c70cd6120a9f3cff721aa13ec86853e5821a00a29f1c071066d4f8603c8336a3ef0f8c8fb53df836e07229eec25f03b54f6e14c80e1059d4f6633486d2a7af44d487c837921ad461692791850a054f56171867306a216bc32f53d3a41e1b628bac3fb22e94f460f882a4a79f483c36b53cd88e612428e2d1c5054d4f2e07280aea79317c490b53c78cee0d5c17186e50b4a0d429d3d3a709fd4f161718352a787113c5b153c18e1a14029d4c4a3275212729dfc20524c54ef633186d6a77719ac96653b98b824e3a9dbd2c109714ed62f88a62a76719f437753b1a75e2f0c2568c08a75f12a42518be4a75b176c1ac86e4a757171436c53a98a024e9e3d587dea74b212c41e924f0dde162431c86daa7472c0c2278af4a743176c372539f80e2045a9cec66d103146de17191b6a7371ab42a553998cd61b5a9cbc6770dc90d0e31f858f06854e561178276a72708bc1535391845e16ca9c7c39d0a3d4e360ec830ea36f07648db538b865a1a7297ac67925e94e2636d920f0ddd4e1e2ea93858cf2463a994c67126514e0e0438028a703171c124537f85c60d429bec1d90a514dee0f08286a6f3489c43953778a161a3495b537585c60d3a8bac5f322e915362a9854ca6e71f1c34e53718e3620ca9b7c251060d4db638b8726a6d707742a8449d88e612729b4c5b104ed4d9e16e833ea6cb039421d5363842207ca93dc16102be0d2c93d536180ea0eba9afc2b107054d760a48336a6b701c4237535985c60c2a9abc44d0a0509ae13585b2a6ab07642eb852ea6a701c4264535186ae1ba29a7c66b269b13b436b534b844e0d029a4c7c70f054d1e239848ca68b1a1c25186ef26874614280534185c6197a99fc66b09464cf636b929d906a140222fd29d08bd4cee422870b0db54ce62df86690db54cde11991eea66b022c8df533383a609ca994c69126514cb69968500a663171c241532f89521402996c7e10fbe1c2c8b586db0b121baa3e4c39d0b8219b4239848d0f921f0c3f887ab0a36126c995c553076e152a994c56f2643152c2a7859f0bf248cc99081eca64f483c24153258bf2152a991c6db0f971f2c41e5321837214a298fc38f07854c76241927f067d4c6e2e084a30cda11cc26e839d091a105c3d987c8817f08ec05f82a6a63340e481884451d094c5e10981eca62b0e7c3c5805ca627174c33a86e2a62340fc81884991eb50eae2ea83ab231d4c3e40c8844a57f174c95f530d8cde47b41fa86c2a6171c2c4115309842e0cda983c21f0b014c1633285570d354c0e38a875d03c54c0615382a9046e07c297bc557236317048d852f583b20c22966c5c70db5205e10581fd102d1c963828724a58f0484962c7350e114afe33a918ea557176437152738b8a1b6a8fec5d909e21b8a40fc44f103d47b633786c0a3c708742c051db8cce12b434c51c581be01f28d8c39d0a3546062df86daa2eb08943fe5171894a1a628b7c6cb258912fe36584bea2d31b2c8d8515b8d964602161c2c325e91f4628587d09bd300d48f6458d8072478a2c5c58d0b15210e3659174906f1b348b748318d1649ca417c4e72511209e2f891fc904b01348ed45858436161240fc5eb22b5207620f8468902f142c97b481182e237a2407c041257d201e28592c6900b086c95547ff8d9645a23f2c6cd0fc91fb607391c486831b3c1a0451b8a12146a29ac50b0a69072e01881ca839b00c40e641c9806207221d0c03307410e7e019839e874700cc1d140a1805a0282090c0410241047e020811e823b010408e4113805e044a05ac03f016902e601f80b8816f00fc05b40bd807e02f205dc03f0175079602181e483cf010c0f341e38086078a1d2c0330749073e01881ce83d3010c0f447e78d9e45c21dec04507790efe02283be877701141dd43c1808a0f02377c6cd0ddd14de28585368ec320dc3b04743906e1d0a3e2c8370f891f3641b87ec8e37210c38d47ab90861f32383c8070e0d1e7e403879e8eb7201c3ad474f900e1d3a3b8c8070ee11ca640387288f53201c3d5479d903e1e723acc81f0eb11ce640f87388f2f207c3d447658f2e1d923a3c7970e8d1f4e3f387d28f971f9c3e547b58fce1ed23a2c7e70e891ff640888048fbb204440747c7904e20923d1c8270f8d1e2e3c587a28fb71e2c3ff47c18f161f6a3dfc78b0f7d1ebe3c587ae8f371f743fe47738fba1dca3aec7dd0eb91d463ee87508e0b20c4382475590621e6a23cc82f08f11c0e41787028e3b20bc3aa4649903a192238dc8170c9111e63e0847880bb1c7402e47158e360172389c71500b91c26389805c801f1c2400747078e0e003a382c705001d1e263c48797109a485a914c5e10a1648a2925c6cd24950cf6367833c867f1b3c19f43438d9e0d0a36dc6cb0db51b6636586d88a3b142428e451f8a12147a92ac51124a94a4628792cca51b01349465235845e4a42188c20f062147e610691f8a3f7012c8fd40a781ce029a919c50d2469) (q (ReplayFast.packedGroup 6 0x47aaa7ccf502c6336a648cca509323242aa6c5ff1a75552e0649262aa930faca965547aa8e30542af8c1eaa8f155c2ad8c16aa8b145c67a55438252047aaa0c0c52a7f0ddc0d1553d808a0104661553b86fe34d2a9cccef09ee3532a9bcd9f1b361a5c6a85535aa6a13ec27c8d94aa6b363427b8d8aaa6735fc2448d9aaa6333d42448cfaaa5f0b34319552d8a1a14441d8552b8f361c52a94c50f0a220f12a93c281151954960d78d00aa4745ec19e55219b36364427d8d00aa3f109c1f583aeaa3b0b2c10f862ea5970c64659478b806e4b2a1d2c05d0f160e92a8dc19909b154661f580e9085211baa8bc50d0a1e2f745f4855517c55456a8a8c7302de32aaa8ac17102e6315aa7ec36529f9544e6a7837f1a79544628685112a1f0fb41d8550d9a0e145c6a2550b99fa35341bf8d3aa6fb36740b3937ca8bb03a4a2e550983c2347aa83c0e908d1541638e8708aa07056c0ab9224aa0334046a8837f1a7d53fe1628376a9fb0da454254f9858a18ba9becce51b3a05c40b98cad18ea4b2e07e8ebf8112489275dc50d0a1e01e403b85809d6301cc0d94eaf87e618a4077846c9d3b19d43744e8786c24b4496583869cd3178c33e9216929719e49be45478082151c73447198e3212da49cc59f0b4a0a9a492c3d3071a12241df84b90f521f5a48cc141024515261c783b08a8f151c0218e8d008a3ac48e58ebf0a923aec48c807900f60f8c0918eaf01f639843398489124a1a5c19b8e9c9233152475d80451d62010c74691cb1d7e2464091813f1d3a1b1c34b89251272128c4a549198a8e009407d8e610ce619e41d88eaf0912249448c86970a2e3a7417e8e868a930114758854702820f9c33984c48a8f010c74680451d62323c2a3814107ce048c01294770a920f122a3c5471d0a04f40218e8d008a3ac464794f90a9251e2a7cc0431d1a011475894f9004a008c0f8807b078953e609e81228a8f3aec2a394f8a9f708440f854f99d76010c74680451d6224c448984a5129653d48fb8eaf09123984a7bc0fb0276048aa7ac5430a921afa2a3c0431d1a01147588c8f09f63adc1f283c3072a0f2401280270a86151c091807700e207b48e484690b9e18bc1468622a9e7039c8df54efa9de0a0ca78c28520d953bea77827f032e3a3aa77c1971d1153b632b8651231e0e3c99054eb85d208f41a64a2988ae114c51454e98bba09e2a48c66529214e6e348939b0cbd539e07380ef0875539635286af0cbd4d960769364874f173c23183a70875188e31186170b65538e075926ca6e70da43f2832d26e6211aa5bc39d296d53863449216a9870e0492994df041e530a9d6c66f2759537e2fa85710c5953762e694db86ae4e5aa6cd3270dd518de1bd869c8c6b18dc2cf86349063142c41854d78cba132c26a915f06a553563ee922aa9a74cc490e922aa9a30aec69f54cf804607b22aec2050ab93ffe7f9901906f23ffaa66c4d522c5532e2ec94c989e21ba2a63c5550bc248aaa62c215059d530e07782cea983485ca5fc595067952f63e3880ca9770aec124522b8b7a48aa19dc59706762062a5cc7f3083552de28d84170fe71ed43f954b587de0ed2a59c5e306ca506aa58c56f0d8952be1dc922310921ee422454ad865a0d8496894aba5960e0a409c7b5102552a615d8382a94f0d9437754a5844e0cf2a51d207109a4ecaa50c5e3293f19f4375549d843e0cdaa4dc407075d5226a448848a933524c2dc86d909da291aa4bc5b90db152560ec85d704e5524e2dc94868f9b1f34405540ba816211aa48c55f0a35523e3e68822a91b45ac90b548b8aaa146aa44c7dd0c05285632a86c4941328541b78a08a90f139c36c5485a4361baa9bec5d726f9520e26f86dc975f2ebc60f54818af60a4c03e547f820a041c358c6b10d4e197aa3ed1f128d551ee14281e2a8f3048ca3bc107020a197a005c00b0006111405b83bb0e571ebc3955475a8ce1c22a39c48928e303cc08944418b3e16a421d44398882168c21c546f886a10942d9546d85d208f41a8546b8286045aa34c53303c9519e39a811ca8cb00b406a87088a7f14fc1e2461b8c36183c2d954638cf214ba39fc7af0e7d5186244838d073d2a3638a8773058115861b5836306ce2a322aec043006206dc2ae81e50e3a1d2438485610395517e1f983f100f601e419b86730d7d5176216846ea8b703a42365459823a00240f15457829206caa2ac5fd2881514e1f483c8a893052ca24945180ea06caa27c59f0b5210f24ebc9d7095a12a44e649d793ae128c4f1544d8bba4e42a25c78b0e6551260a584c6a88f11b4a22c07903654a968d0878d07091576018855d0aaa4a92a21c07b00e611b2a20c0eb05ae01dc0d9543f81ca49b290fc5b9243d50f61ea8716a87703bc236943980f60b5aa1bc3890c061f743c954358b4616c413954338bb619dc3745431884210bc2d9542f840600c4020812b24c550b6201843c860b0c148f8542b841a07b2a14c0fd022d509e29283b0a84b02240545423863206dc0f35421837a01dc0f6806300d608ec17380288173020405c541f8a460ec2940d16b23424a02a0ec78f0f1a45ec8b59280a8371b3c32094198ffa1e1442492808c8319043239417a42e50568be833ca827022ca08c0e90151487e90f86daa81f085c0ed540d8cd6137c36b52678076499a3e2c48d0f8a) (ReplayFast.packedGroup 6 0x113c2c183f3216558161f783b0ac070fa41e25601829a1312affc6bb217557ee0b48e1101ca57e621880a88a7b053435e84c587ea1312083c53d020e42724a2c01b00260fac4a255f78816163607280a88a7b082c85c81f7004607f483681f10406412c0f6832701f604142c6853d033e06749c9547782c63fba083c13f28ee041c0fb8d312bee41b40fc95f9209557de09f95fb217251dc07d810503ee34c42a095f7238157f607291beabf751dc08381f71a620814105904b213a04fcafcd5d70d220cdaa3bc1f7004651dc85c81ff2be951de07d8f0700b6015c0fb80f1003a34c4afd94770cf219ccafc8582abf703ec08281f70c960c2c09f86a9066d57e603a83e907e60fd41f790b1216642d4857848902261cc43cf9461081610440548e10abef041caeb55f583e241b2af9c489075a42baaf8c38f07c60eb2af7c42908d157b61f684c0abd7087c03e55e98aea172c31755e787ce0f0aaf2c08701ba02a2af1c0fb1231131e1f884c6abc307f40fc909d05f6412aaefc0fd2b5950f6022943cabbb004c00d807cabb7004400c807cabab575408b55d9a3e2045aaebc2fd05de197aaeac67323e1574e21883aca62b01141c69314a38f0fcc8e355d1843e160aae7c2f105fe197aae6c08b011a16caae5c3f102821302a13c3ef284d572614280b4ab8f111405b55c5850202d2ae1c38d0a660ef2ae0c08108220282a97c5d12a5d56fe06e91beab7b00d4072807cab77198c24155b986ca089c940543386b650caadbc39307650a46148829d0b6556d61e680750f32518420580a8ab67126408f40ab81d2108404680aa849f09140504247848e163c12755b1836e1d743a881c90562078a0f3c75d03cd4efe018812d00820f849df55af8dc21beaad6c147022d46a603a91a8839b07e40db81ccab5711b423495a78b9e10fa048c091052203128d9c0ef2365567e01983d924c5565e1f584270759560604280b482770d6cac0813b2b4e03f40a795a70bb60d6c09d801d2b3e16bcad482fb2b2e5602ad4c27304f2039c05455a7827656041ad95a7020655e2ad3c13b0bb619341ad86e90cb2196cad2c4cf0219567e2ed864d06b65322acbc25f2b3504ee2ed864d06b61ba427895810bb619341ad86e502761bd4374864d0ca6565cacf85af2ada196c32682791d7e55e408b83350611565e32d864d0d723aecacb559fab3e045c17d95a3828e1b12acfc4cf2af156760479224ab33338427d8cde9d7f559475f558f95a20d8459755838196322aac0c5db0c9a0d6c2d7865b2b0255c6ab8958f061556061ad8cf0aafb17fc67c5569a9ee32ca5eac55b17a9559e09380f30239556e28b8d08a5ab55f46be83d71b1d4776ac092d51a293366313857c990b04dc0978ca882770d6caad95832b3604ec32d835b0c9a556cacf413b8276560c1ad814f99b20594633413b86b616bc2ed813b029e09e410a8276829f176c2d7835b0276477403985110c9a1ba4ab4959d2b061b942d3850f284a10b40a782150c620f14ab3414f8b5e09cc16586fe8277556c09d8063003619341ad865b2b2d04ee326835b2ab6196c09d807128520c2a09dc5db06b6556cab49583034a16bcab6807d027602243c5922502060b540a7413b824a176c1ad955b0a221434326956907625674ac185af2ada196c2878513061603f409d8147244a01fc0478d411aca355c6338d5f190a32f41f0820b0066034434b803f0e12498c391877b016a0cc413e831903de3472ab6c039006a09e2ab4d59d2b06556c2ed864d06b61ba4033806f00ea01e41e695992b42090c6b28d41041604d4ab4825f011250943c58d09244a10c4216956d0206355c6ad8cbd0a2e036402093f4aad350a4ab455a18b5e196c32682770f160c2aaccd5832ab60d6c6a0959906b6560caad864d0cb633640b28c672b3f097c184559dab06556c2ed864d06b61b94286850f0afa189cacdcd412b330dfc6985597822e0c2aa28c07928a1565606d80cd1915564e0d98ceeab2314342889572ab1f561c0a191f504ed560e2ed864d06b61b94ac186feab1b03acac5c143036556260c682aaab07560caad864d06b6196c1668cf10366050c18555838bb60d6c2d782772b0633c4ac3c1432b0b03940d9558386b6556c326865b061555ee6ad84fb1abd556eaad93e18a1e143410f93e10b0555de21680a8aab7176c2d7835b2ae233c4abb85db0c9a0d6c37285af0dd255c4aad85a70cb655ec318821b04be4fde9fb8336ab0308140ff8d02a7eb4fd40e7557f806600c4686557d87be0f6c6bb52a3836e4a8a6acc5331ab155ee2d7862b085a03a4139942505f655e664f816319b155de2ed835b0b5e09e4ab882fb2ad555d606880d918dd55c60a481b301d6039413b555b8bb60d6c2d7955b04e6086cab88145066d55ce21883b2aae3196c326830eaab7176c326835b0dd20becaad956b2adf10b4233556d805e00cc651555b85f60d6caad825f2ad733c4ab4cc6702de327aaadc2172ab60d6c287851303e2143cab38cff19f233dc6758ced0a6617fc5d755679ab634742878d651a6235642ff8533035e307aab2c01900c202a2ab1c21b066d558628785112abf0f941e2555d810e0312aadc50f0a224fbc1e25559aab234f40fd8d2aaab308240ff8d18aaaf0f9ca945555995213ec6535553829a0f9c26455518e76)))) (q (q (ReplayFast.packedGroup 6 0x42e405d90b500b23c1c02083e100ae00742628487216e57e4708858d28c909ee85c90b507c200740b78171060a09ec70890b707ee01d4afc45239ece58441f283e3216642bc3d380d90a463fba3d3c0bb216a3c1c020800d21720f8402c802f00ae498c3989472898b010401784c50f4e3fba262c0d909891e9e020802f0a461cbe384858d8e6a203a291c0cf031a3a3a13dc02f00ae0074012816302de05c41828fa91c2242dc859872f04f6131627d87188177009405d95e7216104462fe8466817704447f78f07003a02ec859830582de05c470890b705fb03a4abb40bb801a42e4783802f00b2015c0888fef01b250f4393802302c63ea40cb81991d1e42b422280bb04fa07b4a77411180b2003485c8f07005e015c02d90b3022242c40c1818d1f523a3c0678085088a50f439380b682230f9c082c14b0981016678381271ece040c7d4805902d2384202dc3f12c25016678381271ece0414098909d026642d40978fef00b2049400690b9003a006c01195bd07ce0fb41f890b1215e42cc1c6805b2bee04443d3875507420e7c28a85170916412c85b81db0b1a10d417e82592ae104461c695c3077a586c836405b888a0674747400d860a412c7838d31001a044426293151c2205a40ba8fa9216e040c08581091ece016c29190b502965782291c05b008200bc02b8023004a34c424495f3215e109c1d890b30a2a148c06a83dd0cbe1c4c3a581cd2c154c5600e801b01ca02a439990b50912121c8578431216d1cce1fa8924898b00946988fef02c605bc0b88fa91c2242dc081810b02123d9c02d827b216a1ac416a427b891257cc21890ae801b3c1c00e84c50e663d9c0068fef02c605bc0b88fa91c2242dc085810904f642d4397931507ba0f6485990af084e504298ac127008200bc02b80f121911cbe06380d9284a10b4859427b9fde049c0178057003a009469886b12ba642bc13d90b10e5e4d4c054472f879e102c216931501b242ca13dcd310d62049c07884c92b6a1cdc3978112801b3c1c26287331ece0c148258d31001a3ea4085810904f65774a3f90b52bc31ac4264547f81da42cc0638127008200bc02b80f107ba4326931879f8e62044a13dc30502920c1a138c2710b4a09ea006c7331ece049c02b801d003605a40b58e11216e56f407291bf015210b4afd814b0486102c85990af216a4324a3987310e9e1e7c0e4800d073d1cce00d81031f52058c0b48fef1c2204f4ade44c580ea0f341f483f307ea0fbc85890b3216a42bc099805b1ece040c26294771f51016e1fa90b502660fa485883cd01e2578402d44c5805e015c00e81031f5205a4708818501523a3c205947e860b3c1c0178057003a006c1828f6702063ea4399961f1fde04f4b0084c502d205ac70890b72b7a03940c280a9085a57ec1f48e8f081642cc85790b128ff033c98a44c5827a00946989427215e122485a947f098958066988133026242d484e947f2c01587e1828f6702063ea40b18f068e6700941e687332c3b0f0c8585613829603b4aee55b5829a0fa408c80f1004a56d41e24305860a586485855b58a864be408e43059e0e0094ada90b5060a049caffd47301e21cb4af0c7352b6556d617395b48e670f3c39990aeab6b14f4185867305a91cfe090873f077d1cce0129426860b509c8574107824e51ca02dc1270082015c00e83f307de42cc85794652b6a384202bc1071ece016c84e820b21721ccc1f483f507de42c485a90af060a015c783430580b6427410590b90406412c0fe906d03ee008c69883048e67016c84e820b2172080c82581fd20da07dc0118d310e660c16b038304a3bf462c08e4925829656f2399c02500b64274101904b041642e4a1390af1e0e07f483681071ece0b9c18591df0ce6150c858805705aa42d21d1c5250b05016e0838f6703ee0094aff90b105ce2494af08f072c260c3ca1390af00ae42d40a686bd066d015e1c6805b00ae1ccca3984890a2a1cc43cf83a2ac275784783892505ce57fc85881071ece07dc01282fd2c25586e29881f0ac2719e4b0290af0e6642d40a691c0abc3249417381f7004634c408082ff2bc2197cb05d06d2c0f15040f847338932016c02b947309121cb439887330f4a1e7c3e084b709721a54b034925abfe42c40838f6703ee008c01290b92c2608140ff904b20da0bec0f88f070a621a44b0d81db2c1642d4b0f85d10bba2494b0e561fabfe42c401196132172081482581f703fe41b40f691fb05f63c1c0f886912c36076cb0590b5045e09dc9ae8fef020e3d9c02b80f1004a34c4ad981710e6e42dc397946f28e658761d990ae924b015c24c89250912158c5e1561ba172081482581d9004657fcb0981f703fe41b40f88691066e42e4102904b05f63c1c03881491fde586c0b78e10ac3700748df561383ee42e40ff906d03e247ec2a555ffac2619ccb0981f70046586485c81ff20da07c43488d3123e23c1cb0981f70046586485c81ff20da07c434881ed040a412c34a8d312bae042c7d4961b2bfe42d2b0dc27d020e3d9c02d805700a658441f183e5215e42cc24494730e5a1ccc39187c1097a13ec7f7818d2b023a3ab0cc3e92c21585e01283c4ac2b150c0f8561383ee0cdc03c9611804a0f0ab07c3e5078558360f6906cac1707dcb04c14d066d581e02d81f7071a0eec1df839f0a62) (q (ReplayFast.packedGroup 6 0x108c13a55f5a2c22f342dc8bd10b7a50cc4e755f3858a4e528b0d16117a54e5e1ad9396a2c3458458595f306ca57d28dbd5f10a9545868b085b5122257ec5a785c50b822f445e48359236d57ee8b095fb17a216fc5e495ff179e58062ba894aabff4584afd8bd10b12245448886630cfa1bac422870b0dae136c0ae835522c557eeafb9160a75b1bd49d655f789e250ca8b0c9cf0b8e2f44afb86f5179e2f4c33e9161148e20dc1968aaea2c317dc4e785c717a257dc5e986f5179e19f42e18bc90a1a17245a785890b6a163c48a8911080613c42d98239046e08ec5858365242e21148bd9161068157de4e785c31792171c5e886750b9247f45a755f5abc21a2455755f385ba2abaaf0c5890b1e505aae9c42d0c654a5610d9294ab8f085412f82d88b0f0fcc314821d0b0d0bfe0a282fe81730eb405c83b0ab6b0f7406d8708ab3f03a405747558eaa1feaacbc3e507910e8e1f783a285ff0bfcaec4121893203dc0905577808204b438b5385a70a076aab8c07b00ea0b3c2fb82d8839707fc28b81b7039553be33885288127038406280910125522e10581390e2d51fe2e88630a8ef039c3e8547381da06caa33c0e9085a5092262c147098a045aa15c59f0b5609caa0fc0ed24d946ce07180c4812f08748d94095812e02542d95411a46607c29f8c2e500514d4e0dc942aa68f038c234531589d24d1a97cc3fb082d477e15d9331243a181a858c2b50c0541b632786550d853d9ea0080f723bd0aa603a935285430aa42d582a08513179c1444e9d8ba63a722c6c58d086d3ac641d87f10a3d25162db948a8fb3050c08b9429020213623e8c089237d1e9e33194d88f2f028c11a80988e5f13bc2768b4e8b1b17748df8438884b17d42a543c1877215543e843058306136213dd16b2445042e93187d7097500360068f6701f63c1c0818fa902c60f0202bc33128ce1de2006c00d00f601dc02b84c12169042603d80770981015e02b800d00f6009424c961c80af015c7f7800d01ff01dc75840b98baa14a202cc2590b65015e0208057004a04a402c8fa90216042407e8f07005e03fc85980d901721cba07fc0591f5203f4783801d06090166094804101e2550c02c873a817706dc0f1405ba86202a202cc00d00e6015c00e802502c605940b38f071c2242dc07f810104f602a4857842d006642cc06c80b924c5003600680fd1f5201647f780bb2166016c85a84c501d20594708405b8b1a0094b0e80591fde016c74780cb001a03ec7b381290082015c07895b30e76567c21290ae8b1b01647f7805b1d1e032c05d90b3001a03ec7b381290082015c07883e507e20fac85890b5215e56ccacf873a80b702ec859800d1a62038c21290af098a42d42c68e110f2e1cdc3aa87a721620e34af283d9081610b402d839e8f4f038c00e802507ca57941e2955d084217e4a2691be8f2f003405d90b301c6131485a80fb1ece01647f7812901e20094ad9960f2161163600680591fde03f429fc1651f51131600d8013028e0fc403e4425817642cc00680591fde03f47d480252b2e131205dc0591fde003407e8fa9003a05947088425006642bc05d80dd04f7059cafc90b68177109400080bb2172009400680ff020202e402c8fef01b203f47d480231d1e14fc85884b9088a1c9c3cb827b077914fe2128033215e00941f183ad084a00cc857800d01fa3ea402c8fef02ca384421884c582ce42da212c025001a03fc08080b900b23fbc06c80fb1ece04a407e8fa90082015c07880231a621c243918735023a131485884251d1e560413e83c3079607b403c92f9066e1a44aea452387ce01f2212c057001a03f47d480fb1ece01647f7802501fe040405c81651c220374094804101b21c2426290b1003a34c40b380a9237e42dc1e5955d086a08bc21285f90b65131600680fb1ece03c402c8fef025203f47d48735023a1c8c05d80d900460edcad990b5028e12e474781a1215a0c5c18e909d20da47ec0f8854b0d560cda25cc0852b8d02ee012800d01fe040405c80591fde036407d8f670252010402b80f11a6202ec38487352c3242c4ad990b5028e0fd4af040bb804a00cc01890af284e412a05cc3cd07be0f4485c90b11a620f5c25c90ae80b3003408080ff00360094698814300b242cc05c95dd2b7a384405d83df07ae0f4485c90af216212e6a0f853f0cbd02ee07e8fa901f63d9c06f8e8f010600b4063804100ae584485895c70e4e1c5c09691a9216902e603a958b0019016e24290b680b300340a180fb1ece03c400d80130046016c0768945216a01f4857812d079a0fcc1f290b9216212641c695b30e761ea4262400d803a3c1c05c81031f52148c05d90b5001a122485784872bf642da006c523097202e400690b9017642d41f080591e0e00bc02b80f1030a3a3c01f90c88a4702e40818fa928ee3c1a262c27b077d12e605c819d1d1e032c1e0c1891fdd09ee29885332be902e67b38041001a42e405d90b507c20164783802f00ae008c29190b1093209ec7f784c5215e12e406380e501be03b4a1e87091c223a3c85987270f4a111405c83c104fa14ccb0644c5817642d402c95ff1e0d12e600690b9017642d41f080591e0e015c00e8025098a42cc4a283eb0292427434b858d1c2205d485b84272be611bc1d784b90bfa14549f887d88b1b10a405444c5801a) (ReplayFast.packedGroup 6 0x5b3e01d80390a5d59a6b349688a7171a0c9c556cd80c200a2b65c5112c095a6e2e3933105620894b4d883aad5b0d84b5656c98aae2de29afc36726bd5b1e1bf8fb0ad8b08941589684ad8757340565261844a49828d7c2ad0c61162e365836105ba1a3c2c591af090545a616e866b22d15b069f8865ea41b19ac36584732419191e2cb8647067945a62399168a14f4d248534a158c9e2852b5fc1691bfd5af622896bb873a4be2b5cc15d2ce95ade1719642ad6b27dc2aa89faad671a442a556b18ca2195c36256afa4fe4cc2b56c83f0e1e20cc8d088390f8e1dd4335832d0d060b74afd92d106760c8418f965f0d3a0e141c18153025a047c0ff877183560b043b8873aa2d31a3c8b44aa3844e0aec9a596292c911d6e2f28aa28ac70cb434182dd067649f4afd965f070a156c19094ab063e08ac2b18153034e047c3ad81e48aa3012c0268550ad5716c413a550583c61d6e3ad873aa6934d2486254a9a6624914a5443238bae14aa16fc32106460b7c021950503c95aa61bc837f2039156e2ad867f0d354836285920cad4f08ec11b8028ad4b155485c51ad8d9e0b74968868f2359573e35295ce8fa71f4c3c3534986f63fda3c8c36304520d02383c489207511d696893492bf50cee1b09366845b199c196868305ba0d841c187910f1e1dd43e3917b06421a74b2f927d26ce12cc115822d02a60cec08f84750e0e1ceab51c5f528fd5a8628585eb0ff9548e0d58a8ca97f0e0ca5f878f0b1e548a8b8c66722e152fe1c187930f1e1f748bd94bf0c05597e333965ead3f0e74a484f19a01205bc78c569d803a045a8b8c68122e15a6e3b1824aad3305bc1c3569783b25a2c01095a8a41b1a2c95b4537850e483429b454d8eda1f74143860303ba1532a55c229056a52ac19e562185ca08c4b1056958b4616c413c566d87265a2aa26c22f289a59b2b49c2bb1d0d51362ee822f0a1a4d540ec944cacdb14342eb93552cda5a2ab48c2bb29595a3e15d8386ac5b00e401a8270a91f199c1ce962d291e5242206c40d0c0d5a26a3196890a515a361c99688ad174d544a5968987de0eb29c6c67927191f361ce87ccad0f57ec57551cd8b9e4732b42c09f0b92092ab41c07700e20b3a93dd66f03a648c493d56819e123eac0b48e12acff3c7c716816f202159f62e487fcacf7086c167567982ea4042b3bc145285159d611982e306aa0d4299bc355266d49662f29258875319e41d444339e163eb40b48e188847108c21985b2ace73ecc80181651c4559c6ae680a8acdf56a404482788f9b16dc2af94910f9a180ab36c3910b65598607380aeacab167c2d48436a31b46341a85279acaa59840b89278acd7179c30143a98baa463c1d48528acd30754014453f8a7e3fbab33c391075959961ba963a8a7f14fc708566387f216ca1c7c6710ade4ca4294852d07c60e3c2ea83aca4f359840b58f8ea42749e4909817102e636fab30ced102ce3b8ab2fc681094a1a72b2acff71e16058c7d6564bacaa592c4ff565d9e263ecc0b48e22acb703a43e85659889a10e2b2bc21d05b1595615d82b114e94296852837906f63fd2b29c55b186d4296852837d2001594613b95e50541593e13b95e52725593607782d8ac970ad44ce43498cba0d2426c5233a46607bab24c5bd0495591e19b830cac8b01dc108811706190ea60ea83a8ac8708e41ba8352ac830224056563f8ba218ca3bbc22905ba078418f82870eda1dda999c231266558f6b1e836506c22ae2b1ecb1706d22a02b1dc23923dd58e615a9488a97b19a4b1c94bd2c5958e62af90b0ac6f1a248b591a1242e165493e56358806173c93d56338cfa1a2455a5631855a18d2b17c5bf0cd21472b16c55f2bf558ae2e19260ac5305941c35627909a1c3c423877506560e140948320ac4b19f4331878f0f1a1c2c8b5940909054986158926124d142c62f390b0abf71a0cafd5623a7ee0c22b10c1d30381587e2af940b1cd152262f185b71cd2157ca44561d84521b5493f927cac33120c41991a106ca1a2493e8595264d585611785d10b65584e2f882b50f2a493aafac5c10b8626e2ae2c5c10b6e2d52993d327242d2f562af8bd4a90315e4a4048038d9a200a99dc5b9267556c62dc95f4ab43080cad840578256015a9cdc50f273553362d095a0a6e719f49b9533f89be4cfa1cbc04d072d1e263448788a9170f84a4553158cd64c528efc5b923bd42c62dc90b08f4f19f43d354af810a5712005c0cf001516662f794ae8677166419d4641899653322c8c5910c81582e16e960aa9c3178ca704121825a048225cc0cf0971093e069824eab870f6cae155b3825a56caae0c0cf2b815846273872e9d7f00d475f551d8ba25472a30c3d328c151a60ff9468a60b19fc98255c781ce571a1d1c21907451e5e2028796ac1f084cb0a53df83f24f7a1d3c401074d52462db9490906317ac41853dd842a4f72a01c0cf28054ffe06d93fe902f1a1440b480f824e203a403c685100d1fb610d87ecab7f021cadf560d828650a2048c0e10121151e01f85468a930f8c2a4555d81ba55729aac67926a94c7e1f1931ea3f306e48fc51e1807247823c4c36f0f124812b05c22706de0cf2affc56f0ada1bfa401c50b100648ea99dd33b29c14fc617393f0abeb4c9ca705161a2c22f342dc8bd10b762d3c27895f4abf70cb434d544da89a))) (q (ReplayFast.packedGroup 6 0x19f433383651b260d942c886470cce089c2c996dc91731a5416a864711722bcc4da8a851632027c19684eb2e5522e633e866706ca22e46c9c9a713ba0b74239864891730d942c886470cce089cb6e84eb0b2717242c994ad2e4921b634a82d508ea0d743238d930dc222e4369caf3136a2a1458c809f065a1294369886d1c9922e634a82d50cce22e44d389dd08e612946cc940691732b4419692d111721e0a6c9c69505aa191c5ba84eb1b2626d45428b19013e0cb4b95c4a51c9621b487b4d9389d61a5416a866717f611cc2528d932e56501c4d3572b8d2a0b5427584a51b2611cc333971da35a2b42b89c2bb2b721d7cb4256ebab721d7ab72c5c9295959a6b8992452dc9554685290eaa6f75b3cb3452618c8e2bcc59684e92dd5493611282b126f511d623a86470cce0b8c92680ad24c2269c4ee971d13e5498634a82d50c8e554433e96652e560cb441b8a5324c228bab95c69505aa2a4c9308abaadf30aecb7c57278e5e13ac5b955518d2a0b545ba8bfb24c3027c2528e2a90d30dac2f8970288eb191c34a847510d121b69f180ae90d30b5458c84a5136a2bcc04f8e2b015e02b4b2093cb00e200747dd900f022e058c78e447588ea19f4333836524c221b443489a7065a0b74b1b86490b2e1e34410847308ee1dd41c283830d3a1a6c190820901ae12cc25892632aa1498634a92612e4e5ca633b9264ae4f11d41b282270cce191c2c896dd0b9252b426d85932e4b5c8c16e8aa0ae470d9433e86670c92165c23987c727162aea2c9c6670c8e0d942c896dd0b92089c33e84a515760b74b1b8789013e19243d8859308fe106ab6eca9316ba11cc8d656d18e5202d2b56d0b506fe438ab48c039006e0c3aa56c5ef07f6506a930c6950df649843238af3165a13a4b92526188ea191c3339261137a27c44d385c52c31498634a86fb0c8e199c93085c905aa44842528bf92c322aea930cb7315261d462e3961888eb191c333869524c225645ba8955165e27cc568958f0b92089c341832d05ba5a449688475295a30ac3c287830aa6082415682b1057219dc2e687b30ec61dd43e38a6924ca0c7c9c585f709b612cc25886310e2a113404f91770ea210741ce81cca4c35c8c93086672d5a2cb458c84e92db95ab634a82d50c8e0d845678abb09d25c9a930d7232e52498433389b5165a287454284e924e60cb49afd24526bd4986b56926113e22b3c15894aca4c308a433384e90b8a49cc41d8833107e1d8c8d0870f24fa1e4493089a6ad5b199c5338a0d2da213a4b569272ae535c8c333827d165e27cc6188ad109d249ccb4896acae4f1294279911eae4b13cc89157238c8e199c5798b73137a4cc441991a125a22a4ab90c36b279146de2fa91b6a4cb1b9c93286e8a36f15b48db918ea97317041ce85cd0bee0b149c8822f07f250d413b81c3013652e49c7571787360e749aa8b24ae2b5b6c4f696f98562298ab79cf3d22ae12248a2564f81ca515aa64c22f0ba20b14b27495185762b2a369c695094a0b5487c46478c8e528c32382e312a21b4c1b4836b1c1e2832369c6950df6191c36996f306aa5322b79c667134e27c4196934d10721f1cb2f89dc8da7254433e864705c6199c36996f3065a20dc7078a632952299ab79cacf2e2a2b2a369c6950df6100c4a8867d0c8e199c2e786d3065a20dcb798a672e0e5c0ab79c2390bee0dd4b7c46d3959e13b42e397030da617c45648a0d0a1e4942a64c69502ba59d416a96f313b925463238ad112a230c4a51c5d90cee0d5ca644951865a199c9a6883911731f1cb2f8bfa8c8f199c32388b9150a5c7458c494d8bde485a45cc4030c8e19f4333836511720b740d384f10c9211c426c8151250a45f419d41a785ba0cb41b2867d0cce58dc32495e10b2e1e3441084772c321dd41c18385271625344a8831f064207ec0d381ab09621c2439a84732a8522e6323836508061a5445b88b92e422b3c2ec84f12dde50cc37f89a7044e0b5455d84a52e2e528c1a0571782a25c5c1bb85f72d4d5c861b28667269a5c7e419916b27655c7625293728c931b34324571babc25862323c667165e2b44341832d05ba0d845fd84730c8d5bd60b58ef08c8f5bd4367917b0c8d5a9e93a96a709b15c66419916b1cd14fb69f68c24ae2f44cc0b3816b20361f6479357158bc65c0ab89cbf926622772b83c5f12e0d5c46a468832ae1f0894b15570d8bee473ab85c6e11e15165e3c185968c93164432492b7240e165e42394c08b23165c2c8570986d62872b83c5ef14754f3e2f8836b279e485a928c5f724a15c16890911109123c8ab81c5c7264d58562fb9614ae030dfc86d56ff86ca5bf61b18a68adf7083c1675571aae218d2b7ccd730b655bde0b0815f24495bd6411965eade71294890543980ea50e2b78d0431e7a05bc72845638cce0d842b156ef8cee47f2b76c46307615bae3338b192dbb1294b6e56e9899e33f2b72cabb13ba5b9452946478c8e2062b73c56d0c61162e239858aad4f11ec23e96a70b655b96196935e8f8b199c3e2938aadc718ac21d56e187d60ed2b6fc39d16495b765968a850dae4c2c9c550cf89f2433ab6dc2bb056a265ab6cc32d06c24e2c41696d78e1e0e12b6ad3e303655b4e9f19456a80f1b3c16e8683280e4e2a9c8c5db02764e42b35c2b52cd55b465069691132d179e15a85e70c0d) (q (ReplayFast.packedGroup 6 0xa340f652a383f24a8aa2cc7390eb25162bc4c08101695e1e1319476af0b19bc371578387da00ec02380e125295e06814903f09123bdabbfc37d21dd5df609980f521915dee07382d8aef3173cbbbc6fb0c5d5dd66f881751dc920ae0d784e110554f06bba81a7035e12b4bb5882ba78220aabbac4e1034d5dce0569641047e0d42babc6152b994a1e2e796430cb64a1c92847efac5e1fbc99c5747895213f49178698a54b06bc95256e783160a923c9c32d06c2000423c869517a606bc1c287930f1e1ecc8bd870b25a24b8c93e89db14a2088c2c7948717de176c5c88bd30cee5d3c1ad94330dfe532c26d82c516b65d5c13b56afad5e4b42a8ec2cb2a394986286926088ef196c23b538f8cda4e3ab3cc16f2cf158e61b59638a95f0334a57400b87a2002ab6cc5cb2dcd2536343894ca77319b49dc46478d0a191a116c66b045946c633691b0a8eb010ca3a565f8aa6155c2a58c4aac4f155c61d4a6f94b629bc1dc8a40a89b17dc162944ca92b0fc42345397889a10f2955c67725554c2e2e996cea5f301b401c803700d60cdc1835259813e272a43fc39d10fd3cb62428f2c92cb01c4234487f889e4be23b8c4dd170919962f086008b2f4c2c8ed45638736154c95f451f84520cf224bc5bb24b111e60d384ad0cce06bcb6c4325858a0a92000c00125090c863ba859684571fbc36d4001908e1dd41b782dd0d060cb418f87c70002199cafd81ff2cbe0c84422917b25a221343878d9926ce0e0c1c2856302a61dc2000c84522f64b441968001109a1c3c1b78385035e273a07cc2a506ed000623c80010cca199c196884d0e1e0dbca4a851f1791000642387c700025dac0d34001908e1f1cafd80010bb64e5c3ba836f05ba1a0c196831f06424e2c09681ff07c2090c192884d0e1e1a5437f85fd01f2243c11540f98bfa03e2115cd9912c90006ba382dd0d060dbc4238775064a2134387884522f61f1c19692d1063e000443f89d91b320e0cb1383850cce07ec06b95fb2716158c1f08a8c80035dcc00086650cce2f6a000c8470f8e1dd41b782dd0d060cb418f884d0e1e0e140d7838301ae07ec190884522f64d9c07b96270b220c9442487f10d9e57ec9c592b70aa60f8424b800108fe08aabb9c32d08f25256426870f108a45ec1b79205292a0e0abb8c23103d95dbe4a58c1aaedb12a45e2576b8cce12b49c55589831e5622bb4d0fd21ea13e480254f98ba217dca7c57678bee18ba8b9c68317b60cb43339172aecb114c30357638bc61802a03c5ef280d5d8628785f9239d5b9e2fa96e6a31f17d42b6918f084e18c23c0c82310421c2c8b58780aebf113427e432580860104192575d8f5e0ef2badc6930cbd5d663a587faaeaf026c60157558d9e17c411487fc8dcf19dc373575389ca140aba8c4e10a015d3e2ed93968fab069c5e644798faa11e2ba6c3e10e2d5d2611785f7058a0a8a23cc4792e922f44ba3c6830cc65c6a23cc4790fab0dbc19696370f1a147a38cc1a1054911e62ad974906b6273a000c4b70e321f54000847881f31a0c1b782dd0c92165c3e387751b320cb4b1b938b2bf60c8418f878d095207fc07c8383070a1dc63b8954292cb0e0ca9183848ab7582c903884d2509147e0d7838484570b74341836f0b2e1dd41908041063e07ecaf08d992e8e090c28f8709151a1c742f1855b0f1208ac0f2451f8062147c4a58964ae9712b40d357498cce0dbc34182dd034e12b42cb87c727155d0e1139742ae8f1a0cb8d573f8be25cfab8dc2dd06de5c6a7d8ce1d1ff605947d85745845e0a92ba1c5e30f115d0612882610b655cfe2f78a40a92b088c1569494ae7b08cc167537b8b9619e49bd573b8332461aa8dd1fd080613c4327951aae731744317573787e6541ab9ac33d24fe1b6ab99c5a90549513e2cf944eae6316e436d544fa89e10fc1f5846cae5f136c26c572d848a3942b95c5e30bde2e92b93c049008e068ab92c65d09b15c8eb8386eaa643463caf89320ae2f089c3c4551d842e50aca8e532b87f618049958448adbb173433a91b6acfb483c911566989da52e2b18c2a104264c02ac7c13f024552e62f1933aa82f089c9f4927f067950263678227280f0fecb3e52f78cce4bda939c21303e54986287857d1b3d107604f839d0b861fc43d9876323621074b428553089a58c28bcc1631e7136661b885f10452505a6c9c5b1054d35762d582769263172c8c7492f8ba209d23c0d4090db5191e2f485388967089c2e3878089631a0425284730f9e1f1c24d932b22e111de326850d23c20c2223acb7317521144614422d89d249ca0d3c4752d72069c23a943309b6191c1168af3150a2c6423984a52e2e1f12116cd930d2a0b540d3847506b6199c6cc8683065a0b746ae892f12622fec11696370c92165cb91878d104211dc3ba84b309620e14afd8321023e06ac10492c49b331a540d3867708ea0d6c2ed86e50dfe0b54a1984db0c8e199c5498abb094a44141bb822f29725a5c5634d5d8cce35720d3c4752d72191c34a84f32e4e1bec16a926122ae129455d81a717f5364e1b2958e9abb11cc2528d5d280d22e61b2917890db52d41da83eb0c611b4e0569641011a13622c9d59f2cc218ca23ac4750c8e199c34a859305c60d5c27986fb05aa383cb3484a52e4e455a2c9c4750c8e1a541ae82d510da22e426d86e10da6) (ReplayFast.packedGroup 6 0x20ac33b86610ca2192c58a8369065a4eccb0f884717ce1f1cafd93050aa62f8494881dd1c1e05745279675104e276255ac1770cc229deba593728fcf137c0d34665966e000457146378daa20cc8b594a6888f5354424428b8cfa12b431b932c82ef19940bb87e70516111c41584e7267220cc8b586870cc25c6c9118bd88ccb0a2c4158177088e1f9c2739339106645ac94286648fcf1f9c3288e0f0516111c0bb882b09ce4ce4419916b0ce621fc5738a0e90ff0da43f247e78ce6111c145817709ce20ac99c883322d62a2434486eb0bde2c12332c67315811916907924e82ef111c1458673105616fc5f687e710761ecc26f8bbd10fe2e0c332817714061934b868a792d722cf4b0e86730516111c0d7882b0b7e2fb43f3883b0f66137c5de887f170619940bb8a030c9a20ccb868a79107e1c3c8d088390f9e198411483630f225cd41c2838702a619141038057093a30423f9c4f322891f9e339844705162fb441585bf290513fe3f9887e82ef111c145867317da20ac2df9483156a20f43a2870d10721e8c332867314ee2e0c223828b17da137c330840302ee13fc9ab839b1706173c26f843b013605ec244850089ff058c60884a3279905de14586730fce29dc5c1864f0806462455a839b107a1d1438688390f4619942e7844717da137c33081770876026c0d7817882ef2fb4226842d02ee304416a84a308e612440b78de682ef05dc24484fe8fcf054441991a10ce605743f38b3c956b19cc3308bed088e0a2c26f88390f46473c6084a778ce62fb441584470516137c2df822d10761ecc43f8bbc8ffb283c1b78a22888f1ff43398b2b0ce62f3c145882b0daa20ec3d987f1156a13bc20585bf0cca19cc33b8661073a4ee40e184470df629dc4f74ab58ce62dc4145882b156a211438586d4956b19942e7864d0806494455a867316632994573c36b24d52ad63398c2e94ef107404f91aa888f08cc2234a01a49e1bbc2ca94048ffb0a2c41585bf0ce6198461796191599111e2e8967506aa59ba145c6730cee314c3398677166229dc145837315cd0a2e339867717022cec5988a770be22ad43668beb0cca20ac284864b17760574b3a8c2d181e2804251868708e625342e18849108e1ff43b687cf09360edc1dc8447188e0a2c2fa936aa39f11cc8e7535f8ba250ac3194ca19942416a5c0c6770ce62b9c33b867317760b7434486cd0cee19cc5f5882b0a1219846078473261e2532598c6770ce62eec5c08b3124952e06422917b0cee19cc5588b810cca2cec326970d1402582c57351cf894612325c0c6770ce62e04598882b0b822ac459d8ab50a122eec36685ef07f65062598c6770ce62ac48e74ab58ce619dc55a8b3b0b3616542c7822317d61994415864d15ce1a245988355140208941b48a770bee47345c0839d09d6027c20d948d0f612cc63398677156a2cec1118651246d2ad62ca858f0cee19cc5f5866510561934114822714ee2804b869615058a2e04573868906de2ad4a1a81c3271e52343f54ab586de19dc3398beb10562e041ce822914ee19941138a01058a17442cd858f04460c0c13a809b09d6106cb1b87b08e9f1d3c3bd46658cca19cc5988be50bc62ad4b198673105619dc5f585bf0cc24c9a55ac6650ce62cc41b48ab4a5930dbc56651cfaf3e2cea598c67726be19cc61691cf1776114c27092c916615e8e2518c0eaf3f0dbc573535f90564d7c33291cf0bc619cc419916b0dd61a243438ac0ad7b05448c4535f89da4ce28e7c82b0ce619dc62685bf0cca309ca41883322d62b865da85ef0dd61a245704bd98ce62a9a598c6650ce619dc925836915cd2b4e2f1924e94d713a411591b08ccb20ac3398677189e314c2db86d510761f745698a6b189215543324a6b8ce6313c33b8c5314d629e45988a0310561b5441d87b30bf220ac2db86770ce6314c5f6864d09da473c5c196bd17792cc633b867318a629ac53c8ab1167a1984b578ae895a719cc5de8453185d2ac63288e0e94d719cc627867718a620ac2db8bed185e520c41d87dd0bce114c5de47e7844e1f9c574482b8ce619e45588ad30cf219cc5588bd91056198461f8a6b10664d32535cb310ce619e4558865122d648fc7078a6a96632ac441586790ce619845988c3f267b1a24b8d4ab18cf24cf45588bdc961b4d7c9984ab1a67a19e4bcf8a4915620d9c41586830cc200042f88b0d2e065ae44e857a18bee4732bcfc679267a19445588bdd0002383c5865635a44612c4423533d834e06bc99e527b869649ea30ec61d0b6547fe2f8822906e247fc9a74647808a010c32351af889a46ba99ec4ad1056137c330933cac4b173c9285173865a58941c24c3d908a1c2c9a74bdb86ca485c56ad20f28191e0626f976b06d21e02415c6790ce619dc61e8bdb034e2b545ed84ad105645caa50d63509e5502e33e940b29415e7690d9216af372f9c5f5855f17b55e66afd8ab6af2f0cb455b57958aea18d298dc44f07f64c6aa95d52b0ad15e4e270903aa65b137c33584ad0cfa4cb2bc8c3e7078957ae07582d8a32319a49984b2787e657aa580cb01164d2cd615d84969637113c8c84b0f8d0e497a580cb0f22d62c6c5808b34ac270dacb094b0f961e138458d8b0f09461f7c8d24b01a4462c02bc7c70b0dad130e22784e509855e3631886350b9a1beabc5c20f037a))))) (q (q (q (ReplayFast.packedGroup 6 0x5382608cba724462fda607c5b909051e1e1238b2b185e0d94566884b0f0e0b7434494c097b34d3c5e74bb386ca28025c0c36d25c6078496c8286956308640ed42e985d208f41a942478ece29941238acd06ae2ac2598d5cd014d2ac661786890be25ae44f782b1044a28dc61685c7242e20a65588849108a1d8c385824b02e61ffa123ca6502ba0b8c1a78177185e17c456686892d7227bc1588225146e20a441b8849109a0c9c3b1876d0e1e0c249ac8287070e070c18c824702ca53dc7a24b0d813e380a56ec5cd0dc92ac62f8926905161e3431c948c94ef08449fb4a6b848a317251bcacd06d230ba502c5eb241118ee31d86da905b101c1cc482b8cf61a14b6e8c2090530dd459848238dfe5d3a3f9c3552cea0b8c9c6967725e91f8e04480288f5716fc9ec469f8d122b32341d74b185e128c608467782ee00e401b830c8ce705dc0368039006e01acb234643841a591224dc1af20010c0e02192a285174cc4922926882ef126c145867717de0c0c0bb882b0cc21b5441c87c72bf62ae227fc5c12362137427f45978ba257ca2a5c1bb0481126e24d8177034e5d2c2cb84df105616fca41883d0e1a0c0c41d87f10cc220e43d187c70d3e58bc28d839b0d32190c341849103860c9c08783070a9619cc33f828b0c9a2b7c2fa91cc8ce719dc33986fb0b9e0c0c33c85b10f5610dc8ac844d0b0e5c0428347ab8b6219dc33986fb0b9e1eacbaf843a8f9706bc28347ab8b56173c04580a72ba5165e145867715d619dc145830302ee069c32884790b2e2cfc416815d1c1e1c3cb3a8a7b140a0d9c8cb464b84aa53ca2cbc1a70d06476a2a5c82b0b7e0c0c145866114d62a6a252c32d1701126e41584a50b7e126c181828b02ee2b1434181a70b2e520a252c28b02ee19dc252882b0cee0a2c62885b70606152c406966b156229ea2a5c303051605dc33b86610f8e5a1a24dc303051605dc41586770ca245c441488230fba1c2c24d85b70a962bac23c8b3f2cd6383c53d454b8cee20ac0bb828b060645c4411870b093616dc51b449b94ee3142181c1771056157c145830309361eac5bf8be915ba3032181c7ab1056126c0bb855705160c0c5bc8be32e961f2c60344e988f22aaa181c6730cee13a437d849b0f562c341458bd309c619e432585f50aa6152c2a4882b0cee13cc8a2851720d20c0c89144e98cf2192c2fa85530a9615243d58b0d1056126c33b84e90fe619cc33b86fa8f93432c28b90528f5720ac0bb855705161eac61281af02ee20ac14585570f562f8c24d85bf0f9230923d5c82b093616fc0bb855f0aa60a2c32587ab0a9617d45f487e318561f26ba584df0f911f8e32585530f56152c2fa81771056157c14581af18551f2694e94828f5705dc415855f05161eac57281771056157c1458be9093613b42df86610db620e43e3976b18551eae33b86730aa617d432592910806173c8f2978b2ef1126e0bb828b0cee2fbc0d384e10cee19cc37d849a894b2cfc23c8aea893705dc145867717de5d2c0d3864b10562ecc2af8c510aae312c1db864b0bea0a2c33b8bef02ee20ac3308c130d0211cc24d84a50f9e1eac58687e31042173cba344a5894a1a043e44bbb81c20a54b7d4bb38aae157c6288c4b0bea597a586c28b16b605dc5868af908f22a6a586c677161a0a2c5c24b0d97660a2c47c88fb02ee20ac3308375146a2a6ca5e832d16fe2c342fa8bbb13812ece14586770ca22eca5ddc3550ba249ecb3a4bb391f623e40ae8bb306a52e0604f8e208f9b0e7433e85e30abe52443e687eb0fe245ac414921706f21a6a3f9c40b073a1fca56ec4a50f970e7411687cb26292ad62df855f0daa2a2e2f1867d107620e441987dd0f8e45ac301869b06f239a2540c373297127665858001155d0a2e0bb89d910560a2c2f785bf0f4d12c60ae918885170a2c5c484b1051605dc33093730c6f12a45c344b1905605dc4ec863709622a04145c17713b220ac2df867d0cc22a2c37781a7290620e43e3828a951720ac0bb89d9108a1c2c53bc5bf146f520c0d349d982ee198451b8a77146e05dc33b864b13b228445458add0bf22b0cb1a8aa8951728dc0bb867d105619842ab9277108e1f1c54549d9946e05dc33e882b0cee1984b9088470f8e276456e855715175d2c34c49d982ee19f4b9088470f8e19dc415963915c628dc4ec86730cc2193432585f52e961a642a98ab4946f05dc33e8677146e1bbc1b48ab6946f276451b8177105619cc33b864d0c962a2c2a9855717c217d455ad2912ef25e2c8e64a8b908e1f1c0bb86770cc25e6251bc1770cf219cc33b86612f362f9cbcb940a93b328dc55a81770cfa1b3441586770ca2192c5458e0f02ba59d4b9f86eb109227645dd8a990cfa5cfc37588490fe214248d8969f25ee154c5c08a1097770574b3a89aa976713cc8af4b818d9a209c11281dd280e2ecc9488bb693b314245ac8a4f2bea27648ba8b8e95172a2c51b8ab50cee2adc0bb867d06ca1bbc425870d034e5d2c27091a4951719dc51b8ab5151528de41586d5156a12c441581770c6e19f4419916b0dd61f9e2f78a7e896305dc33e86510c96383c3f38839106645ac93b86eb2e42177c2f78a3d146e12c451c47e782ba59d40bb882b0cc24ce499887e7134518de33e8636956b2ad441586d5167720cc8b5887e956b2ad40bb80010cfa) (ReplayFast.packedGroup 6 0x4c1c1f983cd12b64f3493387f5183a25644aa82cb27c21ae435e851303e2154c2d385af048604ec6188d9b1a5a364447482ad01b60a940c58d01026e4a8c6b382f71a2d23a63349545243d1fd627f8ad105964f8435c850f0a26087c0f885a70b5e0a8c15580e10fea15e416c93372df62cba3fac5a7059616bc2878513043e07c415182ab01c213fc4ad895727c20cd403e44ff85964f8435c86bd0a1e144c10f81f10fea169c2d782a31d5e13fa3fac2cb0a1e144c10f81f10b4e16bc3fa88e90c521c62474d3e10d721af40c795208feb0b2c9f086b90d7a143c289821f03e2194c2d385af0a1a4c1ca2f84ffab1254820acc5af0cb6144c28888a7142622a41b08a2702b20d4a165c4ff0596294453493e10d721af43fa8a5c89ff4f8435c86bd15a22ae43fa8ac485970b2c288850d2c0a4f8435c86bd0a1e144c10f81f10aa60ddc27f8d2d03c22f8c60387f58946366a27fc50d0b42143c6128c1d17a621cc0f0866d29b61fd46908d2718621c2c24291808597143c289821f03e20b2c6128a6915a20d9ca8442cba7c20cd435c86bd0a1e087c2a9850d146a0b2ca9083f3260e5b7456b88cf11962ae403e8465155613fc54d42cba7c21ae42d3850d0b42143cb809307059618cc076945685971434287930727c20cd435c85a1189a03ac09d82cb266e520446789892c3a23a2b6ec3671ae528d69f083350d721af44538a51115228d4a9096dd2e0301d4a2b56fb86c235cab6ec6b9043e194c286850f0c9a4c1c961966e946b22a4453850d14da087c2a9850f07e64c1c03e8465148613fc51a56cdabb646fab64c3f529a957ceaf996c182de059464956b58b4e168431786332a02087c8e754d5843a160aa52c50d0a1e52944fb53ed8a1a143c9f64b778a1a143ca6a8b76ad3f143428992c8a983145ca6054838b4e16843188d3d0a1a144c03980e903b6520ab43d1f52a4159be2d385a10c621ae43194c0398062e42a99d533195d597e3fb8884aca703b4319564798ba33b41228ce8ac8b144c28880692d9958d666a8cd706fe333ab19c6692d3529ae1bf8a6b19d1587e10981eeabeb334466a824518b557ce4208c94aba701b403482ceab7734bc683824518c956760d78c24ab37346c2998d46aafb00e42d785a104ee075c074807c9a0b341428b8d34aaf710a41d7554d9a06145c69055458b5a168426d84372c21544e26f84e316b50b2e16582cd25315356b648b82a983091463554bd8aa6529e2d085a72eed5296501855713f5527e5f1855717d91bc637886d4a9235514674548daaf633c2a41cd15048a31d2115c22b0a35506663a9415ab7e0a9264dcc9b091234d2a05d54d1b39501668b8d3f048a31da9ecc1b319d94f36286850f00ea01cc2c053b98bc2534a9b5c50f26d54ebe15d89daa71f143428796b4a71b544c67f536ba6ae157c2aa8c48a6af14342879653187d4cb62ff8d3ea62b194c32686fd0d814c1632d864d06194bee07d92faa5ef566c67852d98a1a144c12e92c9842a076a94eccff2afa33b2922c50d1876143c62286530c9a4912689cd130a2e35ea942c43d076549ee67a8c6b02ca336a935c6c307ea478a928c1032b3949163608a37241f155c6cf52098a1a30ec67485172a5a33d28e2c5a70b5e4714539520587ea16028f2cd431a660dfc67951db87e211b27a2cf450835473e1f98582a2e30b24bb350698b4a16ac3174f45834e2f4a627cc4f1f3a05b47014c4f82ce05cc6f54c27984e3bdc0b98dcc984f05c46134c4d81d659ea617cfdb1fee09146ff4c2d9fba380c1228ff8848f069c1234c2782ea380a610c1af208530662e395ba98231d843b44c0986d60ad48634bf7a086455c27d915297cb039413a4911834e24425e7c035007241a4b9690da976b175c2b794ee974f13e427b914e970315e42bd807c96f70fec2cc4b719c923f340b48f34965717bca4f4a8b8b72198c54595ba95c315c4b5948298b8e0dac9e482b1044a20a256ac66b279d2b3605480af0ba25732291c04d0a4529962ed86e8946f106c5f28a65189a2b5451b4a6597ca302420d8a6509e22dec51b884b0e1a2c6c5da4a6588362f942708c09275e0b5437f9156946f2b8462749efaeba0172415c5ed1701200e2f8877e8f6b17a411385c910051e1e1ab963a8b2b05bc713441b946e106a123c24716564b2420dcbcf0b2a30b420d84f1185e091c59587870c7e50cc4f794a5240e21346084787848e2cac6178595185a106c2c884f1286627bc5fb847315991a7e1618468883720ac8e78c2716e2165461687870f6a091c595943306b6136c5e78f450d3e163c2cd82290836299404d85968d3f2e9c1238b2b185e17bc34f482b96e2165461691cf184e17345e789ef048e2cac1138c2f22e20e6c1ce8c191056518c95f81c30ada45dc610875f0bd252328b8c787179e13ac4f7809f0b921ed48b8841aa39f30bc2f18b71048e2cac8e789ef044e5c4a8e7c5fd0dfe1654ba78c2ca35718fc2414a058d1628128bfc1770b5a1024b60517588e61a1c3244acda35a2b328b8c3fb174d160e287850d0b053d161cd839d26aa306234fc78915991656617824716564b24617824716561a7c2ca8acd240a481c734c83f109a45fa5ecc6692c311a7e6178bd9106645ac34f921698a70d943bfc77f18a618fca0a4c53a42e18e43bf4c4786de)) (q (ReplayFast.packedGroup 6 0x30ee675853319fd2f8e20583b297bb1bf42fe921f059613fc8ee83250a1a14446c38d231a1e0f8402180312a5a0ecc03a83eb081636045ee843118da0354a2b92a119ed2f7694c8d84946b34546cf44ff864a544427f8217064a0b2c329864d0d7e0cdc28cc0792a5913fe10b85130a1a076c09d82f703860c941cd921f0596169c2d0850f0dfa1bec19a84ff0a321fec4c48c4b15d64e3c1f58631058a29ec0f083670fea347a3fdc5bf0cd23ac499c451982764a6227fc5130a1a085c0ed82f7064a487c165850f12da30dc9c783e3193e3592192c4ff05ee13fc17c8a350a3228d42868be312d6487c16591dd2afe13fc1928c3b0bfa2f7460e8d111a26499c654848b1b2a1b8437d86950ad61fec3a58c96a4cf122425684af27e6031c0d894571929344e6888ca31af212b409993f3018e06c4a2b8cf49a230f6c1f08d78992f300c64b81cd1a4e122464c4c039a1a07346904be389fe0be451a850f064a487caa684ff24ce0be46898c030a664d5c5f18d11184a35e42518c06a6af053435d8336a4cf0c9490f954d09fe30ec16585a70b42143c10d862f24ce300c2998adf06661bec62483570f262c02933c07b2a51487e287851329f5344e51a9267064a143c90f8be31a2235e461284ad1a25487e51a83250aae344e90f83250a1e144494c8d1309e6557c1658c3b26ae13fc2d385ad0cb61684318843b04c65e1c1ae96432cf54d5e2d385ad0b421194a738630a5334a645e984ed18614a6627384e117dd487e27f832518761bd43709181243e106a933c6bb2aa528d627f832518760b2c32985a70a1a168428785130c5a18bca2f821b01de4b640f89457146a053494c954d292256742998c030a4606bc4ab4a3585960c94a998a3499370f146ba4c039aea145c6874a358ca6193435f918089ff0c9461d82cb0ca6169c2d0864d09fe499c51a82fb18764d5c34a83250bfa0b2c2878513066607c48ee8d571a1234741ed8517039a5d642b54a3589fe0c9451a8c9b1805344628b8c979a22122464b4c038a1a2f74aad8d56946b13fc61d85ad0a1a16842878513237a085c0ed8c030c564f74162843b19362f8c55c8a5116b6078451a8d24980713fc61d93570dea144c286821703b64ebc19a80390596169c2d785a10c6209dc04d80e9193624b45e9807d08c62fbc5ad96110b7e4ce441d87b318054ebe2868c9b17b94d5e19293ed27c606bca2b8cf0a4cf18bc35f9563028a54cc8c0c50d0a1e527c5ee44ff829a460435d84fea30305341928c3b0596194c2d385a10a1e144c288864d0c5a18bc372945f043603bcab181f12bba576c14980290a4625e468acd2d0a663622192c2cb1b3e0c9428cc6bb029a13fe19b807b09910c961658d7d006630ec32d850d0a1e144c6cb83d9230207c49ab83251a56019c037807524ce0be417b8cad1a2a04cc2448bdd157213fc5f7851914a24ebc4ed96af162e4f86b7b9642a75f0bdc68a804304860b1495194571a7a035c67f51818596359416582111a56086c69e82171a2a35f46cb85a70b5e143c8c082f9195a12244ed84ff048a50645285181859630ec6cb8d7d0596460417c8caca303090c16582111a56010c10d8d3d03ee0f6401985fd0b4e16bc2878133091213fc5288a8d2e920a9406b818b19fd0c961658d7d1b2e0f640198c3b0bfa143c28981f11a56010c9ab918104860c9493393af05f20bdc6568d1502661224951892b018e01f29d7c04307b200cc16583270a1a143c0928149028a04fc67f8cad199612245ee8be315722fbc27f81df063a548c37843258b4e16bc2878047064a35629c7c5a10b5e55b42d3807d059a51fcabe8272a3030b2c8c082cb0a264d5c28781f11a56365c6cf8d7d187632b4244892d1256276c27f8a510df60cd403e82c929054d5e1658d971b3e30ec32d850d0a26193409d86f503b64d749fb8cff0dc2367427b8f44a60f2c5c55c879317d93566467897903c222a264fcd591a3930ee289850d1876085c0ed813b05ee1bf46b34c4d8436593261dcc9f18764c1c9b586bb0a1a545c37e813b271e0aec6268d091aae34c428b821b05b203bc60e80eb2919313609d82f90dc2313410d87ed05b25454075953119294c1e61d8c9f059635f498386fd059635942878be30bc214345ee85b7125624b4193813b0dc24ebc9be9436a60f0b2c93382f9195a12242458d971b3a1aec37086f6a4cf0b2c6b24c3b993e0b2c37f86bb18762fa46be8d97091232b48c0c2f91ac930ee615850d1876545c8c0921f89c2344a8c0c2cb1856143461d8d5f193e1bf43708c9f0dfa04ec4ff850d1876515c07580e51a1253046824c9f8596143464f8c3b1b37367c6bf85171a2d357e0d78d38993f327c2878513043607c4165850d1b3e35fc68b8d2d26d6145c9798c370a66555c6c44d39a92233fa64fc2cb0ca6169c28685a10a1e14446cf8d7f1a2e34fc28b8969187630dc9ab85ff05760ad49798d9113ee29b40a6945f0586474c6968533078a362264dcd5f1aae122464f4c4d993634e251acd21082231824acc36111cd1fd62d7865b246e0dda27fcbe303c22ae2165d3e10d72143c289821f03e20b2c27f895712b61fd44748335170123a62d385af0b420b2415280e30c651fd627f93cd043e30ac9f086b90fea27cc16c94d08feb087c75d84ff0a1e309461585e10a1a) (q (ReplayFast.packedGroup 6 0x6bc53445358a6a0d543b545358a1e144c0fa82cb06ee350c68f91e50632062465f43298ed604ec1ab88e906520ddcb2582d11a650ca629a88e9110e1dac09d82cb0ca6143428785130c9a181419481f1237a29d403d80730d8a5444936938d12aa33b469c9209057627da4aac50d06fe06bc6828c1c865304ec16585a70b5e0a8c15281950336062c19495010dc232c40b3950a8c0b0d5c09d92d9186e0ab409d82cb0ca6143432686c52a22538c4aa860513ee357c4f949558a1a2ccc6af8b2e8c0b143428792d11d0e1e140d7959d0fba3074a638c2a8a6b23a4443876b06ae04ec145850d0a1e15f44aa832d1ae229e461f8b3d1406312451b85c325a21a342f082bb0f0a34f43fc87dd053214d43028c8d088a2ef2474c8870ed60d5c09d828b0596169c28685a10a1e144c47486e10dea0cb453c8c3f167a280c20d81af1d0e0ab44ff8631196207c48de807300ee06cca85938d14d634e4272842916ed32c616585a70b5e0a8c15295bf032a066c0c58c5d065205b4a8549ff855a169c2d7850d0a262ac453a82a3054a56fc0c58a6a91d3221c3b5835702760a2c16586530cb61434289864d13fe1b0498686c30af62ac453a830d028e56b4aee88e9193f0ddc6b949ff86ae04ec16585a70b5e0cb453c8b3d1406089c96887850ec627fc53a8c9f054632f41524c9f8a1a30fc2e185ad0b420ab431494d504965a141f7809b08762e0a4ffc50d187e169c2d0862f0c5a4b64aa48d9a910f1dac1ab82cb0ca6169c28685a11a86221c4ff8c45193e353c31791ed0c5a4b64aa4950d16661e4c61f4c9f8c9a221c622835706ee04ec16586530cb614342898ab114ea0c344748c9f261a1b0c2bd81472bba56b264fca7506ee0b2c2d385af193e320c152862929aa35241f48d47088a2c1c3c98bbc993f0a6465e4c4586ae0ddc09d82cb0b4e16bc28685130dc21bd464f8d4f156229d43138c44993f0b2c6a693ed09c246024ffc76b0596350c44383570ca619344ff8d4f12aa1b1464f8b3918564a949684c9f8596143415d8d2f25b2538c6779511035e543460e49ff8ed60d5c1658d4306ee221c4ff86e10a1a143c2a9857d1d764f3435b8d4b036654e45978c2b05ba0aeca5f49ff8596327c53a89fe993f0b2c3298d4f248a47b49b549ff8276194c2d385af0a1a143c2898ab10afa4c348f18c44910f0d5c1bb813b0596169c2d7850d0a1e27ec4fb89b70f26280c44389ff0aaa353c53a8cb123c632da443c13b110e0b2c32d86770ca61434289864d193e1bd42bc857b156229d447486c300fa330e0a3830c997b062ca804cb7854a354409d82cb0dc21adc6a589f3031654e2658c13b0596194c98683f307ea1b846a48d4b1a9a13d44f94c9f82760b2c3298d4f294a1bd48f64c45a82a56ea620c19b021930de9e6965697bb5bdc1a94a758a1e144c538c21303e11dae6aa8a71197a0b2c6a0876b0322061c0cd92f70cb61434289864d0cee0c2418593dd25f529c61658d410cb6143c32683191a3a46f4184476b8092012c53a47698bc2180a29cccb7199614cc661432999a632c418c8cd686274b2c675428b8a1e144c13e81f505160ddc68f81e10596350c53882290a1a30dc18c8cbf0626196c326851f0f0a1d8c1948c4b027627ec15885c30492070ca7b830c8653143c289827d03ea0a2c1bb8d1f0a1a078461b961d14e10a2e6229675188a196c2d7835106520784287850d186e27ec1ab8c4b0cd2567414543298a1e144c13e81f5188a334c32d85af06a22f74194826318c205a40b28c992b1a33aa194cbdd0cb616bc622835125b2143c289827d03ea340c01882cb1a360ca4195832d06a60ab428682d10bfa327c4b58c3713ee17b43468357044a459c620876b0ed2171c905876110e614e412583d5013a4fca64fc2d10a1e144c0fa8cd30a1a14440c78ceb02ce05946968d2918c255ccaa686271a553116287851304fa07d46228d1f068e3472622c27d0a1e35640f089772ded2f7613e850f17ba35640f089772dee143c28681e1186e0b2c2d7865b06a20d4c6228d2f19aa0c6465c818706aa0d5c67689fb18960594b194c458a1e0784158967513f52f76287851304fa07d468f8d190a1e144c13e81f50596346c1bf818f19d529d665e83191a3929c658081e1144d0e26286850f14e229d42aa8a6c864b25546cf42cb864a14342a4838902760c9490f82cb0ca61434287864d188a2f7403a807900f60fac1f683370d7e1bd416c959d193e360c27d8c1d13e630ac2aa82bb1a79344660e855518553116192952d071204ec192921f0596194c287864d00ea01e403d83eb07da0cdc35f86f505b2515c61d929d18890e26192921f0596143c1c48c4b186254445ee807507d60f8c6c18c9f09f6515c61d4c9f993e360261dcc3b19ed2f76a96832487130c94a8883250596194c2d385a10712367c97989550c5a517ca964955a6d614342878a372c4e31121c4c3250a1a15241c444ff89fe0f841ef8d8a89ff4fe46cb43898dfa13fc4aa82ad064e143c2868c370daa20fc387850f2b3a0e224aac3250596169c2d095490c6113fe37e8325243e0b2c6c18bdd09fe552464f44ff87a601142fe921f059613fc8ee83250a1a1444a9683b308162554a288c3a92ab04dc27d80d912aa4a7a687c50d0a22547a64fcd8f0a66349264bc14923e9) (ReplayFast.packedGroup 6 0x34f20e3c8cb119e07141af85af0cb62f742b041c58596194c2d385a10c9a07140e395010a0e0a2c361926d2ca64f32145c3290276143428985a1038a1934371850715620a2c16581c72a0226b42d3850f0afa18cca02842d27950ca6165828b038a071ca80850f15be2324466850d15ae2bac47485bf0cd2154c53a8d731aa234b436a8d3f040e20ec41c87f10f8e58bc28d832915d219fc19786992b420f6438a80cd0316323a194c28b038e07144748d3f1ae629d41659501119e194c2d385af0c9a1b0c0a5832915ca0ad4b738a12838f07146b381c50516071c575813b0a0e30dc3148ad10a6a535403c83f52d0d14d614581c50c9a143456b82cb0ca61b0ca888d7f0a6a2a6c1ce8ab88a6b0b2c32981c50c9a1b0c283821d027630dc2bc95110c524b6432d8cc317c9141e0e2828b0a1e2b7c2868ad70596194c3268506838f0714145850f15be143456b82cb0ca619340e385078d82483c57441c7838a0c9431485530a1a0a2c56b86690b7e4b6453682ad119223341658d731aa2345c69686d51b22080c0db883b107e1fc4387851b070e0f5c09a80d90e2a1d740f1827d06ee0d1c67381652d3631dc13189ac838b143c1458adf0a1a2b5c28385530a6a2bac2df86d510761f740e282ad0c4e1da457241c5838a14341458ad70a6a2bac28385530daa20ec3f8962f038620f43a288cf0b5a19642d785a104ea026c0e3810f0f161b6cb97817a8db70a2c0d78ad0838f0a2c2868ad70a6a2bac28385530596196c326916e838b0a2c467850d15ae14d457585070aa61b6c36a883b0fe258bc0e182cb0cb619344d6830d0b5e169c38c8a75038a0ac450982a50f96590c1ae41c58a1a0a2c56b853515d6141c2a986db0daa20ec3f8962f059626b4334850f15be4ee45728625038e071438c85bf0a3620fc387876314ea23244668d2f1a6634641c38d37034a04d406c83d70e2a0d743ae834703c65c3cb1a45358db6141c53a828b119e143416585a70b5e196c289864d027626b455887190ea614d46998357061a0ddc15295bf0f96062cafa81672c8d14d6283813b0e320a2c4d686db0aa60aec1588ae5142614d44ff8c448ea7141c09d8719051626b436d86e10596353469d82b113fe284a38cc627186d1b6e283828b0a1a0b2c32d85130c9a1b6c38c8aeb02762ac418447198aa6143456b87ef03860e2236dc28b0b42193426d86e90e322baa283c50f05162b7c2868ad70ea615542ab8ae515d21bd45688aeb09ce14341458ad715d619a42df8653059619342878adf0aae2ba436284a10aaa2b9436d883d107e1c3438785a70b42139c0d78507235e0e1a3a9c28b1196233c6b8875315d63594370937d031e33fa3a9c2cb0ca6169c2d0864d0da21d4c0d786fd0df633fc362814b23ea507c318475385162b4238cc4ed15710e26165865b0c9a0c22194c5a70b4218cc076948085170ca43a9828b193d0ca63b5832905160e243a9871906490a2e3a983890ed64b64194828b059622a46a89305065a00dc5bb48a9864a0b2c32985a10c9a1b04149821d0af230fc4548a692586549261fc3250b420a4c4434be58b5a1684a73843b2bb6029a5bbc88714f10c96165850d0a1e2ddc2be832496ef194c286850f0c9a49ac3604a6d8a1e144c4aac20f03e1221e4aa804b14d91d4e286828b06520e243a988870a1e144c37e82c703e20b2c32d867714d90c4e1898cee94db169c2d7837525362552443c2ad14da29ec36a883f0e1e221c1c34a0394061be23a9c76b07120ca416586530c9a1bf437d86270d8a544438c876b07124b64145850d14da0ddc6b88d0b0a2e35a238cc2c506b90e262d385af07121d4c29a87190596143c28981f114ea01cc03b81b32719280e165931492d756fcadd47538cb60b2c33b85af0b4e0e2497889550ea5073e1658cef0656143ca888cf50066073cae591bd0625255632d93e08ea71dac19483890cb60b2c33b80c30ea606c409285af0b420cac6a1895519de0d745f281b28ea7154c16586530c9a55fc5bb8a6a8363196c1658677187e030c2a988e90ca614343268753140634bc1058a6b065a1b14a888d051a6a0f6c37e896b0bfa4fcc0d88c1c8ea7154c16586530b5e16843268a6b0d2a1b14a8881cf06ba561c13a41cf8aa614347eb8d3919da33a467a896b07b61d4c0e782bb05724fca3a9c7530e961f6c38982bf0ad5280e1bf80d70412280a61fc2cb0cb61934061830c96ef54443624a038ca6154c165864d14d61b14a888a0294d7154c47494a70df1280e1658d4507b614341ae80c30486341ca86896b27e925561658129033e32ea061c5af0b4e4bc432c865b0a1e144c28891bd06020a9415180c3033606549f248e98596194c2d385a10c9a1b0431783248f9700dc2898511011e03f401445358b4e16bc1518a751ae10e26145832914f61434536876b0596194c2d3865b0b42144c326853511d20c0455883890c62113436a916f107a52f438686c5094229a427387ca8713592c1c48d3c91d30a2c29a899d065229ec287851303ea0b2c32d864d061a043c4748955140634cc68c8187063232e2501c99d021e25540a181a50a1a29b42d385a12c961b5441e8745036629a407684e70c6205ec2a982450fdd25562868a6d0daa20f43a28a6909ce06bc6768ce9048a05ea474c99d059656ecac38cef110f)))) (q (q (ReplayFast.packedGroup 6 0x71e2898511006a1f8a0cdc20f052a29ca07ac1c701ea33d20c8c6e11afd03d60c880f502de05c463594671af5064666d819102d231aa0c8d54f01ea03a4a2b40f5821e00bc32c865b0a26144490f8d2100860cbc07a8d3503f6071c67a812f06fa35a40c88281190e011c0cd81cf006a021c6208028839f066c0e3927a833703d469a921f1a4200bc021832f03f6071c67a812f06fa35a40c88281032a321a0c8cd77039e066c38b87270b5a16845468243032235fc6ab8c6b2b7e321cac08cdb2c820d1c21b86e106b9073e0e78d7e838f515c034806101ca31ac0b4950319b50646286851304860914a078d0c830b55dc39340f581ea325c67a40f5832203d4643821b243e34841978043033600bc286851327ba039c68681f91aae098cbc382cf19b609f4042945719ea04bc38b8727016903d60e3818501ea33d40c8c16f18d5061617b8d5681eb086c0c8874b243e3484197819b1a1a07e41cb93db1ad200bc0bf818519b6330407a8127063a51d21cbcd210e323432197cd7701b6033c06a851b1a69071e23b8d5683370f340e34191a43e043c0178d210086066c660812703220cbc38983971aee03542c38c6a872f066c66080f3072e1cdc1f883e50b0a35e22c3c65b0a1a144c06d80cf01b234d46438cf504364f7423b814923810e5e0cd8cc10e6e03cc329865b0a1e19341a68d79072e1616ad98d74869b0534260432f8a1e14441e681c7065e0d346be83d519350d3610f86bd239d0cbe1e686530cb6143c3268d7907a60d320e3c50d0a1e071c6bb41e381925e220e3c3dd25aa35e435e95d083371d4c0cd836706d6071a0cdc19b1a6a0df40c48cf4839f143428785fd0bfe35f435c857c833705646bf821b06be34840218757005e143c2c286051afa4d5c0ff8d7902661c4c0cd8d770c563134ab093371aea14cc0f4836f1601066e06c80cf19ea0614643419183f607fc69a8d7d0a1a143c6bf86b919b1061e0c8819b0632061c660419b83c60cbc6be86970335061e0c381851ad2073c64341e383c6161c8fa41c986621d3c0e44587864e196c32681430619078e0c8827d03fa010c2868513042a4f7463583310ef635fc01680eb05ae189c3158d7725aa03549314191832204d409c8cf50337538c6bc419183c606442c381fd0cfe010c686957f036e4c0a0c8c5870db600dc0fe80430b5a16bc286851306320c546608d69009203ec91287690336064404c8cf5190e336c9ee81350e3a5604abf936c8ea7067c6b445878a1a143c1e685871afd1c76065819b190d1b6e193853526091816286850f079a161e2c383891af9161e1e683d52a5235d229ac65b0c9a4b64185432f8d2a14342878cd91afd078e0fe86db1a1a06dc3028d350a6a161c67a871d065e1d4c0f1460581ae03341bc86048b0f1d242c3877900a207f429a8cf506621da618c8753862a33040c38d688e33090c9ef45878b0e1b6e33f8d35019a034c6438c6b1aae1a6613495be8cff4b646ab460599ea35a40c58c868b0f07741968d0d18064f7c12182b91a6a161c6bb80d518d618140678c868c0b021ca7945878d2a143428785871afa155c2af8d7f0c562b6229ac0cb01a2146e6ab8c8718d611de04380a6871308743138580869b0e5c6ba432f83fa0c640f1432586fe33d2165c2ab14da0a9a145c369140d073e287851304fa0a140fa8d20838b1e5491d41b18aae155451b41a98b4e16bc023804b055505660e381c506ce06a40e2835f02b106a60e2835f0b4e16bc28781a9237a0a8cb4f9337038e07141b0834c83530b2c32d8325038e07141af86530b4e16bc28685a10a1e1934184830d065e4cdc1b08b0111ca2ccc1a682a304ea29d4474828b1406155c53581b10c62561c3628b2f0352073a1a6c50d16660c9459f86690b7e143c58082ad058a2ce42aa85e10c064874607432f8596196c326830d06120c940e2835f0b4e16bc197804b14da0a9c3e5835306b90cbe165865b0c9a0c341848325038a0d7c2d385af05460aac0238534864b0c940e381c5065e0c541bc8d2d14da34fa197c32505963542194c31d19750c9609d81c7038a0d7c165865b0a1a143c19283290cee0d5c5808b33136e0d9c513832f069a4b64061434d8a1e0d3453687191a9e566c8fb950c869b169c2d7896b054d0cbe192813b06520d5c0e281c706ce289c1af85a70b5e0de41bd8317065a2cf437a8605054e32e40c28cec8653071c0e2835f059616bc32d834d06ce289c2d385af0cb6193423b83092d3e0a8a192c1c506c2071e192851b065e07141af85a70b5e0ca453681c714260aac46782cb14060b14b4f83892d3e196c326830d0cb614d63e592d306b9146e1978329064a141e31386fc864b0cbc0e2835f0b4e16bc1948a6d038e284c15588cf0596196c3268325058a5a7c6b3835d061a1f2c1a9432f86520b2c09d832f0e323544326832902765a7c0e282cb0cb60dec680958d06190cbe197832902765a7c0e2835f0b4e16bc53681c714260aac46782cb0cb619346cf8d650dc20c346ce95bf0f9631d40b68ce4865f143c56f850d15ae0b2c329864d0aa615542ab8ae515d21bd436043298b4e143c16581c50a260d7c2d781c714260a8c0f8807700e60ca4697837b27b10ca616581c50a1e169c1af85af038e284c151851303e201dc039837906fa564a145cd4f06f2) (q (ReplayFast.packedGroup 6 0x42c68785592aaa18160b7808e8ab3023c07a810b1a1e54b403c942902ca5662085c0f52a92042a2abc4652799042e07a850d0a22168408585ad2509146662f82fb18c9042e04780f50ea6042c06c80d7065234dc04380a71ab5042e07a85192a5a01d4033850d0a9218143a9808f00764df4085855719c6058c655455782ce05c4649410b8e9a321427f95350a1a143c08187d12a7a04ec3b48bc10e9e13b46008c05127615642ab810a8e9f54d43a785a70b42358cbc3863128162fd23b4c74d192205c41c4474f9b1a05c4653474d9b2a05c465445198a3250a493a45198a3203d2302c74f01e912f602280431a450e263bd8d8486530364ac142999a360ca46a1424f8c561c02110c1f50441023e07a87ef0c0a03d4286851118fe581404741ef8a1a143c1c441b182da333a047d54919fe232467482050062011c01d850f0a2633e41ef808f2a2233ec0d88ced253a233406d81ef0e9a55dc65980fb244a021cb2394fb27be33aa0f7c0db064a333c39087bb049e07bc67e424f8a1a1444ab983b318ba102c041824e83df544467d84f508c2102c20995e518b906c6047951119f633e467f80470076194c28785130a2219340cd8ceb0362035462e8087005203ec65981ef19de1b1434b831915b647dc61d41ef811e011c2888513007633e40d880d518ba021c01480fb1966544467d850d2ae633f427a819b01c2143c10d91e707c633dc61d849917e506c64648ce9033633ac070808f2a2233ec67f8cf907be081401880470076144c28881b118ba021c01480f101f632cc0969475063a33cc14c955c836333ac0218cff19f20f7c6748205006206c438a875d03de33bc6758cff040a14342a494f71876508c65941ef99fe0f7c674820519d6010c01881b10e2a1d7404d81b70b5e086c8f383e319ee51a43b4827d05f253a416741b1aa2233ec0969568811f33fc67c83df192a12f462e80d50362023c098813319de5e0c67d408f919233a467f8205006200ec420819b19d6011c2898511011e49440148cb301e251d418e819519e506c667c84bd18ba035464a8cff07be232467482050062011c01d86530b4e16bc28685a10a1e144c3268ced253a18c4b23827513ea21e44fc81b112ba49446598127151a09f4a8886c506664a8c0f78cea897b3254023803b01ba021c25e812711ca32ca25eccf9097a036c4678cec91cb4944667816b2bf233f2467c0470a22144c01d80870052196432d819d021a1f5ebc38cf0897b579467f88c919d208140188cf907be233c93187d70e2e1eec20584312a2233f464a83df0a1a143c67d84f5090e11845ea84bc919f1434022854919ed23366778cff0ca6193425086970d8a2332464ccff119233bcaa486530c9a544467d86c50d2e233496c8cf0919b169c2d0929d0c6228da464c2f719e122a610f91e69117161c20d47efa8a254b23f1c50d0a1e18a48f1477b9b2a126466447698a1a14441d947198bfa1602302c0f50b5a196430287690e32564426c4719999e00fc329850d0a22193462e802d2be605b4064951119fa33c467d8d0f0ed60be48f48cf919ee0eccb028cef0d8a11142058cff02721a5c38c47698c0a03d43b4877b2a5a01d4ac547cb9b3e4cb46c8477b81ea02c42d685af013200ec32986590cb619340c4810d25fe59143bcc06303651dae28685488ed3181407a80e50a1a144493a8431288a0eba3a9c50d0a220facabd422b8cd216fc11541c78a1a1444044843126c257e2081c0490206071a302c0f52a92181236dcc9519fa05d462e4605830603d4a888cf919f6181407a86530a1a143c32691f719ee111436d81c7020632cc24c8b95172e1d3c67f8c3b0aae2e6c90f86c48e9f1434b6546db8db6325462e81752dd11c66286850f17622eb42aa855908bd1b6e07a84b781fa12da302ccf919f601240268cb311fe33da25bd52d00f2045a1cbc31d11150646023938281eb16b432c81911af6136407a830519e903d607a8ca302e6355c635978705f234d41bf8d448323064425b80f51946194c32684cf19b60e5cad6832f19ea05946ab8c6b085a03a417c86c3238e1b121cbc4cf19b6064407a8ca3003a0bf46358165072d064607a8ca30c0a33d40a195850db616b42d0843b1aae064427946db8c0a33d433fc5ad0cb20c12302c0f5194616b432c85a10c0a35ec26c843702e603f475f8c6a8c0b35fc25b84cf19b6355c0d7816518d635dc07a8ca30c0a35e41ee867f0db653dc66046db826e03dc36d81872582550a36dc50f0a221264b018d748cff03d465186530c9a0be4362460581ea328c35d95ad1a8a0074053953a896f12dc33f841a896f181467a86db1aea0b546bc974b0e32133c66d80f5194653dc66084991782059427d84b718d635dc38ec42d09e51c666bc80f5194600dc2d686590a2614446bd84d909ee24548d146db81ea328ca94955707d235e46be86971a8a0be46ab467f8c0a06bc67a46059aae19642d683052b5e35fa2c3c50d0a1e551a2c2d69d237d146e37086fc897710b4acf44b78322355a1cbccf5065f050ca394325808e1f2a0e7c9dd013e2d720c3c4b72e9612ea07ac0f51a8a061c69a8325030e34d407a8d45031e0de46b4418781ea3514098850f0a26073c635816f030e33d20e7c0f51a8a04c42878513039e061e0c389551a41073eaa797871aad) (ReplayFast.packedGroup 6 0x1a401a84f111f2255c0d9809f096f06bc701449b89b6232c49584b705c6126a25bc8cb1c1e126e473895922d224fa23bcdbd1dce0594769445d8772480a1dfc8c508f223821acc2fd08f20c4e46b819111c10bf645d819111890a661ac818a849f5d2c24d41e79256232c9e0898483570d54959419b807200ec0c88527071e19c44c3898112ee5b3c29685e10bae154ca698884832b1bd4bc241918cea4c2a0c5c22f0bb655b20aac04b008e16c42d482aa81eb05541759642816700b401f954a80ab47ec9c981ec80a305dcaec404f84aa4cd2007c5c1296d00260d5800f19660024063804f198a033c63d95e52b7e06cc0a18054809f06ac0078cb30012013c21680b2809f003c0d5867f1965003e0048051018e46fc00e804f001e1434289946b036601dc0ed930480a3014433f800e80a304ec004871d00120144063808f073616b432c85a1086e509426c4051801e002402880b3a79604ec2794051801e031c0d9805114da0024059800f00aa169c2d795892d050156031865b006a1964051922502ae0432028c0b30012196432d80552b4a0142059c00f0012031c32d864d009e51ac00e91bf01ea0c2413180b281eb0024007850d0a264f74059c18d00ab565464080cf1a6d013e00780c728ad003e00481ab00aa06ac0c58ccf01ee00242d6865901ea06ac66780090a1a144c0288c7f019a021467693dd065233a45369561011e06ac67b838d19fe013c029803319d630ec0db800f0e0a1ebc3ab95c3016607920c5c1ab0012065c63f80cd0fae33b207ac01d05f9015667c80cf01b631fc676847719e1014601a85130a220642004c0f50012034c0648c810356063467640098ab212dcab080f5019206ac063808f073614342878329031600245368299196631fc67d8cff19d630ec67b831d093233cc5fe9491032a0becaf94009831603d406481ab018e00240cd945718fd00260c58559065212dcab081ab00a2015402980c7011e093c14c8cfb19d630ec67b838d09320efc39f87ad0012079a14cc32902920a6497995628533086c2d385af0c56562416b424f81ea03240d58cb3031a31ea0c5c559065212dcab080f5019206ac329850f0c9a1b14536818b0626093c6638ccb197614e414c43138ca61934362831319dd093e127832f26090c4e2878cfb19fe30ec14cc69715b5093eb4f813b14da194c194864d0d8a5584287824f2a6e2b6c5608d8309320634644418b94da194c194864d0d8a5584189818b05325a7c09d824f199a0c6469642998ca61934362850d0a1e0a646638ccb0a72146422e42998ca6193436285670ab9062e5368c8303160a622b3c08f0736143418c8d231a56553424c869717fd15766a583191a4d156607a80c901aa06ac67c818d191512de07a84b701aa06ac67c80d329c634da25bc0c724da12da28cc08f0736145caa6950d063232d225bc3f101ea034c0d580c719da11b43158d0081eb03d463681ab18ba063462a80cf2ac231ba07ac1ab18ba03d40c68c5481eb03d40d58c5d018e033463181b30cb619340a48535061903d662c81ab18ba050c07a849918e212dc62a80cf18de13fe1f884c081eb03d463780cf096e315207ac1ab18ba023c1c68c5900a2015425b8c55019a318c1948c750306316c07b811f0e761ea41df853301e912de0d5818d18b9117634b8c3485fb0bf426c432987e61f8a0e3c38d0775061ea82811c8217189423640f594da3182070c3d524c5023e07a951101ea1434288960501c2156408580e1096e07fc0c3808f038e487c2ac41c7993205bc630410b8216143428993dd243e55620c3c0e10ab20bec085d21f23b903862ac80f50216023c286851101c2061cab981450ed231c20c3c0e11952023c07a810b02c633840c381c718e1061e070808f02de32a2070c08f01c213ec07a810b1a1e1434288818706520ebc03a81632b3205bca128c6e865303d40858d0f011e13ec2188752830f023c07084fb0ab203d40858d0f0a1a1444aaa9573028a1d3c0b28c6e81c303d4286851117c603d40858d0f011e0ca408580f51a1e13fc2ac84b70ed6117425e808f026e0c9c0c385670a32038402e87bf02ca1574652967719b91576687858705f60514a96874f285201d403d8461088a334463e85fd0bfe335416c819b05ae090c669827d0ab9161e6538c93088a065c63c40e1897a023c09b83270a3201743df87c10fb603822b3d59101e9061e08580f51a1e13fc2ac84b70ed6117425e808f026e1434288802f00ba1efc3e087db0c0a55cc070c08f026e03d468784db0a1e31bc6368461088a17f42ff8c5518c6038410d82d903360b5c0c38587048604ec630827d077215742b387fb1845117625e808f026e0c9c07a8d0f0a1a1444a9683b300f210c4aba851900ba1efc22e8c6f02ca05bc3a74519805e00c4016851918ad12f690f84bc8653031c1949575010e57e23b5c76b01e91d4e3028c6e896f1d4c25b8c748ea703d4ac8810a8ab303d4085850d0a2215643a9957318e91d4e07a810b0ab2194c32686c5011e343c2868511076610c46388c6f18ca1a5c27d841a8ab3156425bc08f01ea05bc0b28cad096e33922acc08f01ea15640b78165193a12dc66b45598ab2023c329864d0d8a03d43028753195254b403c8769a852059467047538d2e106a3a7cca72852337a2acc08f01ea))) (q (ReplayFast.packedGroup 6 0xefc48041e78336156c17190890902156c16d82e30c0a06440f3817700ba00ac0cd852b08de11fcb8b88d711ba1bd42e683590dc911fe0158177094a230437a8adc88df11bc240855b05b60b8c302819103ce01a4036806f0bfa0aec24d82d90b020bf425296a5117911be240855b05b60b8c30281e7005601a401b8039007601b423782d90ce60aec23f849b05fa129485d8307215e1ae428b90b8893718140c8805d033600dc01c97170abe235c193830706b30d6424d4673805611bc298819b0ce619d6b8b88c08a570b6c1718605005601740cd85e30bd219cc8ba852b116519ce17188dd08de236a295c52b033511be32b81770dea17342b8846f23d918160f3805d0336238495a91751279156e0cd84810cee0c9c0bb969103ce12941b486890ab624242f79217129e21340d796d68abf0da415d9297248514be01c803b0baa14ba2adc19b00ba05dcb4881e7094a156c01581910a720d6446b849b89362342295d2d1240e21343f244a580ba0bf4462849b06b222b224dc03500760e7404f84eb0ed639020f3d3311066079c24d84a51c1e22aa252d1a122d62ecc0cd449b80ba066c16d82e311560d94a0b41e783ce4cc2240c19b10ae1204440805d0cd64cf43b388588903066c01588570d12017436686d1032214e443888590a1219b416e849b090221dc9218847256e11cc433449b832221c402e806b00d200ec26d835910ba21ac0d9839d035e126c81444838bc6180a240c02b0fee22040cac5cd032911fe121805d00d200dc01c803b00da17f415d82d920a6413c8258ef90916146c82843bf8056066c01c803b032219c429682b90aa60c8e2f1922a85bf07741c042b98076259c293897c80bb0174015819b007200ec45889170a4e19c4490852d0a5e154c2eb88610bc648ac90d924285331a442b886be849f13948d2405d91620ae4458824f108a45ec02e886105320b7c469405d80ba4644493405d80564b4402e429985321b5449342df83364b4443087f7124216dc5ec818b124d0ae643f819a849f20cc8b5819b10fe22c20f3cb3b033501764698769256500ae0cd824f0eae079c191819b049e00ac9f4883322d60efa015c24f065a093c01581e703361b5441c87c70d9a19f428486630d3a017495b82db0ce501760358037007601b4240847f066e3c42015c19b03ce093c1918663266220fc38788390f8e1dd42e3867d04fa00ac24184a5065a0da4afd938b0e0a16741c283e1026e082415c856505be1f6c020805c894b00e401d88bb1182172ca3144838336079c12783230cc64cc4419916b0bc6490cadc873f11550c8e2418323049e215c23c873f10b1120e19181e7049e1b44035803b00da1fdc37c84a50a5617742eb88f309060e7419b88c1065a43ca295c7f7094a066c0f3822f049e00d401c8275055a14ac24186d5107e1c3c38288c08a5700ec9aa44a5845e066c0f3824f0cc619f401a80390076178c2dc84a504ea0ab4607932710761f7430185530abe14ac1b488ba894b066c0f3824f0cc617742eb8ab50646066c0f388ed045a20cc8b5924311750c8e12781e7033600e401d88610fee248454585530abe0c8c48b44838c0a21c2127c19b03ce248c335824f10fa171c46196190e7e237a127c1e7124619ac3fb8a370b72120c3fb8a37033620cc8b592431185079e0f38675094a19d4127819b25f20d5c1ad870710b119d612781e7033600d401c803b130623dc440822f0fee53a42ee827512fa0ab49aa835512ce23841b29488849f093c121873f0ce9093e0f3824f094b23d41acc5d9006a00ec1ac424fa5f212943b4806b00d201b40378357066e22ac19684c9122206cc127476986ae234a252c227033619cc00082db06ca0cf4903884d077f2cac4574359880613c421f41e7877e1da40c881e712c61cfc1ac41e7894a079c43e818b86b6062a0f3c4a50ed20e74036806b066e079c4618769073a19b401b8035007200ec39f830711be4b44113878509d6027c20e876b8dc238fa0f3c24300d200d401d806d146e0b6415d81e6894b1da41ce806d00d60cdc0cd8069094a1dec3b5824305b20cb401a80390076415c710824521411dee33687cd11811dae23c948f11ba0a6443b44a58ed20e74036806b066e00ec03787f7094a215c19684c92e9643c2252c5c10ed20e74036806b066e066c39f84a511560d9411394ad115d129601a803b09491da60cd89230eaf22c4000873f11a50efe49389830e7e0efa3a9c2a723f60a823a7c041258d1cfe17186728e0f000442b470586d20cb41c1467586ba4be2302c7f712c116d62da85bf0b725b3c4b0458b9de237f40b48f988b0f19ac2c5455d9de65afc7cd4559a04e1c1c779446f85da1b920f3c09f1c29066e0f388cb1256066c23789870dfa19ac2ac965e8a331b24820446f92ae232c0358069006a00ec03781910dea25a44c081b3035e11bc28c86e108da10e228cc177006e00e48c9818b11ce5a4c442449b806e00d401d90271bee1b8478c446f9302255c034803b00de23e4237839d08ae408a0cdc1e7119624ac24d8519130e19ac0cd89690b7e157444281ab11ce256416e931d09da00dc01a85679e7a05a4728455d8cd6232c2acd6af0ece239a28cc06900da5d3cbc292ab110a173447c82d909d62f3a24dc49b130e5d3c28c88848a730d5c959451980d6) (q (ReplayFast.packedGroup 6 0xb5c00a85f1002600e401d853900be0c4c42c83771156413485e923f0a2e111a15cc2870022005415c853911b90ae600a8011033617c402f867510ed0a1e00a81910022066c143867d077e2124422884d0ec645ec387836b08de25841ac88dd00be08a415c887686b30d6400a446f850e00540cd80132c7211bc1ac831288df066c143963906d619f41df884d0e1e21148bd88490ec600540c8801100be2a8c43843bfae42066a143c19b050e48fc4614287802a0a1c46f835986ae4be2143c011146e066c00a8849109a1c3c422917b0ec60dac02f8aa310f90056009801112fa066c15a8015006a00ac034806d00220b5c70d80371e1a066c009897d181200e40bb837723260d1c116c1691f5d06ae2ee843a802b1bf4008c1ab0336004c15880110cfa5c84426870f002a1c14462401583360dac0d580110cfa5c84426870f108a45ec121802b2ba60ac40098037006a08b4159835706260e1c00a934b02c636e2116c19b06d606ac008867d2e4221242e18225056221343878763048600acae98037070e092c116816f1e0d08b601b801582de05ccb858f0c8023066c0d582b106d608942f8801300225c844248845109a1d8c3b6917b0e1e0a1c00a8191045a258c159835711be0ae6b15934a845b004c0cd836b035608942f882b100225c84424876d050e0054426870f048600acae98037006a1bd478696991c3500560ee8983070225c40f088c48023004c34488c50d0a1a240d582430056173400886f5298622f2008c5cd0322066c1b581ab044a090c2f8802b002200544b1896f0b86143c2fa82b306ae237c1209663283506ae0d592f90356004c0f388812c5a1744156956d045a08cc470422d83ce066c2f88013005600dc00a803900da0dc418381ed118a0c9c1c086890eee25c20f3c5cd0cde08b20d5c19b0be2004c0f388810572260c0d582290f1223120d5c0130356238215cc01325ba19f40cd85f1002600dc01a803900760dc41148d99250250749e4863f05b62084422917b26aa19dc1a08967064e0e1434d816502c60efa0f3c19b0be20d6c1ab885904521e2442b419b802600ac451819b05660d6c0f38850856717340bb92f9045b1bd437241e7802600ac4518357111a0acc01581e6833700ac00988a3113a178c02f8851045a0d5c0cd42b3ae2e2222116c02b0026228c02f8851113a178c0bb80370072464c0cdc8892e2e223202fc02b00d201b41ad82d72c59004e0cd805f06b2004c015822d11262234444836f2cd108b60cd80130b7208b40c588aa845b017c1ac82b90025066e02f8359002617f40cd822d0566215c15cc2b505710d66330866b0cd214bc48b42b3802608b4159822500be16e42f1803500760ae41b5933123be5c0c2ce883b089a19ec45e84410a990ae602f80130b72178c01a803b247e0dcc42494b90fba136cb2c8606845b004c2fe805f0336178c015889311122144335868906d25c0a00bc02b002e21420cdc02b00d200d401c806d0bba08cc16b827480bf066c1b5805f00260d6415c88ad11865c6411642b980be0ae4b34801286b3017c15c80130bc623ac45884ef26750ae6331866b1245017e02f801303560b8c33b8327057219ac458855f10c10ae600985e32b6252a442b419b802600ac4478893045a20cc8b592431111017e009802b0336223c449888d045a20cc8b5805e8337004c0cd88d30e2222ac3358a808337004c2dc818b86e2126a02fcc471111004e00982b8802f48fc42b401386b2062c205802b0026066c00b847f10a1005e1ac818b0816004c0cd85c50be2005c43888d7044a120200bc3590316102c009819b0b8a19a400b8fdf10b1005e33484b30daa20cc8b5923f1155004e02f80130022005c9bd419b833600ac44982e30cee0c9c0c5846f10e220dc04f86392d3511be1b582e30cee0c9c0cd86f1056221821acc037007205dc1ac835523250d6601d9355031617140158359111a235c2f8836b0cd24c9c34488aa86b300ec9aa818b0b8a00ac8cf849b112e2f6444442938bea2b820c5c46f033600ac01c803b0572062ca318293111e23b442e836b0cd216fc1ac835527f62342149c0390076062ca3186d1006a218425292f92c5a5a54b718292894b0d54252858f0b1216fc46b8789117512960158893122e46ec469449b8452200a237c19b08dd12061b8877e88ff225c44688890cd21d42237c17711d614bc48b86690056224c158836b09661bc4469832705c619da15cc19b1241079e2f7889083370ae40cd866b005622241b5846f118619f40f393c888df00ac444836b00da00540f6803b0a4e0e0497243bf8aa637046da42b99182066e01582b90336227215cc02b0d1219ac0cd82b911421e0412342b98cd600ac036801503da0e0444c803b0a4e4b9c44b41e7908a1c2c9a6419b987a48fa0c5c5cf0ba2217202ec8b708ae22b2015c05d0056066c366803b03ce1fdc9aa81ab03160ae4462897d12ce238434492430a1219b416e8845103211cc49e42b98056079c0d587f702ee01740cd866b0b6a0ae446e961911810ae60f3819b005606ac844805d057220cc8b5924324321a1c4594359806e00e4b168307055a0c9c37842b98cd6303a0c5c18b03cf1204015805d0336079c336866b05fa0d64189853905c60ae433b83270abd0d660cd82fd06d25c5cb1b85ef1012) (ReplayFast.packedGroup 6 0x197a20ac41511ee39442078e4091ef10442099144882b44fc724841522a523d674c8445219923ce73084451e6123b6101820720a51bc637890ba91873c547308edf1d963c1409588c28ddb0ad451c452f844e4b44376852e91d745ac3f248e98b6608ec3d6482d905a00a2300d04302d63bda2b1c2270b8e46ac19e44178b761f743d984170ac61802034c69100d1239e0a480ed016d2396113877e90cf17e49c846b5a6f248fa177c3ed0d561ad417788670cbd1c4610a825d05b10ef622284b90e560ef21f7c0e907d657ba085c3f302150c460dc831100960fbc29291e12e821c44a4d48e182ee4d4246fc365268916662cc85ff0f8523762519199161d236e26781a291af2784b058c0c91a73b547ca816f1bc5227680e8f2902c63f1a1b9c89d06e506fe0df81f091a3408c20a8dfa919f39f47f282811fe523368308e35048a4302465c6890d0a1a1c55e48c989f63f32459c45711650dce1b989b6918b05a40b28ee891870c647b348c1a00a43e427d90f4917b15545b648bba2225b8488e45958b2a401a45bca6308a228ea28ec66d0a3922ce22889c69163145c41a48af80da4e8c594406d80da2bcc2298aec915b3ebc7e685ff1fa9228682e82451c510dce4c68373133d227644e88a0915700cc018802d1c09229e1b896fd165d0dc6b84837106de2832451c689063d1be62a986f8914326b41b6899c913b0dc41b7898a91332ac4184489782ee0b8c1ab918c9127212c386919a912306bc9a245958b2a3c5a447c2e503b520d64d489d113d227dc1b484e1035e20d2446c22906e20d02444c17706ae499241ad34513bd1f1e20387c68db3140c41a86d8910f13849a24885ae224d3a440cae51536115c568440d8bc6089c15d83652b722144a0d8809081921f61b4868905ba1294af088330db121e61138c5290ef01e49ad456da3c215b48de48718432087c186456d8ada24c2435c3ef10cf0e4c1d84861845e5dc242ec30905ca07b242cc0e904b2016eae6805a8243010409083d32589215e1b492e910fd061e15d82b1146100168b69196800707eca2c8727016a000c0028186829b085418440698cde15c492994df0aa247b435f83f1029a01a2428c2270bc60aecb759648908317d42e685b2880310041cc482b804a045a410c94b103210c49c34819815a02bc00e939e900b00b40188033005e3bf46da84311df5200e35180508ffb16e49e98b0e8ff715d431647f786ca485c422917b0e161b5c31f915a8fdf0d8ca5547e38cda25123e1c831244e488a37cc3270d8d09ee1b986f880d7251c03584e1123901ae49a891d120a25d4019802f094601ac13d87c2878b06bc0bd40c383e607d403d80270789004600880c28fb700448e247d78022221a3e6c01117011f1e008917e8a47004429147c180224a1a3dfc01129411eee00891a28f5f0044b5343a980220ea23d6c01127e11ea600892948f030044a81477b8022535a320c0110c811dde00892fe8ed7004440247698022457a3abc01125151d4600891628e7f00449184711802248b2383c01124491c1600891d280530044014407d802201f237cc1e10d350f3e0fd820720f10c0e1e783028de338c4122905e8d3b1ff41b9837115111a6e5029227129919e60f9936304261b1a33bc12b023919d626d867e860700c418145c18b825aea339c1a713b1190e0bb864285fb114417e46618b7e2f620e3c3cf038d07e6109960680bb0f9c02e40bb83f202ea31ec0cb2b0118160bb93588b8705dc9a0430982ee0c22187c177061d0c2e0bb830a8b6b05140a386c6883b19b420e459d845e59422c0c5a9289d15ce2eb96968ab71b34a03454d8b9e463a29cc5cb236d14be2de94ba8a5719e4b4444b3ad524d22252c3692c6d087600883f5043a4ab224dc25f28ed125600896f724e9123e33786e8890337fc81a847f8822409a237c2c52b7d11260a384c0861b05dc1864447811e31a42088d6a877715cc91e40b780222c9a003c7290f5202dc00383ba877f03ccad9439f828e57b21acd59f0152099cae64051828e0142189c5e50fba1ee4228932a85fb0fec2f2844885730a0c140908e85673a5c745827f1d550a1e27784e51861066e791816f1c61064608f902106f2401208fc37f2efd025e1ec839e80df04b408f406d88ae114457f406b892a18f42474069802203bc04b92950d81017e2e5857529dd0176b0b8918802b0b6c19e4011802200544ab892b127e06bc99f403b9cb63bfc1428f08802b0054008898680733a0c1408fea806f16c421d403582de058c6ee402b845220aa00bc4e12de5005600b801112ae06bc03580690366005401588a7006e00d444295d305623b8c6f78fef02ea1b847fb401786b60acc02f401580225d3c442802b114e01ac0348037006a00e4ae982b11e1a386c0d9816f1859004e0f08a04802301a403680150322066c2f8806b00de0dac15c82b5050e08a4a0e8387002206bc4a1401183360a1c114836b0be200ac034806d00220b5c009928110121e2401a8039002a176c13a85b1057216dc2f3844d00ba00d401d85d90875004e143833903360ae415a836b005601a4036801105ae00540c885f1002600e401d8377209a42f400b8809062621c4b8b82fc862716dc28b966a802f0a1c0cd85f122d656e400b428783360ae415a836b050e00ac034806d0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c7a56bcc8d2022058c7de4881a6a607d4172830888274464593900c881f22042078bfd08252206440836506d229f2440c88106c22be223fc42f17fd104e23f8dfe881f103c2098df71c420dec71948119b8605cc797455d8aba204456b8dd902ea3b3256bc16d02d636ca55acab515ae3bba55acab502de05c47234cb5a90a181a645c16b1915313e62790431ca205947e94cb198be3fe2655c35d04d20c32643cf2302e24052641c0cf01b63a624dbccab190526464db904113223bd20cdc19b2029248e984830e92034a0c4808c871dbd182e491860a991f46a48ed4c3f9c4a323c78a45678ace3f4a4efc9df1dae30fc7cb49df93be30fc0b28dc493bf277c7774cad8826103c6fb4cab9f0e425c18c90f4994f1eb41874ca5a26e0dec8214ca3819603446d749ef86f6431a22cc45308b227ba613cc272de1035606a80db019e369a64fc16f1c3532667fc8e8519323d6c0018fec993b133c4fb4c9ba07239240b78f34993340147ad83191fd9323662a816b1f25180664686011e7a059c76f41bd837a07b264ac1631f81324e2ee825b0b6500d601a92ea92ab255486e4bffab9a46fa599cc57115a2ffc0b18b3299233fe41bd90aa991f05a47da4811902215740b381731b61248e06b8922991b18040b181711fa518063008f9c991705d46f04c8982d238c2643c16f1bd5255683a8533219924fe4aa893e9907434c84b90f51f0e320c75b4c8586320c7484f4c83819a04ac0014c81863a0c648774c699f063d9418a8f7297bb2f746344c7b95ba4042632c8ad18f6319263fd4f7034531f670d8e530bfe392263dc16718ad31e67868f3f0bfe3cd263ac0a904de5732638c17705f21b02632d15321b617fc8ac4bdd98ca2f747774c6f84c65982636c7c921b931ae2fe850f0a1a48143e54c6598ca31a2116ce1b045a3c32599cf0d0bfe3cfa2aecb330ab931a67e58f3302c640d2632c17102ce3b5a5ffc8ad18ae058c79a42b9a0723cd40b18fcc85670ae41598bff218931869e2835c98bf3c340b18fae98b33ccc72381691f95315e8228ff898ab05c40b38ed298a742dc7f781731c21313693f948698930d744fb49d982562ec201bc5a5006d23ce7ff89d911e531162028098986b0b8cbb94add95ba38b40b28fbc837f46f40df830c936f26dc79d816f1c9d2c9e0b98e28933f267c61a817302e236e201acb27006a05946dc4c419f7e3c840b48e2e987f058c0b78de4986f08fc06249a99352397a61ace1902de3c2a607c5a10b5a10da604c3791fdd223e447830a9407280c809488f911e0c1a601c34706b930061bc90b6859716bc1654bff850a41c2383c65b0cb21c1a5fec37b21c92f8eabc8cf097bb05ac7cb4bd98f5a0c2a5eac06700c613025e7c30b060e196c02c4bb18632000a493c041124d2eb6172830c972b0fb41c980b893eb57344fa4b8186fa43b25bbc26525ad25d64ba90349667204476d81651b912c9e01a8ed095c357cc62e96c118ae058c62d4add82e6059c6f04adb9e0e0dfc7874ad99bae05bc7644ad79bf605d481a4ac186fe387215cc2b905652ad66e281731e652a2e15a836321592a060b781711c85267e7fb899f1dc529ce05180a50b1929ae18082749473095413385b2946316340544a299e36058c7dc4a039fde17fc80649ff8b464da24fcc59f1ab927de4fb967f02e205cc6de49f79be659e477349f5880602a24acc17102ce3b72098c959026127a60a0947884d70f9c1e4425784ae09aa4efc1691bf527661bf837d21d127462ee843c936f05c40b98dca935305bc0b88dac933f05d46f7499182ea3802136cf6d21be0c7483b405984da01624c7c5a32d55262e15a88b6930f008c0fa4927808a249a098c1311d8204ac7724985a88659324c1c1f703e607fa4c0c02f006200b46da497d856a28a24b5c96b0406082c833497792ee43a47be8319211525de4bb8f6f062a3d8a4bbc317063a41ea28bcf851f16145c7ae4707821a1c1a4bacff70bfe41024b7c04112dd25c6020897092ab035c4aa493f927e25524acc12f12b124fe06d893e874b00c428b83db074925c602280431ec125be021803f1cc522f645e8b6a92d7416410290fa878317841e04969807e399a4b3c5a5046e08bc9c24131826204bc0938f4e92c7031c4ae804700f92586025807c8c17182c73b80c91bdd25764ae896101aa033c6d149619bf6032473e495d81a203640658daa91e7428c1bd90c0918723cc4614959826a04a4761495783b60c324aad40327fe3a4a4a7c94f219e43524a7c4fb09ee434210ac21504360c32305c0d10196369a304c60b0b1218224a3c5e32ec6232cbce494585760ad44c84943856a263a2a8c5f90aa124860978920916f17f451488b7145d24fe0668e7c927b0f448a54935837e46f41874931926213e427d91549263454427b914c9257091441a4927807e3992458c2451161248e06680d31b45246606b8918924304cc0938f56923b04a409b8ec692330334742491785760ad442a40e1808a0382488c27f05063962395c5a10b5a10ea0e3c44509721cac0e341ff922207fc10481fb20fd07fe488906b03fe42a2488c1fd0416081c8394909a10207ec85549058282148a40dc20f03d911de40d847680070a04001490182ca058c6e640838106020473548ffa35249b247ccda71cb605a473748f7ad1a) (ReplayFast.packedGroup 6 0x103e343868915750bd63a8846505ea3a746709729091e079c2d185d9081e136423e95b715ae206408b8add10ee15fc2408c53137a0aec5b74413ae2e2b2a207c2f51d3a1194670972903ce123c2ec964113ee03f4b3b811700f221dc2bf83b50826314c0cc81971272103c457964b2df21b3c4f689dd139e20d44d38ad308e61a1c284866d05ba4c3a670ca650cde19ca5f6c173200d2a1e251979288cb119417a468390fe2a1a232c46502ee532a232d72903ce119c69384648c731a0c5e384a909462fb217ac7510c720bd437e8d052246405494c91231a8233848914d0597f22cb46188c290d0e0d942f1921722464054422816722f60cec5674ce182ce22e243cc5b90bc621e25fbccbd18552e9e2728b668c730bd437e8d2322450e765d38bf685eb1d4417a8d05073a18e44da8b19165e2cb43ff883322d6488c57f46399a0a0bd41ce8d2f1ac218e45fd8c3113e62eac6a1931f0a4e30745e9866908e65c7231cd11f202204dc31c8d4517f10e7617a839d0fef2c645978b2d15fe488c422870b269e2c2a1cec5d11a0a0bd46978ce10fee2fec5d58d43263e443c2938c1d267220cc8d08bd3073a2dd4201970d23b229a494696bd0f21350e889829325791fde88f9011026e18e61b2910710fa067c0d088b91ef23a8c0658f670bde492c3fb88450c725e3a670d11f17f230c41b29107033e06647bc8ce10932100c8c4911323b24a32670cbf916e62f4424c9113263e443c2938ce09a0b0bd46828d429a8f19aca6c4d059a0a0bd46a38d4b2531353611b97a091cb35242e388e50bde13bc5a24d4b86ca13b44e79161171217bc4724ba38bde2e8a6a4c4ef1379351e5fc8c311a8b2ea44f88365129a21148bd92d1159d341617a8d051a872cb46a0c4ed1615341694c8d4105ea1cbcb8684ed22c234126a0c2f517f230c45d48365129a21148bd8d4102ce403c803819f1ea21264805931f201212145e84d41a6ce2b3a66dc33519b50bd617a92889a7b0cd419984629a4b5ac418449ff85420902232d11f202213ec88c42f58ea20bd2231c46508c601f217acd2305ea1bec69386130c3e27fc69e84030f5e349269ecad71a4e2594acf862b2baa1a9469e8d379f2605b46f9496580f225924ffcd270c56066426a8d3713fe403c7f783791ff61abc352865f05e23b9c243963c9a7f06ec5584d3d89ee5ab2693cd2709ee13e488b42f585ea1d460ae875085eb174417a911f202234bc27d9119224618ac30990b706fe0df487291070d4a06643ab84d30f8d34eea3f8571237934ce27d8e46846308c401442f585ea5c34692d2991a660ddc4ffcd231a6e401a17acd231a4a174469d8ad705ea1d5c2d884092b5206bc80784f5201a18ac42c89fe85eb184c30a82f49a77348c26b81992c2a4a642708d37200e0d941b58a189a6f13dc27c9105222e0df431590b49a6b44d427b902085eb0bd42d4860d2856136417d8a1485eb17443ab947f09a650d435086ad05ea197a699c36506d6139c5124ba7974e40fc27a90389a5f1bec8914d2b8386017a693d00f09ea4032692c6fb1a47448427b901499d333a45964d2181c65252681c6131a05347e2d185a90c65347653d92b1167d346e9a18b2a9a3328dc59c879315c9345e071841f2c4a031256ccad91eb126a64d48e809a2b2cbc3c98ad09a2750c43194d0f9e523f1c0b48e3899d333a46184d0d96ea027c4f94d0b98562ca40008aca96ff2dfc2278bb898ab342c62a827f0506369262acc551b51342e488816917032e0413f82831cd92e0673882811f4524464888f0105023972259c4b31702400a683c6132ca91ad65678c230d6a299a682c18b148d02ae0558d038c3e16ca5c0c4b31702429a67cc3f507e218c267bc14707da132267ac3f507e218d2674c001159d11062e7844099cb133c5704ce385ba2b2a164c37505a10b1e16382c900f91b662e284e3089e1b62122c2451fe133861ce8c1a94c348ec5304cdfa5a22b4266ec41f0c65147eb6f8af286c70d8c28f4441888218ca66dc33300f93366336937699af13b49f493391069316e671817318b52a5618c8a9480db32f41b2806c99a705741ae475b880a03122f0c5e10eb532f66698cbd08a62d2a14dc28f053616ca669c45719793346977827f05063a32667d18b03c50ef61e883bc99973cac71d81691f9127be7e18e3502d23c9208fc11f13dd327e64f8f0c999305947d74cc79c4a05947da49ef93de42aa461c8c302c63d2c7da8e7517623e9a662c6e109e522b60b488ac901f203c003873a8a9f153c2fd4881a6c62202034c5cd00d110362dd840c9987049ca3842cb8b4e0b2a48ec12f12392106287884099831954028441d89d6107265fc02f2ef9072610181c8997b2eac2288b7499774154100906298e7059c0b28c72967b573459e4347868e0dda65ccc57115a059463e4cb781da11b2656c34506ed19ce20d86731e8932460cc81918322324486340c38a86030a445c1af1115324e6d181751cad09166fa82451fb132367fc8e85019a326262ac2811c152ffe1428e0897fb50946134b3d992646fa574cd930f5d2a0689b90fd06f2436a34ec69d06db2a0459e836d15d12a0634e8a7890232a044084a0986d62822468c269238601cc0ed4483a432486c241448191a21202593c59f0b4a0a8a468ccad11a12b5e56b8ee718aa)) (q (ReplayFast.packedGroup 6 0x17fc21a866f12a213c48c391fd0bb2157493a91891b5a10dc59e86b70d460dd45ca931f23f2153a21ac5ff05ae100c64781092352163447f86fd174a136c26596b905c6383c446843517ea2f3456a8c28886b0b8c16c8c6b2db6170c35890bb086a32e22ffc2d70806323cb9591a90b1a23fc45b866f09e2461c8fe85d924ea46246a58437167a1adc40183ed172a2f74260871104d2050493c95bf03460d7c92788490fba17fc5948413882627b22ffd6db0bfe17e419189c713ba1f0c4f548b7a3521bf45d288b706ba40547e08c9502ca3c8c4698e30916f30f425088b6974b49d48c48cc10c0122de45b88450e1645ec42387cf09b6525c5fc8ba9165a1bcc1dc8c232ec22b3c971888c95b7007c8fd82a6916f35c445b86872ec22f045fc8b1923fe294a379cbf90de62f4245bcd7124ee1a1c5f942d7821246a42c688ff05ae38ccb5c80af05b222dc4a8c147022e4f1c1ab81010d464f5245bca03006a4a0cb8a837d06ea332a16bc8ff0b1a46a47198c8f2e56042416b88b7015e0b6456d895129ee0e7c0a381170982008c1fa92bf03b6379417c8c71032219ec348835f034235c40f88849108a21344db876322f61c3c45788b31546104a4a8d72b0572380445788b32e2e254256dc6bb1406200c93a86e125ed280e2ae86e108ed22de45b974e9187230c64c48b7827619bc47f84a10d761adc3518803116e2fd45e68ba50d0e488c42387cf24060edc1dc9325183d22dea19813b0bb6323c26686e108ee579445b829b140627a656d81631aed22de4f481a285af46a408482d7116e02bcb8a8a8b25be3fe2545c03510063354676816518c522de8d48e332e9e46a4719813b02120b5c64786bb100622dc5fa8b2914c61a1c6718d98916f0ddc47988af131622dc54586e124f138ce37e84f3189e180405481472d39312632b947897fb229c46248b98bc64ed2446ce3314c51b762dc86dc8b1b577c8d48bd50332054447f84cf02ba056c26b87810b1a065445c888d17f62f4c5978c3125325bfc8b48ad0917358546f48c48911b22345858b2d163228742768ad4911b22e41b28bf917522234533458dabbe46a42508c8f17fa2fec6158bd3165e11cc2c6839b091a50cc56887d106c2484a246cbd318624a642dc866b264612322c6ca310b1a32f455a4bfd991e577c8d48bfd1c6a352ca1991be9c6b50949098ab506ca22ba5fecc8f23522f54aef86fd17fa309c643858d2f0e0fb466d81909c67299c710ce2114a52236446894c9c4b0cec5064d6b9c6235ac8914e2194d228ecb3e94989b7f557446248d3828e1612462c8d3118a37d40b18dbe9c2b0a6c1bb4e0986ba0b940e9830c95ab1a1c56a4e0586ee0642446d17d11192ff62798bfc9c03327c7fc4dfb8d2207c2643cc87224537de20195a699af335c99c8bc89bdb4864a7086871575379688e86f11165378e71d90c701a634424ecc0cd13b102fe8fd80be9bc3168c2d4862c9bb305dc1858dcb8cae1b0261ecc2b17ea30a45d28bcd187a488a6e4c64f0caa1b02495c92b215937167db8f1702d2389a688d0c71f063ab487789d9212131f649c925c98f334446124c7593ea13621e0cbfb17562f4c6128c1d08e60f0221ac6530d2217ec21a8c75015d10d621a8b3c915b31e44568c7c9b8729ac6304dc198aa5a024fac5a30b5227d26dccb87095a2e6a6dad03f226a0dec87c4db1923a24847784daf83fa081c83a4ca399460324742472b811e0e6c3954dad8ef613625f5cbeb095a5e8a6d2c37921c12faebb68bea8c6f18dc5c64d7b9af636926d5c07900e211b26d3cb1309522c226d2cb4d095a2d926d1c2fb04e123264648f9c9b2f380c27d8e489b2b08644474ca18c9a194c362492b9942416c4958e269b2706ec9644d8f8b4616a43184d8d847631126c5d31f072a569a6c3c0d3019a36a26c1c12d02663b126c0c3d307c244a26bfd551214a406c1bf90c28d671acc354865e9afb27e4a3f4ab78b4a16ac318406b805a2adc0354d7b8952128c5ab4c09a00e30247fd4d79899a02442d94ac1958238426bbd6c71f5135d631586fc9ae7188c2334677862e19da6b8d72b0dd522ce4de88b313d935ae0b990149ad31a045fd4287850e2dd2397c72f16e613ac5e84d6789163ce21acc0ef06b135760968d5c9ac3016423fc0e908fe567a6aec1391e9d349e6938ff51cfe40047ab89d91fcd356e09a81291ee128e66ad8eb886b30d6451c847e9aaf253c6ab84f909ea39fc1408fe69ab73ad427d8e80956f37b455b8e009a971764a16494f929e4f9c6a58ff290d721ac50a4d5989ce13845274d57919e253c27b909505023aca6a7c4e709c22f9a6a5c4f51fe91ab635686a10cbd351607494249a871c3458d4be191961baa5bfccbd16fd1d465f0875109ea13dc80c4d339a6637fa1eac3d5228d34be7228dfd09f2392a498c931206e410427a903c928f15544a34d279a4e035c0658e949a4f3fd40668e7e8ee3544c3b88bee956f14cc6fc4a599586128c55b4a4d82563d5a522ca45095a128c52c4a45949a12a45224d2391961bba5d8d0d921f6426c75e8bb11f153416bab94f299c317dc3d74c53a37e10a400f938495a72e3c5698a4e83a307441844be18ea244b427c901a95a72f1455b827b17c107ae0f582a48ea344cc89784fb2039123e2d282a485eb0bd4232c78124e9) (q (ReplayFast.packedGroup 6 0x3074284854e831716341af818b16522c6459685e30d0e485c422870b0ba9062e2c6833f1852062c611835f17f21a1c90c884d0e1e21148bd88490ec62a8c35a418b867e062c674841a867f30f42c6835f0bc616e420793270cc6106c0c5835f0b7237b4422917b0bc6103c993863f067e1c2ca4b81670cd61dfc2cd8bcb17822e242cc81c48b1b1b342c68d1508351b362c6841b1a16163420d8ce90bc6163420d85b90f4d16362c68bfb165e30ac366856b984a2b4416e856a8d9b16345978c3117f603d42ff8c1d0a122b4416e868f0a9f153c5e9458d8b1a2ca458c8b0f108a1c2c59685d59a82525a2c6cc3d0b1a22dc2f186eb108a45ec2ea8bf918462b3cb0586b593e22ea43e185530aaa5dba2eac8b70bc61bac422870b0b724d3ca6c949709de128426d86b50baa2abc5e58b89178220941b783b90dfa44aa35acb5d16da2d1454987c306de154c4a588e48b1b03d40c58b2916322cb458788450e1617fc5928d412671062e07a818b18522b2c99e86690bfe305a0c5c40f0d9a03d42f186eb108a17fc0c58bf9159e306c16e850917a211cc9ce418b881e178c37588450e16525c0c584ef0b1917fe0bb86910ade1bf435f458d908a1c2c36a8ac716d65c5cbb08834831716e40c58e208ad730c45e99299241a20e436e454f8d9619ac2399371269d1456b8b89ce898b2aecb8b89dc894319ac3348bc889231a4433894b0884702bc8df847f28de108c2e7808d086d1236408902e88c317d434944358cfa35a220cc2392e790f062fb955c8693107c68140f581ea0b5217ec7911c4903d62c688ff01ea056421a91a902120bf44f98349032a30ac16c82bb24f2051c2628585100601443538cb8869310d420c8349086a03d417e83c0883303d417e89f3235210d459783c10b9a1bd411386cf09e22eac5ba949507f62b442e494df25a23094b508784878327cc08491a918560b6415d8c2b235213c46478d0d015e32f470b42fd81ea46a421a866f0b1a23fc25085db0a9e5ae417e819514ca5e142ae8c2b0d6e09a4131921124f20ad4534815913ea219c1e042fd886a153c07a858d11fe2cbc4698c2b09b619bc0ac8bfb099a132c2788bab191e32f45ba83fb13be16ec04d84190f6246843db82fd0772309434888670cbe29a416d8362886b03d45fd895b0b1a23fc2508c31235204245e992990cd611cc21a846113e64eec41c87a30922043c2ae8ad7015e0d742ff87c1059e29a4158927888c32f4c6189299091a2b4421cc36122d110d65e98c310cd64a6436584cb175610e496689f308c210d2246d6b9165d118633592cd13e64ce4b008c1c887311cc0ac883910661f3c0bb8ad10d1e480c1db83b9184a1a44994865f183a0b6c284871a886b30ac5e98473253230c4b5c8b2f091a0e6c239866b0d961b7441c9355183a2b4428483718d1e0b7495b42d7a06a3f2c0b28e4681eb0b5c1b880f506931bd4a6e40f586e20b5c2c688ff0e0e46a408486f3069215741cf8147098a130408b843901ea1cbc63d82cf05f233d4b39880315160dfc67e43498b1a0b5c1b887070de604248d48bd511fe56fc05791bf266a173c3e08021003e023421a840f03da2b5cb83927509b236b41a48b3d06be067c90b82cf109a1c3c2308bfd061a37242ba81da88c30e0420585fd0d2a1aec35b8d071a06260c098950f127e2f7428a846117621ad42768959139e49a4523446187be15ac3de84608de704248d48bd511fe128426d84f3099a132c2e787c12e0e2b545d28c1f29860b3c38888b70d4e18d48348427278a149c3794c1f8d461c425d2c10923520e7c262843a95ab2f5427987c12e0e136c8d484a1086246fc29380212bce103c1498ad50de70d7c379921695ab4cd49e248e985c60c32388cae10b851c1eb5c837185ae163447f8bd523521c1c33786f5032a17348fe84cd09965254a6f826b15aa02bc1b885f70c5a15d4a5a87cd0732051c57088e90d610dc637a810923520b3c1b88cf50982051c3884ad585ae1c1c469c6f52e9d1c461bb88c48e0f04248d48bd505ae163447f870724ea1c44469835d15ae051c2628cc10f9a378426c48d391fe163416b91a90e0e1c4493a8bd5174a157456b89f52e4a2b52388d2750d76200c2ae8ad713ea5c946554707821246a45ea82d70b1a23fc26684f30e0e1c441ae88d317fb173c35e8cdb1a7a55c431646f3908e21143e7870b19ae2fe45d48c2307721bca388c70709e6132c8d48bd505ae163447f8ba50e2210c45fe471195c25c343884bfd8b9e10b405194df04d610043d68ad517b2329c35e825f0c692e96a7b8147022e1f3400e94f92a812b56655826319ea336a4a8c5f7058a58fa482cf23192a4052383c4f3099a04248d482d70b1a23fc35d870706ba234e469839f086211da469c5cf0a4e223c0a384c50b0a10ea45bc6870d0a2fca383c2d709e646a42c688ff2c021c1ca8883ed2a1e5c34260802102825502383c4f30b9e133408491a90e0e10ec26286132b962b848e6970d046a5502383c6a309e6173c08491a917aa028c38394f7028e014426085a719f20b14aa0470781461aec2658707120a10045ec87ad19551c1e05187072e1a5502446c5f727a11c461bb8bfc8bff46a4b5c86fd0c02234c627454f8276200cba74435821246a41cf84c5086d0b5e8d48bd50b1a23fc64782d70806) (ReplayFast.packedGroup 6 0x1bd47158a6908360ac470896830c4e38bc34b95631c390b860a9800f050e073c9d68f44850f054c007824d186227cc5ba85c50d960a1c5d583fb05c6383c53482252d8a17cc3af8763100220ec31d424dad72003a0e7c153001e30ac0e796b913e6343415d82e306ae383c61a82d11c21091e59a88132441073e6158b7518620a1c5d596b913e648843d9883b292d054e0e78177001e054c0eec3572995054e007815d2cea0b8c7078153081e5c1c37588450e16091c0ee8a67269e291a123c9f1269e273a0eec829104e2f440ee824707024abc61141cf82a6003c20782e302ba383cb3a81cf06ae079cb91824710921d8c1c141cfae46212442287630e1609340e787ff105213bc517424d93e226f46a493aa839f2dccb628a6683171f5c11c97a082a7003c0a9818b17ea1a1c1ab966511721bac424876306ae5994531817702ba532cb3a8b6f2d8a27b20c5c00f02a60d5cb3282e302ee0574a659675069e30d41689715081e0d7c90c884d0e1e3ea4b148e1082ab102420381550051054e0a98bf517f22f0433584ed03165cc20a9c687001e5ae40a980f5001e5ae434382e31c1e1bf4b8a81cf13e22f4453385bd048e0dac41b86f90905073e2f185b91a8e291c41489ce831720cc8b592431575054e61489ed05c6383c4148a62801f03d40c5800f165e2c64585824702a606542788b2f1616091c33786f505322c042f481e70b9a2bccba789b5150a53f404f81cf143a17dc2c9824d0aa615d459291b10fd645ac28a424d8bee235431691710d8e0bdc66d805f07d60f9428f8aff077238f20e7d6c5182249320a9c00f165e062c5858247165219bc58c84730d0e03d40a989b5057616f454294fd2486157c2418847064e154c3e786c50d222c0457f869b07720c6424f4153801e2cbc0c58b0b048e2c64a19835b09e22bcc0a9855116022bfc4578b7a82a72ca45978a85248621243ee94fd15e616ec5858a1d06ee0ad4b3590ad0aa650e44a583b50a3e43fa007c18b01ea054c5fd8f4517a619bc239800f032a1bd4278829916ea3094285974f13e62b4411391ad25a219b43c28c1d0ec60c82007c15317f62f4c239818b01ea30ac00785d909e2100cafb89f3044e0aec2de8ad106c214bc9688e87039e070c3c287830ec61e8c125809b02e605bc6a5843f089a0e6c30484930aa619b49088c1c839f202c40a917b0ec21c3c551400f98562dd42dd800f13e6343411382bb04961d7c8d08cde801f2f4c5ba84eb185611cc7a2835b15a21a3c0e7822f0aa215cc5d58bf7183a31e41fd866d001d073e568836105ba1b3c534837706c60ad43f78d530f0600ac19392b7184a19b42488c1c82a7062c17e85cd039e13c420181950836091c21a89151782243c489916106ca50cc4e78b89044e17bc911941d2502506c422875f07fe0ff48bd8341067a05440a982e119c21c0c52387490562209cb8781cd0491073e17e818b06262f045ae82470dea234c4ee81cf044e172455d960b0f0a1d8c20e824d1a562fc2189c67305fa03d40c5833f0626173433786f5053253f42fb8413082e5c5c2f48ba2882f2a4c5648aa107f61ed2209c9bd13d6271c3e1922f16f50c86695917686270c4c1238a47139e0e0c2f896ea8627229c343866f0dea0a642c88313109221148bd97070642104c5179409132d104e11492e31526156c4d34383948e2d3cb6289ce867f0bf40c580f5070619cc162813b2c2a17dc2e6866f0dea0a64a7c833f1a3d0e0e453974f0dea091c8b08a47169e08a4a568b8886275c8453042fd83160bf41898bf50bc60e0cafb84c487072f041238bf506ca2d742dd840d13ba08bc5c9845106b615442b98bf3128e2fc2189c67305fa062c18995f7082e11cc20994fd080613c42ec86870bc648644248847108a21343b187f90f9e45ec3878aa310de269c3c4833b0b3605443d789c70bf227ac1dc8a050b32127c18c8382882f2f345579743139d0c4e0c583130a9e0d942398687082e104eb958412882f178c90c8849108a21343b1917b0e1e2a8c4d389bd05ba49f427586490b3619b441a88b3082d0c4e34382fd0d9e062c117972b29fa50cc1ad857309b6485c42488470aa20c4c5e68acb175e305c23982dd19b10c4e3fc87b30d0e0c4c23984970ad611445bd85c1182915ae45e883116d91546a19869110ce154426887c6892f2a845d082dd0cda1922189cb4f1712125c34885f90b760c4a24bcb4f17122f2c2288b7a85fb22e417e8a5304521e2455d42fd8316125c34388b9114e13c490b884d0e1e21148bd943305f9125e45388b90316125c5238a63145e283420682dd0f12265c8ba82230cda0d6c2b98a5e8a9f2f345a7840d139d125e34388a71172485c42488450fba45ec9718acb15260ad424b8aa08a2b2cbc43f8a8485fb0ddcb8a82d105fa495c86244a186b64bd219fc5790d3d0c8651d92e31541062e3fb818b06422fe46188bd1048e2b3c1b782dd22ea19b460d960113e25c5c2f78ba886430c845fd8ad10b0e2f4a190c18b01ea103c339832129fa0cfc33584a1155e2f2cb0085e90a290c863398177081e0e042b8869103ba1b14a7e832706422abc33584ed110a16249c4433fa67a2b242f492ed2e062b1cb0089a686430b7419088a2831703d40c58bfb067e2cbc2b58c2a867f30c45978d1515a2106c16e868f0bfe)))) (q (q (ReplayFast.packedGroup 6 0x3e0a46ed31111b927ae0d78c0893d3133c64349dd8926139450449c78c2a2dda4dfcc9d08ed26f68108f2b02c63f224dad34713fe340a3eaca3727621f5243bc6491f9e21dc81d4959885a541a4a3cfc51c6e05a4793493d991636f40b68ed29253173ca1648118dee309a246c48d10223bb40ba8df892431bdc480491dadda37da489c3df07ba24f2487c7851ab6293480048e598aa2912324c6491bce05cc7cc464982ce05b46fe427f84fe192246ed1eb1dee3a147ad9319101e40c246bcab906ce294246ac31d2101234e1168c3f06f2332a461c795249522f6663900491730f040d183770bee53e468997372c7d08ce119933490733f04791816b22450f06af283c11a25066ea33819a84db20e41368f750632420a45bcca31c051fee6cb816511910e9683283a5040a44e23a7c12b0e9d071e0e390d28f4f24e43fd458b8f4e162a459c4fb22f23f42451cf0d1ff205c486d48a182d639aa449cf7f1d5243ac84689d921850e9689c9065074a449a3f4ccd1218e41d41428e988e8f3a6c83e8e2321da0204ae443a38e820e8a0e3d0cd1d32432c0e38fae8e83169496d44419b52382c6ea89d91c3d0c863a387e9107e1d048b585030642320c68843a38c6a174422083a304e921de0b28e4a90df3f440b28e4c90cf24fc0988cb111860ae241bc0e7106d20e61368317062a3d7a237c46f2ab920de02796709063150cb0f482982e605c46d048279c2605cc7f84519985e146441a4815a62e5a8c0fa405b81d2016a400c8011f65204e309847e901b3d646eb81651e910dfe1bf90ac8fbf4e448eb83768df3229c3ef850284ff09fc37c4703a1be1c0c856432186424ef434e47e1a10642b41408e9e8fbf1f7c3f0869d22d6198c1904783923a1e0a3f0c7e10fbe1c2c8b586d706434a9c1908d1d247e28923d1c7a325c1202e12d826f0b6518ee716863b1f7920067a48e731f5a27647d247fb845e1e4413a47f7a18a3aac8768f8113b2423a3f7cf8d02d63b823f5d21306f2267a3ebc8af06ca1a6a3e0cc7b15ba34da3ded01d02ca38e23dbcfcf1a5e059481d47b59f2a05ac77447b189f63cdc0b18fce8e9f0c5c3a747af9d023fa47ac900313b23fda071c0e323911e0e4908db1025a3b023bfc7830efe45341ed913a8f4f1e9c6e381651db11e9e0b781631bcd1e8e3d18db702ca3b3a3d1c16f02c6376a1ebc3dd07ae40923c1c3dd0f051e469c991f905411e1609b8d5c8e37403c38d8fba8ef30f743bc42df9a32114c16f8b068e0f1c1cba58b1108a62bea3adc75b08751e0e1eb83df22811dfe1ec83e122791de61ec910c8ec7401c7db81631e2d1d867dd8e2b02d23c723afca2920191d268818da500190dce88188a106e51a7e8708f7721661a7c750471b82ca38aa388ce291f7205948064707946e114c58247039d3e3dd44ec90828df30a0c74446f39f723c6c0b48e288dbb38a47dc81650b910a2e1b2828a8d9b08448fd46cb93d2302235ac2a101ca57f499a8ada8d3f2764842458d8b1a35da001ce791ea23f840018fee8d372dfc5fb468b8836069c52344339a1e59741bc84328c9353c4747463f8d2e015a027c0e7009e51ba31dc1691e3d1826197814323ea18ca2f9c5f31f81181e88590e706f242ea2ffcff11cf63f8c8ea95268be7322479145e7952e113c55345d589323d522e4d0350dc240322e2c96528e517062fb94c88b774d3c419916b23422eca2ccc5cf080624a467041a98a22144c93a81a90f75164e2738ba68b23139c2728a988b1b0594560458980c21de22c3d68323e911ae58d846b103d15de16a82f48ad7224c911409f9af6027c4eb455f90ee51ca2adc0ed288d153e1b48a828a5f0d946d3445d8d16117228fc18313ed145628a82b927962dc228ac1832c82326a285c50b1686115c5cc450b88a64f0a277d1571e72393426781691fa113b66fe81751de113ae22988dc80d31bd42fa806889d33cdc81d816f1c9513162518636893f1a24541449780022bc2249c4e109ca2d6a241c8d7157d11462e587fa875719c42bb83aa877f37446fe83bf1b65110e15684b3082e0dfc1bc8f9502da37d2202d31f086e10141ca8075237d10d621a844302e6059c6ee44439f5a059470c44359f1e3fdc0b68dee882f59cc20b817302ce377a20bc4171f21107620e8f13200605bc711441daeea05c40b98dba882f05b46f84413830e26fa124c68b0d1e2b7a112c5c705620894124440f830640840b981711c763cac053840d85f206421ffc36b24d10ff62fc82a687f70da453f43f9881a27121c1d4b30c0e026c1fc93968683405471881651f8107ae11b81ea867f4ad495c431382ee0c4a19ece3b226e05d47954321a5523472189ccdb0d850bf609f947885170dac14542e18cfa1a1c58f428786d20a1a16fcbbd09d22e42000cb6500022a42144c3650fba1db411482b50bce5d542218288850f17bc442424d83b22ed2125c8450e1652620e7c2d12181054e406966a80b3177402c843a81eb195c361400f801e073ca518153001e03d412682e3186227cc2e3815d1c1e3d145e98a6905624fa4112883b0ec61db43ee824b2702026c0e1828715a20b7c2f98baa85bf0d9c926916705be3092143c9f314d20ac46188c2b0dfa0b4485886f1045a154c17c86c6839f054c00780f5039e0a1c17089f31a1a53741ab8c352cca) (q (ReplayFast.packedGroup 6 0x64c00792130f06038455a82a909ea18e427d8ad906d20dac7798dff01e6333c08e42a99a5e13a40b984ec81c30b5404e81190dc21b7c0c987830332484c41481770dfe18ac312860b133e264414182090fd6107417b82c9130214a41548549091a50f407087270e760df40f183be8593184c8e842a98b624f8c9f795aa848b3f6414f824500622a3208cc6fb013b029408c95bf033a0684206800f05aa24042a5832105f20c044eb8785117a06bc7ce8e031eb63f74016809d00820c5c07b82030cee015c39d84b524c504ae1ae8c6105c6590c61b41198256067c08c840d014a003c16a94f70c0224044de84db09760ae4459903f035a0d5c31c836505c2369c9d48580835b0d741719643148a0dac31c412b855210340d1951b05aa06b400782a9081a068c052817706ba0d141ba851505f20e8c25d84cb28de23042e1812b0d2617d42a282c90ff50e8e007839d080603a423f83a30c4616142fa8077024a07cc3fd451585aa180426d84bb28de0ae42ef84cb1166170c81f867b0c72275c25f8bea835b103448082d505f222f409583210602003c0d681a306be029431c89d7035e30b47ce8f5b1d0a0ab41c388c30f1a23ac7b342a9814a0aa440c800f081a029416a8321013e12da154c00f081a029448080ad18de02bcacf8021127e01d4154851511660f0c46e47fb835e3232383c73b00dd041e083944b28c1152e7e4902102ca38ea256c4ad0c011036052854b285201c43e88cd3099e4aac2064637a26213ec89a440d86ae05dc37185cd08ce103230ed7870321152e267854a8b035d2c58f454b8a96029461397870fa24f8c0c8454b814a300cb7784d50da6309a262c6110c3912b640c8c4e88c331a418b88d48887173c66e85b2887b172c8f0441f82ee3122207cd79034506b60d688b686db082c0fe820320910cf6acb83c907d22ada190c86f207d0b7e0bb802701710a7e41390c4853b16c419e84d884d7059470641358a962eb4120412b826a04aa052c35b0df60292132c4c51b7105ee0bb947c8263110c21a40a584ca098c04d835506b6029426d8131034a50fc072964f01fe06240c6818f0366151c0a18e0900aa2424150826b136e320c68888a705160db419093d7095a05e40bd83dd197d09ae216896482630294132825b04de0d5414e813105e6132c0bb84cd0b66197c14f8c7f04d6557214fc4cd053e16ca098c29d014a099412d826f06aa05dc26584cd0b66003c09882ed0cbe0a7c4de84612ade0ae43eb843105aa22cc81f97810faa114c31b429f86ee09ae2fc86928263029414e826504b609bc13183550322003c26685b3033e06841bb8131117217e414f956f136e3234433826b11650a7626780a586b609941aa80a501ca593c0d98143195619744fa8304814b0d54132826304de096c052829d001e05dc16f839d074653dc45c43a39b56119c8c4833d8caa576216fccc1055231d214ec0a505f209941318c90814b0b7c300826504b609bc0bb84d523a2003c14e80a505ca588432f85450d250296052815709aa0cf416a839c867b0224214945b2392019c41642df84ca098c300825b033209bc26a91d10bea0b7c176819085bf05dcbad429da84a3514154839c852f133c480426586aa0e8c16f833d04ca060c8fa81430e0d099619e82df04a6099412e83a306aa103c17c82f3087a0a5c26685b3001e0b54a7b8e15034636d414e87d50c721fecb098a44852f03bc233841f0b6650ec2368dab05220a6c6c6829700ce068c0e0882b01f600a221ec4cf0679103e19e83a3099e28a219ec2df04ba0e8c1ad8355067a060ca2091f5192e063c0a18e09061a19741738a2e867b0b7c129826507460d5462791d10b520cf44e8840d881a06640ad87d7081e44da19ec0ef0b0235ca16fc3a306b60d5421e833d102203fc0c4818d031e248417c8301065e003c27985dd04ea51ac11794cf1bc626dc14582de94c71f5c87a837921a529866f187d7136d248619e83550e0f063c665945109b651240078cb709de2dc431c83650e0d20461ad83a3087a0cf41aa892105f20c0427985dd04ea08bc702433d86aa0d6c627833d0602263c3ec433d989e063c0c6945114c60cf49c985a9196e2dc44e887d6887b133c0c183a306b6204417c8c90881b454c81c81731c910e8e1ad83a306aa0b14206843d14c20bcc0bb84cb099a197c2308b7694c3240464b818f187e332c145869d0ac21be61968a12887b313c8fa818f0286298a206c4cf030605441d18253058a17441ad8355184e0be40cc91d10b52185c21e800f184e0e74bb48cf7082a32942738af7170a465451943a386b60d542068a61031a063c91a8a651996298c26d84f30df20e8c2fa963e8df306941ad8355089a1be2532c5d106024b3c3044a638ace0cf445384e709c24aec58a4a61881a17441aa8901060209d41178741046a46cc529c37718fd10362678183033210346134a4da4ea291e047839b2c82596c60749099b5e242251dc1af0f5d28be0aa84d8941b283418b83151ba63d0c0b28f4c941b283418c8e0b1fc605947d14a298dfe2402095c12b02723d5a506cf531baa05947a34a098a1a143c2be86ff1b3e222c6804a05883218842d949ff8df635aa36dd5150db527ce07691c8935338dc0b9901a905326a44148c92919323247e849f18df624124f6d0911902) (ReplayFast.packedGroup 6 0xb9c15b82fb1b464f8c9f78a77115226d4bc685f72a810ade339801113d50ace122801106821bec3e084f109b611dc15995ad022e1c6c3398d7b04ca259422786dc8567004412287c102ee0d0437d84f108ee0b9c08a91f105660bec9f191f306ee29dc9f7821f0bee06841528469156d0ace00882450f820b5438d83410df613c41598673013e2b046f942b3802209143e083410df6173426689f90fbd0916267824485571c0c136827f0516284a122c01102ee49944ff40e18a6624da046cbed1c4d00460088189002209140a19585011a00440c7824505f2050c070808f073616b42d7865b0b42060c2c4945101fe0cbc8fa8353031a1f6c21d8dc324ea1b8453042a99b36501441a4245811a1434008865b0a260aa4b2782448553194c32c865b02ee060c0fc40e18022023407080e52b16593c32d850d0a260916186826901fe076a070c08d0022060c2d385a101c2091415486e10c110aa604685af0b4200440c18245028647d40c78dc2848b194c32c865b02ee07e62c4818d0eed0386046867f0023023450480e1011a196c00892d929ee08549f5830c835b53dc36d40e1811a0384504417b835e003a0b7c7011a02222c930415580ce01942c14133811e0e6c2d685a1087613ca070c08d011e0e6c2d685a10022038417c81330df618ac370843718de1b6a099cd01195e058c0b78ce72f0e31da070c08d00224b64047839b0b4e16b42d7865b0b420c3453680e10df618ac313813b0dc210dc637811902620c940cc82ab2d0650a2098cc7318b504662d085ad011e0e6c21b850d19de32cc69c8481152a33aa070c08d0022169c2d080e10c5a5b2407cd521001d0386046801114da4b64194808f073614346668d011aa234b46cd81af06322b1a008c08d2d6a1bec09d86e100220be452686da80230234b5a86fb06ae05642d385af00225e3453a80a505460462052c5a70b5e068407c4011811a5ad437d86e106ae04ec0ac85a70b5e0044052800f01c20a8c1458cf31ade13dc6b640e18a1e144c0d481f480230234b5a86fb02760d5c2d385af0cb6143c28981a103320ddc152801103e20c3403980770b0a0382052c5a70b5e0294153811985164792052c08f073616b42d095bf087e3482049c5f72601023604994510b1203fc08c81432b7a0cbc179935d014a0234af5800f2892063c37f93d702620d5cb778a63013e38ea098c093031e03fc05295eb26ba51240c1818927ae003c0c6835d18c2590c0de81ad1bc5046604980ff26ba029404695eb001e51240c7818d031251440c186ff27ae046407286b5266a02546308cb7136e0d5c64186390516344208cc093031e03fc05295eb0dfe060c099409d9a1e27bc27a8946811b024c07f94510b12060c052817726ba023407591f5059e050c2fb8de92d6e0d742e6809d0dc218ac4948ce10b62102420396672b121eb42b6830c813b02940498183011a03ac07f82cf2d6e0d740bb85cd0dc6136c6f491f50286003ca2496ef0b8a2dc42778265089e35ea046c0a50126060c07f818d031e023419781312b5e1bec1ab809d0bee0a84980978d0a8205ea04ed4510b1203fc0a195bd065e4d740079449031e06340c4892902aa046414589dd0c72027208cc7f70232224a0aac1ed004651aa098c7411a3e3184420869302f5023604980ff26ba003ca24818f031a06240c180a502aa56bc37d83570dbe04c440993cb2bfa1ad40468095086e0e6c11b847103f2291431c89d705660ac41b584f5218107e6449869d051658f42b08a1309c21f12098c0ff26ba003ca24818f031a06242c48183086613849838131012a0a2c44988e52d010556049818f030602940aa80e527964cd4b778c6082ab024c0c1818f026703fc9ae88d2826317dc574409da26643541bc90f6812b4d4c5d681ec8127029409995bf012a027437d86ff0dc21b7c50182f905e60c0420b800f03420b5409886270c5618545dd836d126206840ce8a0d01260244a1682910382055407881f9101a18fc3db4133813a04cc1ab86fa8267029404e809501c20b54007835d0dbe1b840bb86ff1026341449f894f02660c0440c8813046e195423d84d32bb201e403884370172183459e413397ba09143d88a391f3640ec779808513ae00bc15882b7016a1c8c01f81332b69091627c84f52dea3e6211bd1890da503861ae86df0dc2280c18094f703461bfc1af82d5001e05dc07082ad0c5650b40fc82d505ae1edc31c84fb11860992070c0e1285a07e416b87b713ae13ec61740e18c26189429480e1123a37dc1c9918881c321b407081f98c9204662728d7a81c306bc28c4095832e0274052817702321b841ab86df0dfe17f426a82d501c20be4179830101fa53dca14865f00f2018c03881250332003c3e882450ea2352c0fc86270c2a5a0c294809523a209f411b83b52f1622ac416877f12de0f2429882a91262257451c896b0e2a1c243cd87230ad2078c3a386971c9507e60cc82c90bee4a3c150823703f218c2164c75113ba12ca122c0710fa2003c0cc812500f20b5437f85fd0c2618ac31282c9012a182c2d889652b56362c16f8927048209f425984e1048a35fc2978638848b0a7c65d89a909ee360412240e185aa046404e86e1014a03843e8800f27c60664b2d97870ea20d5c25982a989c258f2070c2d5013a046437088290332))) (q (ReplayFast.packedGroup 6 0x40e05b80f9192e046432d83092d3e04ec05b850d0a26196c08c80f9192e0c249ee813281f3002408c80b70cb61434289864d099e053c9ee810b061103be07783f10f5102de09880b7065e043a05bc103026202dc08c813b021e12ec97b82fb01f1043e08180b70232168432686e50b42169c31880090dfd02de09881030232168432686e5016e00240a2949c820704c4087832f0206055c00485a70b4218c438041038262043c19781570262043c00482d50b42169c31780090f9628dca9b82fb2c9e040a0abc10f0012055a087c0090df600242d385a1021e18bc0b741318232196c098830b28ae03940c181a882af514407f8582826304642678be282330024008410f8012143c28696b50af9042e10d93f6814b029404741038b5e168413a808f0736143415440f99a62023c2868c671a1222c46b240a5890a122c6544009814a23fc05280f9028e13fc00440f981f255ac0048be32cb602941f886530c9a2f541a694cd06521b04315945a81f3002407c86db0cb2040c09d965b046d040e052800907e203e41a6865b0db62f5424a8caa81f3339415b8009814a043c004800f01f2055c047839b0b5a168421d80a50d76043c081850f0a260c046628131035a0c940cc82cb03ea06bc08c40f9814a002435d810f0cb6143428995df01f216842d38103014a043c0ac86310012196408586fc82b3051c07382630b0900262878511014a5e4408781030ca6169c2d085130c9a18b436082fb097a003ca7b94fb23ba28d4004808f0066143c5d78ccd1b1236446808129071a11620abd5df029d043e0d3810f011e0e6c2678157181e3afa087c00f014a555c32d850d0a262f8c08786bb061a09a408481da821f2f8c081808f0736194c2d3850d0b42143c289864d0c5a1b0417b87ed29f62ccc51a8d5f1865042e09d86e1046d040e0528103028e0fd42604103814a1adc35e85a70cb614342d0850f10e20c3490285350c6502de32d850d0a26043a052c0a502060cbc052864d0ca602dc3618ca1011e0e6c08585ad0b4210ec08187d90cb61434289810f09e5042e0529587020502de0528103011e0e6c2d685af0cb6168417d945701be039407680eb26ca59bc13a8183031e0be41a982cb1a625c540ac8373051625f42238412814b040c329864d014a042c3618ca1016e03f432d850d0a260acc08b830900f22ac40f794cc816f042c65081030602193432986c3014a02dc07e85af0b42144c28884cf0566045c01480791d7607bc0ca827502c20d72085c1032cee029205bc2b30f15029605b80a50262193432986c3029e1b84650864d0ca61b0c279872b0aae042a052d275016e328432686530d86196c2868513014a043e09d86e1113103e618493dd25ed029605b8ca10c9a194c361810309b6026c08785a70b5e53dc0078a7502b21bf431380f905be029415140f98b5e196c287835306be348c4228743078902de081927501f202dc2d385af0cb6143c289815f02761b8437a95bf06a2056419994fb2ef60a943fa828b1aa9057e05b810305f616bc2d082f902be12ec6ba827282bf040c05b86b90b5e196c17c8351028a023c1cd85a70b42143c28894f705661bf41e582df0c620fdc16340b7820602dc07cc2f9029d02de93a81030ca6193435f814501f210b40749565016d040e08181830206057c0d4c6530cb2196c326818903f1057e081865b0a1a144cb278ca110e20c34147830a82070b84164815f04661b6c93a81030f0606c4081850f2b2e54f46a28197148e04ec1218009011e0f64019865902b21bf42fe862b0332003c25887810352012c14585ff09ee35ba170c2c904661b6c0af80e902150b260af82330db649d46a2865902b2066400784b103520a2c69a8d6e82bf08cc36d9275148e023c1cd80890b5a28c41648a732aca039c75f813b0b4e057ca3f86fc82bf039c09d865b0d7253340af8caa8593194c2d3864d0d7e54bc9e642338466339415bc71d027612ea119c4cf01f22f8c37084f317c62b8432d850d0a2608cc6508871061a0a3e13481da84672f8c047839b0b4e168428785110d720cd419986fd079618c41fb8be483631d3467d41a799ca1b6a0a7c14f19e104c60988c5d036233f209fc1a7027e0014008819329ee05dc56b828f0b3e185437289f0827f0014a7b8011000a064c0cf86cb027e107c49141a7800a00440c994f708ed0016002801102ee069c15b82e32cea51b41a885ab011608cc23f94f300e24f8c55b860506122ac4b6c86932bb10ade0d382c9000a0adc14785f705bd097e12f94c485bf5574a9f42c9856e001416f842d0b9e069c27882c885bf0adc0d380052bca13cc0d185cd099a0ddc2fb96152d850b2637d86330e8217dc1e0953e856f00440d38ad70aee0ace00d8063022d0a3e073804f15990916074842d1599069e267801102ee069ca1495df00c60bd20d3d2650df6321a002c1a70022091423b817705660b8cb3a835105aa0d3c147871b06be5a0caec867b001e18e44eb8a45000a1bba159c245034e0acc00883410c42185420787c0856700441a087c10c420ddc266829a834f0acc122801105c60b5438d8351047259d429f81a7148a0ac44eb41a78836069c4e782b10d150ace008824508ee0acc15b8117028a27ac33942b7856605dc122801106821bec3e084f1099a11dc011801b003a) (q (ReplayFast.packedGroup 6 0x19f45ae827704da0d5cb328a2d06d65c84426870f232e5ae44dd426d89b60b8c13642778d2a2d74444859305c62da4136c67d16ce198c9e78e0f145906c634a849683030604b3a4001952200040d889bb04da2d9cb0585c7189906c6344836f05ba578425288330362521c5b341b1a866136c5a6887d16ce09b40d889ba84db5c5cba185e916c601a45b041b190fa2d9c344836f05ba090c1ad81e716c6490c4248845109a1fc43fc917b0e1e4b8c0d78a2d070e0e14af0822f0aa20afc195857316c206c45af41d3835e0e1c3c7878d22f645ac500408f93165c54209844f13920ac451f408d801e0234006818f03064dd42af858901fe51440c4818d04ee023c0a495bd04e20bec136408f83a608bc047893907fa4ccc0f842778abe4dd464b91f502860c1cae3826d9b8a1f5c37941d384da0b94246409f854208d2046d3cb001a063c0c1855f28a206240468f751b8a440c0a18117004a0f0c082850b22021264882408d811a00340c7818326ea03fcaf593cb0abe1f5c379874928d50236006818f03064dd407f95eb2796157ca288189031a0524a2b80c72da6023411a87d704fa24e47dc8ea11c5242cc7bb86f3020a053cac0802d022e027c88b911b0e4e00941d78779041255da046c1771b8a0bec08b8025075a053c296892a801b02340c78183031a062413b800d0b824dd41668c9723ea050c18381d903a64f74177c2351b890b3607f85c10ba24dd4999935d04db07b415541d58b120232006c08d001a052413b96d4813f0bec08b80250a55003604693cb04ee063c006809f028647d437d8606813f09dc04681830df617ca006c08d059a09dc0c4818d0306063c00793cb001a387404f90e2801b03fc9e5826d036647d407681d52db2003444741d5a3ea05dc2e686e501fe4dd40ea860d26022204155400d822e00341bc8e27013e44120eac1b301da47d40bb85cd01fe5e342fb81d5111e1a4c11b41d582ee48440ea9233055509b60bb85cd0dca03fca2893cb26ea050c447830b1b8a1d8411a85f705de06fc980826d0c4e18ac62086f30d2e179a177c6570b9a57fc948932529da50841ca8840859b0234a248277811a06340c1818f28a203fc2c482cd0ba20bbc17f833519b656f407682771afa1ae43a042ff811a03fc177818f030606340c482cd0ba24ccc02a93750b820aaa177d4e3192e47d40a1830b2d62189c07a42cd81fe0b34a718c9723ea050c447830b0aea5ac2166d37503ce4f2c16682351c4e3edc0b684f3220d08d62b08234859b03fc2fb928f260215c42e28ab682434d4c42e408d811a0484057807100e601d4056808b003a007c01096412cc21314af2813f0786048c149888d05bd048609f81e709e6174404695e5027e048414885f7058a5d14a1a82ff1a7504860908ad7011a1314af28a52824304fcb0085d1011a1314af295650332064c6a294250b8201d4166933302420e0415587bb09aa135c1e482f507321aec177935e898b5ae461a408d827e079c279817b027e079c3e09011033202340ae800f09ca139c19f8af686c35ae414883768517139c3ff423585160d82118c2350461001e0678445000d12f63a082a4896b05dcb1144b1853618ca0fcc5d103f10d865098361144d125607a830a891b074c18444818ce215bc2eb932088ff53dc185447195de11965ab8793151d061e0c389430825066e0cd890488b32edc15a8a4082c305841ae42458caa0922004c0090489111e004861a88870024262405b8012016a21fc009088500160048004853b002414e441f8012107a1a4c009069110ce00489c688470024502413f801204fa027c009009d106e0048836881f002440542fd80120bf2206c00908450166004805887ef002435943d9801235e21e2c0091a990f0600497a086b300241ac43bf801234121dac0090d590e8e004847e872700246814389801235821b9c00929c90db600495ce869f002468b429b80120a6a055c00901550d360049670865300245bb432580125b0a190c00928f1095e00482568623002447b42ef80120bba181c00906210bfe004885885c3002440142cb80123302028c00900a10b260048acc856f002459842a980125c32151c00923990a460049614851f002417f42758012170a139c0092b99099e004829084a30024aeb42498012575211bc00928f908ce00486b084270024a1841f98012475a0f7c0090b6507ae004865e836348a42aa87e3100e0c0c28e41ad8b4a16ac316418587c206120d4d3bd27324eac5ab41a7ae424904508416f83f6080482341618ba208bc1628a6b0b2d057e2f785e9147905662f18645292d055e00482f10d6502fe057966100e602fa0aac8190681053e00486a905fd04ee10981be817f579405680af0542007c05f4133acea30d207ac65101e904c613396608243206c40a411986ce4932087c6870491042e2fc81ea820713c46a540e18c9e2e5205bc2511b2502960968120811f2c9c2ce4009811e19d405b80090022358a047c0b70012023c1cd850d0a1e144c0818065009601340aa80a519fa30ec67f894912be52440ed813b09ce25ca052c1030566040c0318067016e002426480e1014a06c427b8914820702dc23240e180120554026804b009202dc2878d9d1a5236141c480e081f32d449768b52816f040c05b80f9192e046432d832f0615) (ReplayFast.packedGroup 6 0x8140f48907126e247c478931b12bd08164858941125a23ec98d896c83d349dc3d5884b123623bc4818d431265079626d8d5683a3246c4a58864839b56e44048322817b17dc05e41cb82ba5c9a0e3c5e52ec906d6168964b0061054e31081ee82170aec08541378f0e2a22098d66d26a904be0118642825349f4198411f82ee1eb40f5411d803e1eb466d81d0821706bc74340fb835e139c923949681c71a3415a88730262482c2c78152818713749a240bd8ba22544a7c8291058a494c16183f3103902ee2f185bd0576089cadc885110120e0a058c6372041021e168803080bb484c26788c480a70f1c018404387ba5192019c53b28a500c6021803300623a640cb8cb0808700cc7fc80311d320684863837b017a42aa018c0311f5e00cc7fc84cf023d00c6021803104fa021c02e8f6b01ee05dc02980bd2176414c855801104061a5402b831920ea07b40f980230d2256b4361405d833e00cc0438151016231fa018c151006632c40198ff90c7a1c9c39c80bb1ed603dc094805d019600fc05e90ab21760c0482988ed00621c5c1e6800f002211240bb80331ff2435cad990cd09f6434ca7a9596817b0be485d40bb833e021c019819101f6563a02ed07500ba021c85d82f921560c64a7b8f6a810f05440198cb080bb41d40198ff90c7a1c9c3ac80bb20a6014e0a880331ff2317c18090ba806706247b58183031a063c7d78e99218e03dc0199075050a0c7402987270e721d6433b95670176038c855405383123dac0c681831f5e063c863805d006641d402990d702963a6414282a1010a010cac081e3017a031c6418e1b0a46434c86683f108da131c1dc89250702226a029c31d1d320a140968499023a433439e873b0eba1ca4ac08053190607a486985312b2d00ce02e81891ed6060c7d780f7031a3a6402080870066009c0da810b0372414c1e58031219a126486b80c3020900ce019812f020a435a097c05d03123dac24c90cd0086003c253818f031a021c49c827d1d32060c7d7804103e201548fd960f07fa18bc86e823b13e657f48698e1b190600b40f18727291655dc0b490ab040a038e1d68f0c8067021c13e805d03123dac0c18faf031a3a640c7804100860f3407190d7093243341f283e907c6434c86e90cb190600ccac08727291655dc85582050d9a414c4b382a681c7063402181831f5e3a641f883ed07ce434c86590cd071a586c1de4087808607b40c1818f05d2021a061c08507e20fb486990cb09720e343924087831e08d4863405d83063ebc0c68e99010a06247b580f7031e431c02e90d700de1cec394808721a6320c25c95c92b02433483a827d0186060c7d781891ed603dc02e90d700de1cec394818d1d32021c8698c83031e431c04295c920ea560413e90dd277e4d4c82940878306021a02ec1891ed6060c0c790c7031a3a64021814b025e017407680e280bb052c021805d2352148a02ec18d21a6320c0c48f6b03063a6486681c700ba0f44407839f1e1904be1f883ed07ce071a071c96100fa41d41508285072d021ea28832f04590206043842101c60a448d94043808603fc7fc404380864b7c08f807b12b2434c00784fb0212435a021c04303063fe2021c199034a010c193819080bb063447a404380ee01cc03d90ab0e0a085c10f907520a643740db80ff1ff2017404081e521a604dc86680430816047c21890cb18da0e341d087a10f321d743d294692b8609f4aae88f48087434c10f8081042e414c039807b00ee1c1483a81f700e650947d7812f01b200c402187090e4612e41ca4137a15603fc7fc81e521a6036410f805d0102085c829803100e601ec03b870520ea010c0fb812f0e261d2c09b95f121ba414c86581cb048602ba09bd0ab01fe3fe410b821f00ba047c86e813708621f2209bd0ab043e0174040821720a600c4039807b00ee1c1483a804301fe3fe40f290d301b207dc09787130e960732097c129026e04bc7b590d72bc63c320f2d0ab043e0174040821700e601ec03b870503ee0fbc8658c6d2a0e516c4ac840b085e17f41dd882521ba43344aa838d0aca1d541d04081a1ba0f7c1ed90d307de432a02ed0ab01fe3fe470d805d0332332202ec0ff1ff2386c10b9053006201cc03d80770e0a41d40db821f03ee431c02e8e99010206747b5408183ee01cc03d80770e0a087c10b905320ea06dc01880ff1ff2386c863805d1d32034486e81290102435c9df873b023a065c7d740818252386c068821f21ba01cc03d80770e0a41d410b81f7193e414c0188043073e432c1ed87130e96072c17c86f080bb034483a804321ba020414295c90e4e1d64a3d81e5063a14c44aa8f6b00ba435c09b974c845b3ebc786816b045a256486d43ad85f6414a1cad5e51d31047e0d288a321b6059c7d790bb05f2066408f432b81e650bc3cf42ff96ca2d5c166c4e106ca224213bcab10619097e073825e841f46f40dc91fb2d65047607b831d023904c62f681e10a6d04861078120809f106c027813084db0d5cb3241b190a20aecb14934a80032da40d889bb00025ae4578400180022d720d8c1b116ca2d7413b826d24762d84166878f0e160a2c5b3806916c6490c54842cd835e0ffc51680010ece2bc2136c1af108a2134385870f05162d9c13b968f16c61bd4a6e826c84ef0da4548426d80022bc20d8cb690362))))) (q (q (q (ReplayFast.packedGroup 6 0x38c5a895c5001e06a60e38b4081c700543f98aee802b2d6c0988a2b06d600ac15a801516b2178c2fe846503520b1c0e68603137257140d88b510ade2d4c0718a8e826300545ac802b0bfa088c09895c50b7a2d444dc822f05b5088e01582c716b504c600a8b5904da2d6c0158aef03525d8c007845316810466015822316b503e69208a8e802b2a3c07c8b5b002a1d9c57740f980562d6c51582b506d203ec007402b82620a245158b5b00562d6400a8aef06d6046407c89b8823304c41448a2b16b62d4c2f6868506d6485c424876d02322a3a07cc7f301f100ae1448a2b16b60dac0988b5300562d5c91d884b0e1a11945778b550b9a238400784db000206bc997402b96aa0a24515813116a6079c1ab835b15de26e4158802b151d0a263b38aef05122d6400a8b5a85131d9c5478aef02622d4c5aa8b5b08e217a40f3835b2e2e26e2098cb5502620a245ac846515de0bd61ab800c851304c45ab8663169a1a045ad846515de0b8c0ae8e0f2cea28ac43489b882632d6c0348b5905262a3c1b486892be2149c5a885bf0cd22d042f79326802b04c45aa801505122d42098c131108a088a098c46506ca45ec38588430ac61b540a889b916a204c4b45960126aa0e445aa972f292d0b1e404916b0447490c54741cd8bc607320d8c1a9001e06bc1ad808d202506a61b2855303522d4c342822316aa155490c8b51108a21348bd870f0362252c4dc42238352119400a822316b2079c163835b13710b1e0d48b530bd2089c3c48a8e84470d9407c41a988ca06a45a8822316aa01a4163422383522d4411182c796b20a263308a8e844706a45a885b70a1211941b2822314562a3c6238845109a45ec38781b10aa226e2111ca8f188e21241448b4083530ce40d4855308ca19c41118b590ba64c82111c01516aa0ce40d4846510f212044dc4015802a21141b2833924762d4c0d481770a7106a63488470802b0d948bd870b002a2d64421856302a226e4098968b2c02101cb9781a8802b0ce41118b5306ca48ec422917b0029088e0348470802b0d941638b550bc600544dc8227283a06c200ac17706b64e844a593550ae61bfc35083110446005216dc35b0ae50b4e0ca8010858f003c1638a2b289a26e4b058a8e858f06bc1b282290be20d8ca0e82db070a465c19384a113710ace3a082b320d1047e15a8030800b001408f411d800a0472118c005046103be00280ee8587001418942b3800a239a14fc0051b590a760028d3c852f001466d422d800a0bd210fc00508c5087600282c683ff00145ec41e9800a08720eac0050f99074600287c6839700143df41c5800a1eea0cdc005075101f600287ac80d70014ade4067800a1cca032c0050ef5018e002876a80c300143b4404d800a1d5a025c0050e7d00a600280288093001403e404789ee13d473e40399f123d6c27d8f8680331904002c58900720664002800f00d6018c0268019008e012403382b30982240448282b91166029c64188dc80730014007806b2e4e133c5ea839c8037139c610400580360b8c2c48e0f00365ae4032800500c20b4c00c91bf0072066437e81c506ae14fa01cc1cb00370014030801900ca07448df85890dfa0b6400d86e1007207141bb8235053d00e600286fd03a2006c370806100ca0b642c48019237e05dc031804b008e0a840cc822d03360a74b9984d8803701842c48019237e018c00d803883a3074400280470092162437e85db2866133c0d181d5099a0a6a0eac35b0bb64e54b9d956483a300142c486fd28660ddc2679726838b0014161419b800a11dc2ae851b120102a64f4890480d70014030806708d900f60cd8c86800b16240024039822e26fa002c297000a139c0074005809a01240028293007200f40a8800f02ba02a4422806a81530a5c38587ff267202a446c960110b502a6385917b290e0d0c36b406b97c249dc2f78906807b242c14b895b09ce00e402684cf128206bc417902f00220ee4149897880730a5c02680492e4e0d7c0028293007225e445f89490fca139c422870b2672257cb0087ff10e900e60238049003201840e880a9045a0194033806308d2258c14b86d1001e0754026800505261a54b93835f0096087c1ae96b705c60b3c13a867b03d218d41b986a303fe06bc69391eb00d600f43c28038807b0a5c47d86d9121500e60d7829709ce17f4025803d008e17a43d584bf038a4fcc01c885483d30124b93800506be07a2116c4cb056615720f4c575052e003c273804d052607a210fc22d2cea0dda0e8d72700c60184032806703a20acc201821f137e0d84b66421f880601245ea82970da2003c159804d000a0a4cb938061009600641b091bf06ba162c3d196b70946087a0e8d727125a0d7c2f48685052e003c48688fd09ce1f0c3d58553097e074214bc38306be16240248005052e0134149897312a6262491d884d0e1e0e341bb88a52d72465c441438d852e01342c48049000a0a4c4b989890bd20e0c463822d06ea220cb8b88e287070a5c2c48049000a231c026829312e6254c0d7804b13120da481090171fc63d4c2998319203e1ae47fe429780c2006419184f10b1202a415983830dea0a5a1c1c04900090c8e0bb85cd032a0044374431d8bc632d2161c91710f60ac444f422d845e0b142fb92f0843f22d444a81e1126d08162fb84bc83d3) (ReplayFast.packedGroup 6 0x844106830881df05741f882e32cea0d44a3685ab08920fc4185830f052e03bc10b81db27c64d5caf4414d84360532164c2e3246d0a5e185830f042e0a5cb0442af828e08b214ac0e506990a3637d803c85070d7401e426b83aa18d2130c1bb270908960bb86c50d2206fa111d259169505ae0b6816b1b99083e2cf848e84172e047d542039e163c0c1408e5e80cf086403341fb8d2246f2066c42f019907a62e7843a830f061cb7941b9808225a20c3c4871e590196032827482f71bdc01e4047808e28e205fd01b1ea6126480b405385a2014a00bc017255650cc0c781990959005ea1981770dc6173400b857f23ea1b9c9558c6f189e50a4613401782ee1b8c2e686e706ae4aaca198031002e08d4b8a913709ca061a00bc1770dc616942cf92ab286602fc153800f002e065c627416583d61aac1864017a86605dc37185cd25564c4ca28855f2796168c18295b708fa1054a358105002e038a0a4c621053500d662a8034824f11ec1cc41218ca2372a08ec6cf06e1044e013811c820f089488340f386720cfa06ec621077d02ae30980aa81af083410740cd81d2314a065c40f179d03267fd8f5106323f82059c88f0aea3762054c46113d9025e07a86510cae07a43604085927a18ea040c19d001e063404081af1eb1020604295bf012e5794aae827d01ba003c008818d04c61a6405482f9052e49e4402808104023e7c7ed81631df90206adf95e5035e0f3402082431de6049c040903501b62a344ba86b920850206205842901020fc4813902f020e40ea054c18d010a56fc04b8263034212ca04bc097031a404204bc085034a2b5caf2822d05964622042c1a1012e06347cd80850f820be47d9837b1f8d025e0d0819d0166063404282f9082e02a4059818d010a025c3de82f9082e0c5c06440a984060c0405440b3819a02cc0658295024103363e080df28ad032e8728c01220d02ce0c680850f8202cc17c841701960c543de40cb810a1f0418080a905f2105c10180c9033a025a064c0f700ae1a5400840b384d63fa2054cfdb02ca381a04bcdd702ca3d62042c18d0ab901be0738222807b00f403780cb202901be01e80c7031a3a9406780c9019a447471890bb0ab6185c164842106b100f606b90e7001e05ec89080b3094600f497e83111d4a02a47bd80971e4603cc64b80310306063c0378fc122161cec04282832da1035e04b817b01665c140079121094600f488e83dd25fa02a47bd8f2301e600bc19382db0e9e063c88540b381523dec04b8f2301e6049c089817b224202a47bd80b30932445401e911d07ba025c7918127005e0104398926301ae439c19581fd040e082c82f9087217644940dc8543106200cc130915d051a07ba06bc0a91ef6010404b8f23005e049c0bd9121007a44741ee873124c602cc24c9115001e4bf464b8031041207ec1c140b382f644840548f7b012e3c8c07980b30e5a1cd403740b381523dec04b8cc31e4500f604b803d01ae44541f281830165035e0bd912101523dec04b8f2301e6049c02083d301ae0abc18980ed029244441a1840b020d0d0e006846681af11340bd9121012e3c8cb8284870912448c21380d7117505261f581488623003c0bd8343062105260fb82db029201221a1c18d0627025c01e4311831a4bf2157c02f219105ee04b8f2302f6060ca1f8312800f0f4400340b39f82025c79183111071025e0bd8097065e447204bc17b01523dec1a18fc106c2031c07580df01ca00c47528e31005a0dac890812d07ba0e342229115263e444404b87370e761c7c39480b32b820abcac0409786863f041b080c702f603ac01880df1d4a0394718802d06d644841ee838d00ea111488a83c3004e02a47bd807301ee01bc04b9581295e09f40f69086812f05ec1b080e51c620d0c7e080c701d600c406f8ea5005a0dac89083dd071a111488a931f2222104403a83c307161c9c3ce80970946003a1c6c0a91ef603dca0087270e7255dcad9820903f644541c1d1252396421a1b5c17b06c20d8e03a810486c3562c0bd4343ac1a05ee0bd901481a30fc422440cb81a2032c718431399123f02188c959191102a60c480a8810f090c04342dba1ce080c16d905e815353dc05440d7a36a13ca065c0d901ae032c88e90bb1d4a5794adf85dd0842099caae42dba1ce07f4103820b210e42ec16d912484c309842908ab0860717f4a2142dba84e009418142c781d20122112cf1702e2401a01bc0371889070e0e18224856b06bc1b29184856317bc225428983321d42125c0250795088e13193350fda59ec2fb840c842711f401441c786ca089cb72410d821a00a20dac6fd0369011e0238eb309f239fa0d4ca1d0352286c5138a190952199c9b98a06836306bcb4741a99436287451381b1144a06a45108b0f10921f7410984db2866071c4c64213944e28740d48a21161e212c38681af0a06114c50b41a9943a288c0d88a25035e289c0ca806909b62c0493b884b0e1a06a428041b19446289c50e84e7039a28840d8883322d6488c50b41b18ffe4ce40d841cd84962c3a0e3c2bb0b7a071c50b40878bfa0aec04341b1943e58044c641a989462862098c25b0425046644e926f0f6903e600894ca81c700ac0988a2b056a038c4dc85bd001e046442487dd0351038e5ad802b0bc603e40988a2b00560ad42fe88490fba)) (q (ReplayFast.packedGroup 6 0x3e606b800f0d0e497c425870d0986114c0d785050946038a070c08d0a7d01a606b8069001e0b342f180e309ca115c15a406980d20384278800f01ae50cc16689c281c3038406b84f100d20d940078453002e1a1c92f884d0e1e212c386884522f621243dc86952866218c42f81af03a60e142829613057e0af425584a70e2a1c243be8723066204a49b3859b2b020ac2070c0d7001e030e27084ea80d313c42ec80bb01ad005e03480150dfe005c008808d099e05544824069802a1bfcb77401581ae0054070974b001e13840d78d1b00d2030c19c8365268a0b22070c01500d2035c0618365001e0384a1984db09e20bfc0d7934502062e6a070c01500d2035c0618365001e0c8c26d84f105fe06bc9a28b9b038e278a00ac0c301ae0d9400780e12496212c386806902ee06bc8ce801481c301a406b817701860d940078265171a4ecc425870d049e005607c801480d3079c0ca84db00d2030c06b8365001e0384081810b172e48ec1ad8845138a45ec9688a9e8217035c00780c3032a136c1b2889101ae003c06183650d0e1bbc422917b032a136c0f380e102060d6c4e192d11539040e2f7844f056903860ca84f109b6030c06b8365001e00544488000818705dc06184f105a6532a061c0c305ea29fc17a80e110961c34061800f035e467453e40e181ae030c3f38a7f1656493c93b8ae706be2c040d48069026d030e06b887f01ae0da400781af0b9a213438780c309e223840ca8385065a2c4c4438b1e8187035c1b4800f035e0bd406180e309c24d1400040c381ae212c386800f035e13948cd836915f6030c57e40d7801e06bc0bb831501ae532c0f384670d3640340bb80d72996023206bc31506b606ec2ec84f10806065406b945101fe063c1828105196e57ac23d8103086e0ec4afe964f2b7e124400f808b04e61d4c2fd40d7862a06ec27881952dde0d6c06b81031b5626140709189048a1572070c19909aa50a4909899f06f21074352818481af0c540dd84f1032a0d6c1ab80d7035e36aca2d951901d20fc42c2828515722fa458b810b13b5035e1ad95bf062a06ec27881952dde100c2ec8357035e10dc20281cf0d760b8435b91a902120fb43e882d9098246245ee92790282038410d80d7063248e445087ae839f06bc0238321063240d4819902b039e1384a7b85d5178d0c865c88a87173d0c662228453205e13845f4421b93960aec5dc41cf835e3bbc5ee90352066121cb1e828883770d6c18a81af092606ec10d881918de02b4057959f003e46a418c869b039d0c661ad81950dea5e5431a84cb062e2ac4111c3f70619086e0dd835b06ae0c5410d869b0dea01a425b8223089e27040718af900022de454d92d109461f4c22e421b89260d6c0d7821b0dea01a418c8b0d06410cae5c884a3173d0c864ed89cb13ce11ac4fd43199696038c0008b7909464e9c22e421b835e119c0e7c5c9207106ee249835b06ae0c540bb80ff279617140c78183031a06ec10d95eb039e0a8418c946b046e008c6fd431998b21b845b8421b8312060c0c785c506b64f2c37a8b710b9a03fc1ad83570c1251ac0a182f9060217dca6791f5046a25dc46689ac83770c540c4818d0306063ca2881050b8a0d6c9e580ff06ae1a6c2e681950dea1334265831703761824a35814305f217dca6791f504350c5e17680f483771bd407f817703d606ec3548c970c6906ee03486f506b60d5c363830d037e15d40ed81bb0886027c6654315835e05dc16a86390022532c046900e839f0ddc11a964b039d0bfe17f8b82862713440e84155827e1bfc41181548623195c355830a861f504c02d42fb86e60c2a16dc14106410476239866d0239082e118933480970ba402583528057138c26f802a8227044c10542c997362e1c57e8479153d061e0c396f31ace450a14bc5f70961047e168811e850b0a142ac9025090e3baa142c559090a122c778427f8cca3142024c3f301da012212fc4411c25086e11a8de2842f003c0d784f109b6085c46f802b0ad62e2a10bc00f035e13c410b86e1011a119c285900c842f13c4000974f13c2071c5cc42118bca4852107c27f0fc1070617b93630381075e60490df06fa42720e5c5f70c6251fc21e820e830b05dc17681ea829f1bf414986fa829b11dc216875e81a7082401680d3030a078a089cb811f420a1473740ef883e11fa039c60d0c3207ba001c00300e61d04164407380e603bc171800302260d442d581ad08a202dc0a78308822701cc07782e3029a5374aef942900e216d420c8611045a072c8f740ef85c603bc089967506a21f0411f94f2822703bc171814d1ad6126c25a40ef80e60b8c0a680ef05f612d2077c2e323060b8c18480ef04720d2c12f834081df133c9ba407385c60c3c185814d000601ccb3a83510b5608e405b968301dd01ce171830f061605340018073266e47bcb1d96830b5602dc077c451066d01ce1a582c8800701cc001813e80e70b8c076832f28ae0c2a025c23f0051000e00183350c0a0b8c18480ef2d7201dc025857503b653ac0cc946c8097050c03b85b50c3e25941168349084e08f49c2400381de0b8c10b814d066615ec108860506121b1c0eb861329ee012c11f823923660e8c197800f0c16243c0d780c90005012e2bd80ef06661b1c03d807302260b8c1a8804b0725085e10f800c8423) (q (ReplayFast.packedGroup 6 0x6060c080c2841306346c341ed84ba0c320f2c4e710f9070607a83f5024104768d4811c83030d9c1b4899c82f719c406786c30aea0bfa09bc27505d504ce99f8a5080571394015411d82120b3a085c509023903be16285f712a21a84a3f40e38bfa05ea067c6c500321afa05ad4f7061603bc0a096b0815f060499b40ad86c6562a04ec0cf0acd026612e8790811f50ac138935f2a3a5ce41f982c680ff05dc161945f0d8500fe0ee82dd0435006635286af013a006417e803f0996061412884cf2cea034c09b837705fe236c2e8955d04f20244138403f80fe135401f809d066a1a94124855c80ff00fc19a86a5049202740c289f6807f1aec35786a505fa006404e803f030a08b201fc0d309aa59d417f829105bd006600c84cb06da1a940c28275099e027419a86b9038e00fc17f8061078208ec55b800529e60e9c10e406186ee08d43b1403f889a0052015c4e101c5006617f86bb0d4a027418982e504ea006417b805f09a61354030839300ca067c3c1847b05c617f435c8695001e5adc0d08931008e00fc0158929130202644ae83b304261dfc0e085310bea042c0f78621129d00ae04e86a50d760bfc18982e500ca068413a84d309aa01841c9800f008e00fc35c89312d6e067c3c1801905ee11ec171833301ba24fc4a7820900560a8c2e785f5080a07cc0e08133042601fc04780b5066e1c9c4028716811f253c02381e50502080c7f481631f4900ae498894f041224fc023803f00be1e0c2fe8695015a02bc1d9801f00fe01d49fe877f03da023c38b926327e600ac39387310a2e02d4101836b19850c4e17c822c85cb1aec04e82eb0459084e1098004841f13540c2409d813a0cd435c945723ea03b455b82fe82a73a7c7ba91052202001c881409d8d4a0274069c4d303a1027606982ff0726060c0c78029031a0cd435286af0d76515c8fa8237001e039494782350139034e19986a50d761ae418981530996063c0c4818d05fe09d41b98185251e0b940f6823528ae03941078f751d3e389c882910901a642b20a9c2ff0c2a054a1b5c94f008e0794140820321321224849427f8c2a18841ec4001800209fa0a7c001029d05ee000817a851b000414641b5800206d20b0c00102c10d96000929286c3000422c41a78002069a095c00102550d76000850686b7000438e4359800216621abc0010b2103ce00080f2869b0004704434b800235d21a1c0011a9d0d060008ad2867f0004397433780023562198c00108e90cb60008a588647000465543218002318218ec00125310c660008a6e862b000495a430580021bea17fc0010df90bd6000897a85d700041ae42d980022b0a169c00114b50b46000893a859b00045ce42c9800230a215ec00116410aee0008bee856b000452742b1800230c2157c00114210a7e0008aa8850b00045754283800229ea139c001180909b60008c12849f000459f42478002312a122c0011815086e0008ae2842f000461c421180022eda0fec001177d079e0008b8483c3000462841dd80022cda0ebc0011885073e000897e838f000427941bb80022d220d8c00116f906560008a3282eb00044cd4171800227920b6c00113f905ae0008be682ab00045e2414d80022e3a09bc00105221bf2014c06105d20a7c1a9840708120bac01440078932001a099c3df07c20f52085c2092a55022e00080a704c6022c630410382860aba005c7410116192a003c00700161c1a070cf4102da374206bc0d702e2228206bce5702ce3952067c16b1dbe05d46f540c3934e00044d689ab134a139c4d09223108a1c2c05dc7ff2732268a052c0010505023e3488425251a09d2015c00100561384569877080a7000437e8052811b301c52e81e1158900be7d58f691e1241bc74890bf2182427c01781fd190a033c05240698f2a1bba00bcc0903ae0dec1bf4015829a2b5a000c177002e005400780c3000205741ab82e3112e4f1ca659773011a136c233850b0db900060618069002e003c06b80010bb213c40478afd1366114c2de82bb093e0c72047c5e30176271422982b509c22732000c0c301ae01a42f1800f002e0054000850b09ca023c12382b51365030eb5c8015002e003ca1984f10a16035c26d80690bc606bc15a854f2309023e1fc8afc80d3035c0348365001e06bc00b80151732492c422884b22f61c348ce800109e250cc241406982ee003c0d78017002a2c740ae83572cea532c61a808d13c245940004017811e030c03480d7001e0054911884b0e1a06bc07c89d5001e035c0618017002a01a4911884b0e1a06bc07c80e1162103e6251975081c317bc16697171565023e06b80c32446212c386943309e2005c0348015001e06bc10b919d15e9005e0ae967502ba005c337801506ae0b8c13693c7112e532cbb9808d05a2136c233853f011e1b72061c069002e19bc00a800f035e030c581815d06ae0b8cb3a94cb2ee627240469165168d030e06b801500d21a1c1b282170dde50cc42289c922f6582c552406981ae1a1c007925f109a1c3c03480e109e2030c07c9433135e0fec0d840f9802e19bc0ee80e08187005c33780e129960d5c007845301ae1a1c92f88490fba084403480f9018626c207cd5f701c303e403480d7001e1a1c92f884b0e1a00540d780e1115e5d4c57640e1802a05741368357026659d4168894501c1) (ReplayFast.packedGroup 6 0x76405c402f860a006411d8189031e06340c1817728a2041407f844d00420094013802f0626033cb58819b06a61a4417d83c9064602e606a80b8805f009c0108189031e0c1400c823b031a060c201844d0aa60ed4122807303ae08a409d82e3067a58c44b8809f04821004449802f0486032c1cd83dd0412315406c825e80d706240c78305047606d400c84cb031a060c01e9451020a03fc20184db089a031c072936507364c7c493814f012606fc03583b10042009c05c8553076a01cc1718135013e090c449802f1b06097c6e083dd01b300b406c8a8d04560c641e740b9837e024c493844d06265ac44c1891306a60c3404f81db112600bc6c1825f1b82090c0168a8c80d70c1400c823b05a6017c0bd85250cae0c4c19082fa807b05dca2880ff08061134a7b946b2c1a08dc0a1802500460b9c8fa81b300d6037c0c783c3007a08ec182814f00321a840f481f1062602e41a98301023500f6201946b004a008c0c781430366037c07f945100d647d40bb8237001e113401e869103e207340f48065058a58120e6c2a108a600c43f486ed06c20734521403d802200f20a6c84510961c2c3868501292e05321bfcafd059a2a7c0f28b9e86570534a4b883322d6497c195426584ca4482026c4030bba01321bec177062e07aa1bac2692cb50d7611d803c861f0a3407a835d2d61091e1dc824682531154094414d829a128c16642c785462592096c12d2b660f4c24c93b684ff0bac185426f9efa422c75390c113b243a20d4c127000905b6353805081830b1c0b680c10f4d047e13f826f047606a408f80528353047c0d4426f86ea09ba13fc33904df08ec052413195ae1574098826f061d000613f8000834f069c000408f811e0002077c0ef0001047e2fe811e8017002c00041cb83960002159c2b3000101ce039800083d307a4000400380060002135c26b0001024e0498000835b06b4000414982920002059c0b300010dee497800083f307e400040bd817a00020b0c16100010a5e14b8000840b0814000400d801a00021b0c5fd06c10dce4a88000867b0cf40004009801200021b8c44700010dbe221800086db24a4000436ba9fe00021a4c34900010d8e219800086bf108c000413f827e00021acc35900010d3e3a08000868711bc000433f8bfa142a19bcdf700010a6614c8000866331f4000418b8316000218fcd8f00010c4e55b800085ff0f1400042f587820002172cd1f0001037606e8000853b0a7400042df8726000216ec34f0001087e10f800085b317f4198421d843a0002055c0ab00010b4eb008000859333d400042c78bfa516a162d79500010b0e2fe851a80bf017c00041d583aa0002149c29300010ad62a6800085530aa400042a385460002148c29100010abea3f8000855717f4ae3428babd20002141c5fd2a3109ee2fe945c84f3149c000427187020002128d235000109362fe87ec848b15d4000423b8bfa0bfa114c5710001089e31480008437189c00042178c4a0002108c61500010786309800083bf184400041dd8c1e00020ebc60d0001074e2fb8000839f17d400041c38ba200020dac5cf000106c62e58000830315ec00041758af200020b6c5fd08d9057e1628000826718ac00040c38c660002043c6310001019631a800080a7003c0298a5d010e06bc099405380ca0d7c02980872d7217f427381af1cd24e94387870d070a0e1c2808503040e04e406d83dd01861ffc419916b10fe496c50540c390a6213c54640658186021cb5c802900ca136c33d869102be12fc4c981811109036652f8a4909462952061c087018629e4534866309ce1b5c0d7883f0e1e03641af86f90709030e061835f01b30574008937481875ae40618999001e021c5078b3b0515030e04396b902da265c0d780d9018505b6043971f1831021e1698283055e003c0d7887f10961c3407c82b480a705b499b8053010e06d2029c16d266e0a0c0ba80870486014a043c16d00024cdc0e682ff010e26520b6c16d05fe00f20b6c355036a0d54029800106be5264419916b29c248643438a0a82d734cc725402b80560cfa08fc27d023d00ee488803a81175e1c0454127880e049a08dc2a10555027e1af809e819b0334acf40d986d245ca000c0d9000205ac51b866302361f549b98be882d703645e1800102d6046c06c8be910fe0da473488450eca1c2c36a8bd70ece292c06c8b8b0002046c13d8bdf049a0e3c0e189d482d7003c00084e702360364588887d17d104a61038715040e1dcc3be8129044e08a4160411b81b22aca085c5ef097d036606c810b0002003c26f8c0d08722b92085c5bb00010366000800f09be19ac06c86d7106645ac085811b15ce295c9118a3e82375ae40da410b83522b9c59c40d98002003c26f866b0dae20cc8b587670d062ce201fc1d3001d000610d800102ba5ae4b5b8052800309140ee81e100020dbc51b803f059208440d8894d10921ecc3dc9271103e05b40eb824d042e4c6c0b5403f801e0784122840b000228dc0ee803f068605ac347836f0dde212c38688470f9e1dd442487f905ea073c251810b093a469c9a284fd042e046c1db80d907a24ca40eb845d08be205c0ef831e834f1d042fa843e82e305c43b382d282e30b6413683690d1209f42f881a7109a1c3c00791972d7205c20ddc45708a606ea014c15d0051)))) (q (q (ReplayFast.packedGroup 6 0xfc00d835d00a20394b27805880a300fc0bb805102ca007600d835d04d21a6408f81a30282048c00e91a9237d0146028835b00a901661868269023e4cd41904055803608ec300405180360d74028823b0d8e09345994051807e0d7402886990445014601f8871001e05dc00d835d047607ac1fb8691061a06fc134811f0556073415c40458cae0b6a01fc35d05e6195c00d823b06fa00fc300943f013900fe1ae82ed0476195c1be81c105c60bcc00d803f120209ec15c84db000632f40368159002500fe1ae82ed04760704082401b86ba006c01f86ab041d00fe1ae803f0476133c00d88ff184e066430e401b8306006c11d835d062e133c00785e3007e0e7461381930332065cb2d97871a8a0a0c07483750f06151c1aa80310816061c03f830d123219ec35486eb074a211418a870b2925006e00d804502ba093a022c01b056206bc142823b007e05441ae833901e60cec17591a10f1a0e141c38327055a0d340c98199204202a40bf80ff00a9006e0cc800f0476057402284cf003501161ae82eb0b72521c41e874502a2139c0d78179013608ec01f817d02fe514402280990f4e018c04b830c808b03fc0d7823b0b72521c41f870f046a515407d8385057e0c9c04a8d10807f0574aef835d05f21a540bb830105d6090c01f823b068e08d4a7b86c30d8e44d487790650d2204e493980a9212206dc0e4403f86ba0be4aef823b29ee1b1c0c1819705d608ec007803f0332236a01fc39d1d5e0fcc0cc80c0806f1b140fd8d24802b2b5c00180148067593c19140278586005c175834505be071c00189de802f0d5401b401383760b62003c31f0d6e0b92001c00705aa001c267802f08061134000823b0026005c05283770bba000c007829b0d4e06bc62b4017acea047a009c44d005e001c000823b0996133c009967526ea09d417182e9278a46a408486912c86014c0f8841902561fa2009c44d005e001c000823b099e0294001867b0d221aac08480132b5a53dc01181f1001e02a42298a9d053e29fc55585e117b5004e355865706220c8c480400382ee132c267840300a207ac480890505da048421880a3019600cc0d44001899605dc00186b70d460b8413a8013099e0b6c46d800106260bd411a8dbe8027100c1bb82f502920c4a001c1b50806004c00b80032352009c01f88db052e0dda01fc17729ee0c4416d4027836a100c1a182670eb60e7c4df4017802606d42678403002e0a5c1bb96b90239005e8d481b50806022c0f483ed073e1304462814111b604ac13396b90469004e0da84cb02ee133c03280c304661a9c0e982e300a208d41bb88c52aba0b6c46d4007805e003c03c80590042004c11d81af201e402c00b819f03423d440038e78802f006400b8001043602d446d4013805e133c00780790042006402c86950806136c226823b052606bc8f58027021e00fc00982eb06c60a4411a8377268a405c7ca901b1fe202fc7fe804501b6081ca7b8cbf1dd1004e0c596b900a617c45f08849108a212c3fc870b0e1a03e41a080bb097e270c00989d2807f100c01f818b2d72014c03784a3267e40b412381fc80df0aec4ed88d7249100fe1758291046a0ddc05f901b033a128c9008b90804f100c013826d158a2f1ca06883b10661db48d0803f05d62c8c14892e314b900fe5cf8c070bd62b140c596b900a602344f3836722cd009e465802702aa2e1c556810b03ca2734b5c8b08804f232c0138b97157a0a1c1394027a4ee2124422884b0ff245ec385870d0c8e4d3c28082d1065a05c415e82cd095e0da442b8129007d0086017800f00f2132c26d807b06fa19ec0d7802108a60cac81f4021805e133c03c84cb00f60df43488317089a0084480800b004e029c186819f04d20c82013c6a900de0192010c1b508061134a7b82f906021b1c02f81750302029c21d83b100420094013811703e201c406280d9ad6e0582062c0c511b60364656836e81b3243c64640a7921e1b1c201844d00160bd41b786792aba323203dc44d001e00bc97e4079827e01d600880e280b34c7c26584cf005e100c22680a7003201d403c82fb060e5ac410c803328a615bc02c888e80f305dc06a807900f5035608b80d9049101d600c81770806113406a807907d201d4362811701b31a4412540d582ee01ee1e48691019e08ec1144075a63e05dc03a807b07560fa4b5886c5061a1a441e58021004e470c0d581da814f05dc06a807500f20fa435f8691079600840128117120224140538b3304d503560bb83c90d221b0c1be828f1209031e17a821d062500de1488376805f5144082800f03060634265818f005e00dc22980c700220992063d451020a003c0d284db01720dfc0a68b0f17224cfc0fe40b984ea5adc029869128aa19e43f44037805e06240c784cb031a060c01e9451020a100c226803700ca069c1a7833128a601ac1628679278a113411a815305d60df418b96210f2e1aa418688d1199500dea288105192e00dc035c011051900de07a86c7061a091405b836e805f132c01e9451020a03fc201823b060a00640178211043603acb58835f061a0bec12e82ea805f0c1400c823b0312063c265818d030600f4a28810501fe100c26d844d00d606cc092802f0786053c05c83b5048a01cc173807d0762082c01b40b9889a0c4cb588353061a0bec1758323069a) (q (ReplayFast.packedGroup 6 0x2c00c830b111e06c412281ef2d62538ca0f80068017004c0e9828d01fe05dc0048001016623fc64b94570532037c49a82a4801300042d285ab003600240058477002a0c92005c009003601ac000801300160bac00b823d047e08e41718023005215740e380530032000c18689df26a60d2c16e8034805316ac2d2801307460adc189400b801216ac00980290746002a014c01b00022402004c01b0b6216ac00981f90522002412d802580020ddc11a88c48013004c2d885ab003601ac0008ad708ee095412c80cb00120cd4014808e80471ae41228276804300041bb82ee803701ac2d585a50002004c07f818d031e008400d802305d602140068dc5046a009464b94e3061e0c2a012c1770026024c15a8229111e0a7404340238042006c000818f031a03fc11c8053037a161c62a81130076370447c816917fd0086009806b000200840c7818d031203fc2d885ab048607e41488861046a008c12d825704a65a046e08d8702de0b043b78723004a097c0f18e5d02d239c2012c01328ae1ae407682ae8047004c0358001004216c42d581f9052208d40c7800d0046009414e80298d720aba012c5b10b5600040658dc48047325c9b740218042008c0128c97012e0c2a012c013069e0acca0f84948047004c2d885ab04ae094c1a782b3283e0c5c186402180420bac2d58013047a08e417180ff0b0e0a2c15989568043004c0108c970565008600980ff0165007610a82ce8037039499a4017868a0ddc11782ea8003006c009801d027e132ca7b8001028a0be41788333051e00640ab800d043e1aac01081ad00521c42000c01b038e004c00d801d027e005c0a384ff0001005ea7b801b099a004c00e813f0996008c0c082450452514c00b8217084e0dc410f80f50802045411880251a7e0c2200bc003002606d4266802d06de077c02783d90e22236c00b834505d500b6009813f030208a4017802d11b600c41bb82e3076a26da018c013030208a4017820505521a8409b869e805f004c0f982ff14e100b60d088f28047006c0018013036a003ca7b84cd003a04fcb5886c7004600b4180802f03de0bd410880312aba06841bd832080635ac40bb86c50d22004c01782f5006e1b1c0da81ef0422236c1bb803100a500de0f9812f03e900c60d788ce805f004c189825301220bac1a288da805b006c00983090e22208401480b7062500a600982f506a255741bb88da8047006c009801d027e05dc36286910d8e5ac40da94f709960d2c21383492b2e10040118077022a08c401282610611009611882eb068a012a011c01b06b605dc36286910026045c10f802301e20094180802f044100960fb81770d2a00dc7d8858d1ea2032402b401d8036132c0a191f5003a0cbcb6980130032055c032401d803a561c0c7818d03120cbc07f9451002606d40a191f502ee006c2018003087651ac11b802500460ec415a94110d26024c137805f046a0c049ba401d838e006e00d958729ee01e400e81a302ee00a400d80132312100c32a82cb020211ec124828f019e41b4038820b00e500a600d8013001a20640e196b904b60ddc0e9829100b603bc069401d803657940408013001e139c27083592ab9006e00e8c4f060a00743e082f90602004c00d805f23120cdc165886a803b006c009832f06d9006e00d80290f82004c016802f05f20c0400e801100be53dc0d181b906ee0d54b418117004a003c08e83b3121e00c410d8eaf073900c645588770d2a004c4b586c702660b5c4ae89310efe13ec36493f2803700a43e0802d005e0ab417c8417001e53dc1ab84e509ce006c18d81e7032a06bc1b38068805b00ac01487c10022004c016814705c20b24260402d8052313c00e80290f820c0417c8417086a081c00794f70372243c016802f00220bcc0188a3a805b21dc30582d702d6011c1ee804309f600b404187170e4630bc7cd87212802113c05040318026078410b8965142a045c06a939b130d00be00980d88053050c00991f5031e003401483010fb2263c175401d8056020200dc0e102ce05cc6e7401380ea003c009865502ee006c1ae823b007a071c00e82f905ee0bf4018964f28ae03b40178b7080632404218842d049a2ccc15c80310d7a116c45983d7119200e47ee903f1dee5e040208201197d007600d8013047619746e4906d07ea0b2c1868105003a240201ec65d007a372483682cb0c020274033830c807b0be4300964f0139004e028803f002605dc1ae823b05f202b436186910d8e53dc007945302860d7411d82f90d8e012400d8695007a454c8a48f871f9a453c27080f7025900f60a191f506ba08ec17c803d031e4f5a01ec4f5031e2a02009c35d007e08ec02882f9015a1b1c0a191f5001e00c40248013031e0152009c4db007a0cfc00987fd19790126181804880ab44c41bc90f4807f016402a835d001e014411d803f02ee07ac3488063000606bc81c406385f20c04213842b0606518c03180d10d8d018e1f9871880b3071c02ac35d001e014417c823b0036313c02a811f04c64624088839d02da319202ac08b0321014602880550476006c480405580a200fc00d823b00aa538ca0f82331159015611d8051007e006c02a8335192e06cc07683f71159015601f830d02ee1b1c36188710d2201540ec94510e31015608f801b06ba0bac0c680b880a3) (ReplayFast.packedGroup 5 0x2417587d10016223c185824505ce5ac40a589f7038e056c0cd400b8002133c00482eb02050026009800902be08d41b5806b066a002c0ef80170296051c35380110cba074406583290b29005e009806b0012002c10d8001044e057c11a833501ea005a005c0130012057c11a806b066a000400596b10d8e04cc00bc0110286003c00ac4cf05110046186825d0615002e004801302be002c8dc962100d60cd40a58147002204840f68dd88023004c0af823506d6004c1088001038a101c1b180cb0b29002e035833500ee05dc009827104521a44ad180948013004c0358077001209c411481cf10c20b1c157400980d60cd403b8001002606640cb819304a208d40f984cf0fee0c7400784e709c20d02003c1830001000e2678001802e00240098015000e002c07f94510022070c00082a30806073c0f983c92c42000c9b28127036604f40c684cb0f2e006a001c007001602bc008823506ee005c00a8003000210c421389ee803701f40864017802a002c0088007002601348c481cf031a197432a847b006e1e5cb108212802b071c00a8007001602bc008800106ee08d40158d0e802b001c00580af0026070c00082950b520034019865d038e1362008c00b0012004c0e9800702be06340c782a68017004c09f800b000e59d40bb80130002006400880d30806133432b800d06461572008c0190012004c003800100e60a44012823506ee55743b181a306460114b58400b802604fc008800b000e59d4003800100260dac012823501161d8a005c013027e002c008c013000e00040e980bd02620dca005c00f000e59d40bb8001004a08d41bb955d034604641ad801300ca02c435382da800f0024000800700160c84008855d038e100c01389008023001c00480108017001c004800b0023063c190400b8016001c00080e706ca0b8cb21801c8017002c008800f002a005c00c8013073a14f4032401780260a74acf4015801e001c00a82eb05c60024190827d0022000493c95bf061a4d4c00b8bdd003e067c00d401f8002035c27c82810fdd006e00082031002058c3d740178026002c004959f084202ac1c481dd002d005600a8006802f033408486c6802b0bacb5b805280230004003800b002212ec00995bf00120bac171964300a6071c00182a3001e073c01b81af119e039c00e401180264f2cafe964f0862007c13c82eb01fe076c474400b8022001e1468001000e002c00c89048017000400384772b7e2b5c25d800926fe004c183800b1bb203740e58060801709146ca40078002004c07f828d000e0394a1f94570616223c12296b0800f004c14680ff00124dfc000802103a6))) (q (ReplayFast.packedGroup 3 0x31a003c00f000601ac00c8001030606640c9819711b6004c1ce822d053a0bac6a2801a800701ac0098003000e002c07a821b2d61002e008827e800f00040cb8003000e003c00b800b000200240358013013e00740ea805d01d2005200ec0010006001c005809f002e01acb58830d06160bac13484cf2425005e0cc8000801701ac009800b03020834b58830c801701ac00981bf04520892001c0010306005c00080090006022419186570cba01f40e8800a8007000c00b82eb0002004c0cc81970037484c1288234802f0004001851f061619740048001011207fc26b800ba4aa1302004c06b0002004c03b8071066a) (q (ReplayFast.packedGroup 1 0x2001c001000603f40048116800700040c981970332060c035800306660024009815b09aa236c26b80070d5614f40c28005020e003492a8235043e) (ReplayFast.packedGroup 0 0x302ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37407 : (runProg 6 (evenMask 217) (s37407,get4 s37407 0) p37407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h30 h32 h64 h78 h79 h90 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37407 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,Z7439,(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z5190,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5805 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),Z6791,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4182,(R Z7587 u64 64),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5421 u91 91) u106 106),Z1135,Z1135⟩,⟨Z2140,Z6054,Z2140,Z2140⟩,⟨(R u57 Z3002 57),Z6942,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4530 u103 103),(R Z7734 u30 30),(R u65 Z422 65)⟩,⟨(R u90 Z1331 90),(R Z5537 u103 103),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6346 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7098,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4718 u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5705,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2715,Z6630,Z2715,Z2715⟩,⟨Z3591,Z7261,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7460 u64 64),(R u65 Z30 65)⟩,⟨Z1018,Z5231,Z1018,Z1018⟩,⟨Z1954,(R Z5844 u112 112),Z1954,Z1954⟩,⟨Z2900,Z6831,Z2900,Z2900⟩⟩,⟨⟨Z251,Z4242,Z7635,Z251⟩,⟨Z1176,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1176,Z1176⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z3083,(R Z6995 u30 30),Z3083,Z3083⟩⟩,⟨⟨Z517,(R Z4574 u106 106),(R (R Z7762 u30 30) u64 64),Z517⟩,⟨Z1364,(R Z5557 u107 107),Z1364,Z1364⟩,⟨Z2599,Z6418,Z2599,Z2599⟩,⟨Z3375,(R Z7135 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z5091 u91 91) u103 103),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1735,(R (R Z5732 u103 103) u112 112),Z1735,Z1735⟩,⟨(R u117 Z2738 117),Z6713,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3639,Z7320,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,Z7484,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z5266 u103 103),Z1070,Z1070⟩,⟨Z1976,(R Z5862 u127 127),Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R Z6862 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4354 u91 91),Z7654,(R u79 Z315 79)⟩,⟨Z1205,(R (R Z5478 u91 91) u107 107),Z1205,Z1205⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6202,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3100,Z7038,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4620 u107 107) u127 127),Z7810,(R u68 Z581 68)⟩,⟨(R Z1471 u30 30),(R (R Z5653 u103 103) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2648,(R Z6494 u30 30),Z2648,Z2648⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩,⟨⟨Z859,(R Z5137 u127 127),Z859,Z859⟩,⟨Z1790,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1790,Z1790⟩,⟨(R u53 Z2759 53),Z6740,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3697,(R (R Z7361 u30 30) u64 64),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4150 u106 106),Z7533,(R u68 Z160 68)⟩,⟨Z1115,(R Z5293 u112 112),Z1115,Z1115⟩,⟨Z2056,Z5978,Z2056,Z2056⟩,⟨Z2946,(R Z6900 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),Z4414,(R Z7691 u30 30),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z5503 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u14 Z2361 14),Z6274,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3200,Z7069,Z3200,Z3200⟩⟩,⟨⟨(R u109 Z645 109),Z4678,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1554 32),(R Z5675 u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2678,(R Z6553 u30 30),Z2678,Z2678⟩,⟨Z3528,Z7220,Z3528,Z3528⟩⟩,⟨⟨Z935,(R Z5161 u107 107),Z935,Z935⟩,⟨(R u4 Z1838 4),(R Z5781 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),(R Z6769 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3759,(R Z7413 u30 30),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R Z7445 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5210 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5811 u107 107),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2884 u64 64),Z6806,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4194 u91 91),Z7597,(R u65 Z206 65)⟩,⟨Z1153,(R Z5428 u91 91),Z1153,Z1153⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R u57 Z3012 57),(R Z6961 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4546 u103 103),(R Z7739 u30 30),(R u65 Z430 65)⟩,⟨(R u90 Z1336 90),(R (R Z5542 u106 106) u107 107),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3327,Z7109,Z3327,Z3327⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4732 u127 127),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z5710 u103 103) u106 106) u112 112),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6650 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,(R Z7286 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7467 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z5247 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5848 u112 112),Z1963,Z1963⟩,⟨Z2904,(R Z6842 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R Z276 u78 78),(R Z4252 u127 127),Z7641,(R Z276 u78 78)⟩,⟨Z1180,(R (R Z5462 u91 91) u103 103),Z1180,Z1180⟩,⟨Z2248,Z6150,Z2248,Z2248⟩,⟨Z3087,Z7004,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z551 4),(R Z4584 u106 106),Z7780,(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),(R Z5568 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2608,Z6434,Z2608,Z2608⟩,⟨Z3386,Z7141,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z771 14),(R Z5096 u91 91),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1744,(R (R Z5736 u103 103) u112 112),Z1744,Z1744⟩,⟨(R u117 Z2744 117),Z6722,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3645,(R Z7333 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,Z7499,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5271 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1998 u47 47),(R Z5867 u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2929 57),(R Z6873 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4365 u91 91) u127 127),Z7662,(R u4 Z335 4)⟩,⟨Z1218,(R (R Z5489 u91 91) u112 112),Z1218,Z1218⟩,⟨(R (R Z2294 u106 106) u112 112),Z6218,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3104,Z7049,Z3104,Z3104⟩⟩,⟨⟨(R u68 Z589 68),(R Z4656 u112 112),(R Z7822 u64 64),(R u68 Z589 68)⟩,⟨Z1479,(R Z5661 u103 103),Z1479,Z1479⟩,⟨Z2659,Z6510,Z2659,Z2659⟩,⟨Z3488,Z7184,Z3488,Z3488⟩⟩,⟨⟨(R Z885 u26 26),(R Z5144 u103 103),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5768 u106 106) u112 112),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2763 53),Z6744,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3712,(R Z7369 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4161 u112 112),(R Z7563 u64 64),(R u68 Z164 68)⟩,⟨Z1119,(R (R Z5297 u112 112) u127 127),Z1119,Z1119⟩,⟨(R (R Z2078 u103 103) u112 112),Z5994,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),(R Z6916 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4420 u127 127),Z7699,(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5507 u91 91) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2365,Z6294,Z2365,Z2365⟩,⟨(R Z3209 u125 125),Z7073,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4690 u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1560 32),(R (R Z5679 u107 107) u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2691,Z6570,Z2691,Z2691⟩,⟨Z3538,Z7229,Z3538,Z3538⟩⟩,⟨⟨Z942,(R Z5172 u112 112),Z942,Z942⟩,⟨(R u68 Z1854 68),(R (R Z5785 u106 106) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z6775,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3764,Z7419,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7449 u30 30),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5220 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R (R Z5815 u107 107) u127 127),Z1937,Z1937⟩,⟨Z2892,(R Z6819 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z213 65),(R Z4210 u103 103),(R Z7604 u64 64),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5445 u91 91) u107 107),Z1158,Z1158⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨(R u121 Z3027 121),Z6973,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4562 u106 106) u112 112),(R (R Z7747 u30 30) u64 64),(R u14 Z453 14)⟩,⟨(R u90 Z1340 90),(R Z5547 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6382,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,Z7120,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z743 79),(R Z5062 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z5716 u103 103) u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),(R Z6670 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3616,Z7296,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R Z7473 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5254,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R (R Z5852 u112 112) u127 127),Z1968,Z1968⟩,⟨Z2908,(R (R Z6847 u30 30) u64 64),Z2908,Z2908⟩⟩,⟨⟨Z281,(R (R Z4330 u91 91) u106 106),(R Z7645 u30 30),Z281⟩,⟨(R u32 Z1184 32),(R (R Z5467 u91 91) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2256,Z6170,Z2256,Z2256⟩,⟨Z3092,(R Z7021 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4595 u107 107) u112 112),(R Z7786 u64 64),(R u4 Z560 4)⟩,⟨(R Z1418 u26 26),Z5574,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2613,(R Z6454 u30 30),Z2613,Z2613⟩,⟨Z3417,(R Z7157 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z778 32),(R Z5105 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1762 u106 106),(R Z5744 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2751 117),Z6732,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3671,(R Z7343 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4122,Z7508,(R u4 Z152 4)⟩,⟨Z1103,(R (R Z5276 u106 106) u127 127),Z1103,Z1103⟩,⟨Z2033,(R Z5871 u127 127),Z2033,Z2033⟩,⟨(R u121 Z2934 121),(R Z6880 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4374,Z7674,(R u4 Z345 4)⟩,⟨(R Z1230 u96 96),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7056,Z3158,Z3158⟩⟩,⟨⟨Z599,(R Z4667 u112 112),Z7838,Z599⟩,⟨(R Z1498 u125 125),(R Z5666 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2665,(R Z6530 u64 64),Z2665,Z2665⟩,⟨Z3495,(R Z7192 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u90 Z892 90),(R Z5151 u106 106),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1825 4),(R (R Z5772 u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),Z6749,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3721,(R Z7391 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4166,Z7574,(R u68 Z168 68)⟩,⟨Z1123,(R Z5306 u127 127),Z1123,Z1123⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u121 Z2974 121),Z6923,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,Z4496,Z7707,Z387⟩,⟨(R u90 Z1317 90),(R Z5523 u107 107),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u109 Z2382 109),(R Z6310 u30 30),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7077,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z665 14),Z4702,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1568,(R Z5690 u112 112),Z1568,Z1568⟩,⟨Z2697,Z6594,Z2697,Z2697⟩,⟨Z3548,Z7243,Z3548,Z3548⟩⟩,⟨⟨(R Z967 u91 91),(R Z5176 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5796 u107 107) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),Z6782,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3780,Z7425,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z7455,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5225 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,(R Z5840 u112 112),Z1948,Z1948⟩,⟨Z2896,Z6825,Z2896,Z2896⟩⟩,⟨⟨Z225,Z4234,Z7623,Z225⟩,⟨Z1163,(R Z5452 u91 91),Z1163,Z1163⟩,⟨Z2198,Z6118,Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R Z6981 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,(R Z4567 u106 106),(R Z7755 u30 30),Z493⟩,⟨Z1349,(R (R Z5552 u107 107) u112 112),Z1349,Z1349⟩,⟨Z2580,Z6402,Z2580,Z2580⟩,⟨Z3355,(R Z7129 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5070,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1706,(R (R Z5721 u103 103) u107 107),Z1706,Z1706⟩,⟨(R u53 Z2734 53),(R Z6685 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3632,Z7302,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R Z7478 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5259 u103 103) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z5858,Z1972,Z1972⟩,⟨(R u57 Z2914 57),Z6852,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,(R (R Z4344 u91 91) u112 112),(R Z7650 u30 30),Z304⟩,⟨(R u32 Z1196 32),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2266,Z6186,Z2266,Z2266⟩,⟨Z3096,Z7027,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z566 4),(R Z4611 u107 107),(R Z7796 u64 64),(R u4 Z566 4)⟩,⟨Z1447,(R Z5583 u127 127),Z1447,Z1447⟩,⟨Z2639,Z6474,Z2639,Z2639⟩,⟨Z3425,(R Z7166 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R Z5128 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5749 u103 103) u127 127),Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z6736,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3684,(R Z7356 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,Z7518,(R u4 Z156 4)⟩,⟨Z1108,(R Z5282 u107 107),Z1108,Z1108⟩,⟨Z2047,Z5962,Z2047,Z2047⟩,⟨(R u121 Z2942 121),Z6888,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4400,Z7683,(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),(R Z5499 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6254 u30 30),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7063,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4671 u112 112) u127 127),(R Z7851 u64 64),(R u79 Z639 79)⟩,⟨Z1535,(R Z5670 u106 106),Z1535,Z1535⟩,⟨Z2670,(R Z6542 u30 30),Z2670,Z2670⟩,⟨Z3501,Z7198,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z908 90),(R Z5155 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1833 4),(R Z5776 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),Z6764,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3730,Z7402,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4175,Z7581,(R u68 Z172 68)⟩,⟨Z1127,(R Z5311 u127 127),Z1127,Z1127⟩,⟨(R Z2105 u45 45),Z6030,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z6936 u30 30),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4510 u127 127),(R Z7726 u64 64),(R u1 Z402 1)⟩,⟨(R u90 Z1326 90),(R Z5531 u127 127),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2469,Z6326,Z2469,Z2469⟩,⟨(R (R Z3312 u96 96) u127 127),Z7083,(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4708 u127 127),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u32 Z1611 32),(R Z5701 u127 127),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2709,Z6610,Z2709,Z2709⟩,⟨Z3581,(R Z7253 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z973 4),Z5183,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R Z5800 u107 107) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2845 117),Z6786,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3789,(R Z7433 u64 64),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7440,(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5191 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5807 u107 107),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2881 u64 64),(R Z6792 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4184,(R Z7588 u30 30),(R u1 Z180 1)⟩,⟨Z1137,(R (R Z5422 u91 91) u107 107),Z1137,Z1137⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R u57 Z3003 57),Z6944,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4532 u103 103),(R Z7735 u30 30),(R u65 Z424 65)⟩,⟨(R u90 Z1332 90),(R Z5538 u103 103),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6350,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3317,Z7103,Z3317,Z3317⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4722,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5706 u127 127),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2716,Z6634,Z2716,Z2716⟩,⟨Z3593,(R Z7264 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,Z7462,(R u65 Z31 65)⟩,⟨Z1023,Z5232,Z1023,Z1023⟩,⟨Z1957,(R Z5845 u112 112),Z1957,Z1957⟩,⟨Z2901,Z6835,Z2901,Z2901⟩⟩,⟨⟨Z264,Z4246,Z7637,Z264⟩,⟨Z1177,(R (R Z5459 u91 91) u103 103),Z1177,Z1177⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨Z3084,(R Z6997 u30 30),Z3084,Z3084⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4578 u106 106),(R (R Z7765 u30 30) u64 64),(R (R Z543 u91 91) u107 107)⟩,⟨Z1366,(R (R Z5558 u107 107) u127 127),Z1366,Z1366⟩,⟨Z2600,Z6422,Z2600,Z2600⟩,⟨Z3382,(R (R Z7136 u30 30) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5092 u91 91) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1736,(R (R Z5733 u103 103) u112 112),Z1736,Z1736⟩,⟨(R u117 Z2740 117),Z6716,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3641,Z7323,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R Z7485 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z5267 u103 103) u127 127),Z1076,Z1076⟩,⟨Z1981,Z5864,Z1981,Z1981⟩,⟨(R u57 Z2921 57),Z6865,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4358 u91 91),Z7655,(R u79 Z321 79)⟩,⟨Z1211,(R (R Z5479 u91 91) u107 107),Z1211,Z1211⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),Z6206,(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,⟨Z3101,Z7042,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z583 68),(R Z4650 u112 112),(R Z7811 u64 64),(R u68 Z583 68)⟩,⟨(R Z1472 u30 30),(R (R Z5654 u103 103) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2649,Z6498,Z2649,Z2649⟩,⟨Z3452,Z7175,Z3452,Z3452⟩⟩,⟨⟨Z864,(R (R Z5138 u103 103) u106 106),Z864,Z864⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5757 u106 106) u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2760 53),Z6741,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3707,Z7364,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4151 u106 106),Z7537,(R u68 Z161 68)⟩,⟨Z1116,(R Z5294 u112 112),Z1116,Z1116⟩,⟨Z2068,Z5982,Z2068,Z2068⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4416,(R Z7692 u30 30),(R u68 Z367 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5504 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2362,Z6278,Z2362,Z2362⟩,⟨(R Z3205 u125 125),Z7070,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u14 Z653 14),Z4682,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1555 32),(R Z5676 u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2684,(R Z6554 u30 30),Z2684,Z2684⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩,⟨⟨Z938,(R Z5162 u107 107),Z938,Z938⟩,⟨(R u68 Z1848 68),(R (R Z5782 u106 106) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),Z6770,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3760,Z7414,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7446 u30 30),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R (R Z5213 u91 91) u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5812 u107 107),Z1924,Z1924⟩,⟨(R Z2885 u64 64),Z6809,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4196 u91 91),Z7599,(R u65 Z207 65)⟩,⟨Z1155,(R Z5429 u91 91),Z1155,Z1155⟩,⟨Z2154,Z6078,Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z6967,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4552 u103 103) u127 127),(R (R Z7740 u30 30) u64 64),(R u65 Z431 65)⟩,⟨(R u90 Z1337 90),(R (R Z5544 u106 106) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6366,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,Z7114,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z739 79),(R Z5058 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1659,(R (R Z5713 u103 103) u106 106),Z1659,Z1659⟩,⟨(R u53 Z2722 53),Z6654,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,Z7288,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z7468,Z35⟩,⟨(R u53 Z1041 53),(R Z5248 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1964,(R (R Z5849 u112 112) u127 127),Z1964,Z1964⟩,⟨Z2905,(R Z6843 u30 30),Z2905,Z2905⟩⟩,⟨⟨Z277,(R Z4314 u91 91),(R Z7642 u64 64),Z277⟩,⟨Z1181,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1181,Z1181⟩,⟨Z2249,Z6154,Z2249,Z2249⟩,⟨Z3088,Z7005,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4586 u106 106) u127 127),(R Z7781 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R Z5569 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2609,Z6442,Z2609,Z2609⟩,⟨Z3390,(R Z7144 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z5100 u91 91),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1750,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1750,Z1750⟩,⟨(R u117 Z2745 117),Z6725,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3647,Z7334,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R Z7502 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5273 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2001 u47 47),(R Z5868 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),Z6874,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4366 u91 91) u127 127),(R Z7666 u64 64),(R u4 Z339 4)⟩,⟨Z1221,(R (R Z5490 u91 91) u112 112),Z1221,Z1221⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6226,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4663 u112 112),Z7825,(R u68 Z590 68)⟩,⟨Z1487,(R (R Z5662 u103 103) u127 127),Z1487,Z1487⟩,⟨Z2660,Z6514,Z2660,Z2660⟩,⟨Z3489,(R Z7187 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z887,(R (R Z5147 u103 103) u127 127),Z887,Z887⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5769 u106 106) u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2780 117),Z6746,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3713,Z7384,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4162 u112 112),Z7567,(R u68 Z165 68)⟩,⟨Z1120,Z5300,Z1120,Z1120⟩,⟨(R (R Z2080 u103 103) u112 112),Z5998,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2952 57),Z6917,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4474 u106 106),Z7700,(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5508 u91 91) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u14 Z2366 14),Z6298,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7074,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4691 u127 127),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1562 32),(R Z5687 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2692,Z6578,Z2692,Z2692⟩,⟨Z3539,(R Z7237 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z956,(R Z5173 u112 112),Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z5786 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z6778 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3775,Z7421,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7451 u30 30),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z5221 u91 91) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,(R (R Z5816 u107 107) u127 127),Z1939,Z1939⟩,⟨Z2893,Z6820,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z214 65),(R Z4214 u106 106),Z7608,(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5447 u91 91) u112 112),Z1160,Z1160⟩,⟨Z2161,Z6106,Z2161,Z2161⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),Z6976,(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4563 u106 106) u112 112),(R Z7750 u30 30),(R Z464 u26 26)⟩,⟨Z1343,(R Z5548 u106 106),Z1343,Z1343⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6386,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z7124,Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z5063 u106 106),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u65 Z1694 65),(R (R (R Z5718 u103 103) u107 107) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),Z6673,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3617,(R Z7297 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,Z7474,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z5256,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨Z2909,Z6848,Z2909,Z2909⟩⟩,⟨⟨Z291,(R (R Z4334 u91 91) u107 107),(R Z7646 u30 30),Z291⟩,⟨Z1186,(R (R Z5469 u91 91) u106 106),Z1186,Z1186⟩,⟨Z2258,Z6174,Z2258,Z2258⟩,⟨Z3093,Z7022,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z561 4),(R Z4600 u107 107),Z7787,(R u4 Z561 4)⟩,⟨(R u90 Z1435 90),(R Z5576 u127 127),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2623,Z6458,Z2623,Z2623⟩,⟨Z3420,Z7159,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5106 u107 107),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1763 u106 106),(R Z5745 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6733,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3675,Z7349,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4123,(R Z7511 u64 64),(R u4 Z153 4)⟩,⟨Z1104,(R (R Z5278 u107 107) u112 112),Z1104,Z1104⟩,⟨Z2038,(R Z5872 u127 127),Z2038,Z2038⟩,⟨(R u121 Z2936 121),(R Z6883 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4382 u106 106),(R Z7677 u64 64),(R u4 Z346 4)⟩,⟨Z1231,(R Z5496 u91 91),Z1231,Z1231⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6242,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R Z3179 u64 64),(R Z7058 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4668 u112 112),(R Z7839 u64 64),(R u14 Z605 14)⟩,⟨(R Z1499 u125 125),(R Z5667 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2666,(R Z6533 u30 30),Z2666,Z2666⟩,⟨Z3496,Z7193,Z3496,Z3496⟩⟩,⟨⟨(R u90 Z895 90),(R Z5152 u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1827 4),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z6751,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3722,(R Z7394 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4170,Z7576,(R u68 Z169 68)⟩,⟨Z1124,Z5308,Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z6014,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6928,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4498,(R Z7711 u64 64),(R u1 Z389 1)⟩,⟨(R u90 Z1320 90),(R Z5525 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6314,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R Z3237 u47 47),Z7078,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u14 Z667 14),Z4704,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1571,(R Z5691 u112 112),Z1571,Z1571⟩,⟨Z2699,(R Z6598 u64 64),Z2699,Z2699⟩,⟨Z3550,(R Z7247 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5177 u112 112) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5797 u107 107) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),(R Z6783 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3782,Z7428,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,Z7456,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5226 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,(R Z5841 u112 112),Z1949,Z1949⟩,⟨Z2897,(R Z6828 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z228,Z4236,Z7628,Z228⟩,⟨Z1164,(R (R Z5453 u91 91) u127 127),Z1164,Z1164⟩,⟨(R Z2210 u47 47),Z6122,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3074 u64 64),Z6988,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z503,(R Z4568 u106 106),(R Z7757 u30 30),Z503⟩,⟨Z1351,(R Z5554 u107 107),Z1351,Z1351⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨Z3357,(R Z7131 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),Z5071,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R (R Z5722 u103 103) u107 107),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z6686 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,Z7303,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,Z7479,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5261 u103 103) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z5859 u127 127),Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z6855 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4346 u91 91),(R (R Z7651 u30 30) u64 64),(R Z306 u15 15)⟩,⟨(R u32 Z1197 32),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2267,Z6190,Z2267,Z2267⟩,⟨Z3097,(R Z7030 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z574 68),(R Z4613 u107 107),Z7803,(R u68 Z574 68)⟩,⟨Z1464,Z5584,Z1464,Z1464⟩,⟨Z2645,Z6478,Z2645,Z2645⟩,⟨Z3427,Z7168,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R Z5129 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5750 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2756 53),Z6737,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3691,(R Z7357 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4136,(R Z7522 u30 30),(R u4 Z157 4)⟩,⟨Z1110,(R Z5283 u107 107),Z1110,Z1110⟩,⟨Z2050,Z5966,Z2050,Z2050⟩,⟨(R u121 Z2943 121),Z6889,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4402,(R Z7684 u64 64),(R u4 Z353 4)⟩,⟨Z1235,(R Z5500 u91 91),Z1235,Z1235⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨(R Z3183 u30 30),Z7064,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z4672 u112 112) u127 127),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u90 Z1544 90),(R (R Z5671 u106 106) u127 127),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2671,(R Z6546 u30 30),Z2671,Z2671⟩,⟨Z3503,(R Z7201 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z913,(R (R Z5156 u106 106) u127 127),Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z5777 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z6766,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3732,Z7407,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4176,Z7582,(R u68 Z173 68)⟩,⟨Z1128,(R Z5312 u127 127),Z1128,Z1128⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6034,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2999,Z6937,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),(R Z4512 u127 127),Z7728,(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),(R (R Z5532 u103 103) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2472,Z6330,Z2472,Z2472⟩,⟨(R (R (R Z3313 u96 96) u112 112) u127 127),Z7087,(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4713,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u32 Z1612 32),Z5702,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2710,Z6614,Z2710,Z2710⟩,⟨Z3585,(R (R Z7256 u30 30) u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z976 4),(R Z5186 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2857 u103 103) u127 127),Z6787,(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,⟨Z3794,(R Z7434 u30 30),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7443 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z5192 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z5809 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2882,Z6798,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z186 1),(R Z4186 u127 127),(R Z7591 u30 30),(R u1 Z186 1)⟩,⟨Z1146,(R (R Z5424 u91 91) u112 112),Z1146,Z1146⟩,⟨Z2147,(R Z6062 u30 30),Z2147,Z2147⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4533 u103 103),(R Z7736 u30 30),(R u65 Z427 65)⟩,⟨(R u90 Z1334 90),(R Z5539 u103 103),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6354,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3319,(R Z7106 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z736 79),(R Z4726 u127 127),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5707 u127 127),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2717,Z6638,Z2717,Z2717⟩,⟨Z3594,Z7268,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7463,(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z5233,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,(R (R Z5846 u112 112) u127 127),Z1959,Z1959⟩,⟨Z2902,(R Z6838 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z270,Z4248,Z7638,Z270⟩,⟨Z1178,(R (R Z5460 u91 91) u103 103),Z1178,Z1178⟩,⟨Z2245,Z6142,Z2245,Z2245⟩,⟨Z3085,(R (R Z7000 u30 30) u64 64),Z3085,Z3085⟩⟩,⟨⟨Z546,(R Z4579 u106 106),(R (R Z7768 u30 30) u64 64),Z546⟩,⟨Z1367,(R Z5566 u112 112),Z1367,Z1367⟩,⟨Z2602,Z6426,Z2602,Z2602⟩,⟨Z3384,Z7139,Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R Z5093 u91 91) u107 107),Z758,Z758⟩,⟨Z1738,(R (R Z5734 u103 103) u112 112),Z1738,Z1738⟩,⟨(R u117 Z2741 117),Z6718,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3642,Z7328,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R Z7488 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z5268 u106 106) u107 107),Z1088,Z1088⟩,⟨Z1984,(R Z5865 u127 127),Z1984,Z1984⟩,⟨(R u57 Z2922 57),Z6869,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4362 u91 91),Z7656,(R Z330 u103 103)⟩,⟨Z1212,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1212,Z1212⟩,⟨(R (R Z2292 u106 106) u107 107),Z6210,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3102,Z7044,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z586 68),(R Z4652 u112 112),(R Z7814 u64 64),(R u68 Z586 68)⟩,⟨Z1475,(R (R Z5656 u103 103) u112 112),Z1475,Z1475⟩,⟨Z2657,Z6502,Z2657,Z2657⟩,⟨Z3456,(R Z7178 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z871,(R (R Z5139 u103 103) u107 107),Z871,Z871⟩,⟨(R Z1814 u103 103),(R (R Z5759 u106 106) u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2761 53),Z6742,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3708,Z7365,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4152 u106 106),(R Z7538 u64 64),(R u68 Z162 68)⟩,⟨Z1117,(R Z5295 u112 112),Z1117,Z1117⟩,⟨Z2072,Z5986,Z2072,Z2072⟩,⟨(R u57 Z2948 57),Z6910,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4417 u127 127),(R Z7693 u30 30),(R u68 Z371 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5505 u91 91) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u14 Z2363 14),Z6286,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3206 u125 125),Z7071,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u14 Z654 14),Z4685,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 Z1557 32),(R Z5677 u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2689,(R Z6562 u30 30),Z2689,Z2689⟩,⟨Z3534,(R Z7226 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z940,(R Z5163 u107 107),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z5783 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),Z6773,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3762,Z7417,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7447 u30 30),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R (R Z5215 u91 91) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R (R Z5813 u107 107) u127 127),Z1928,Z1928⟩,⟨Z2890,Z6814,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z208 65),Z4198,Z7600,(R u65 Z208 65)⟩,⟨Z1156,(R (R Z5430 u91 91) u127 127),Z1156,Z1156⟩,⟨Z2157,Z6094,Z2157,Z2157⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z436,(R (R Z4556 u106 106) u107 107),(R Z7742 u30 30),Z436⟩,⟨(R u90 Z1338 90),(R Z5545 u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R Z7117 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5059,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u1 Z1663 1),(R (R Z5714 u103 103) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),Z6658,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3614,Z7294,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3864,Z7469,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5249 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,(R Z5850 u112 112),Z1965,Z1965⟩,⟨Z2906,(R Z6844 u30 30),Z2906,Z2906⟩⟩,⟨⟨(R Z279 u78 78),(R Z4322 u91 91),(R Z7643 u30 30),(R Z279 u78 78)⟩,⟨Z1182,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1182,Z1182⟩,⟨Z2254,Z6162,Z2254,Z2254⟩,⟨Z3089,(R Z7008 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4588 u106 106) u127 127),Z7782,(R u4 Z555 4)⟩,⟨(R u32 Z1401 32),(R Z5570 u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2610,(R Z6446 u64 64),Z2610,Z2610⟩,⟨Z3412,(R Z7151 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z5101 u91 91) u127 127),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1760 u106 106),(R Z5740 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2747 117),Z6727,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3649,Z7339,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,Z7503,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5274 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R Z6877 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4367 u91 91) u127 127),(R Z7672 u64 64),(R u4 Z340 4)⟩,⟨Z1224,(R (R Z5491 u91 91) u112 112),Z1224,Z1224⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z6230 u64 64),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7053,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4665 u112 112),Z7835,(R u68 Z592 68)⟩,⟨(R Z1495 u125 125),(R (R Z5663 u106 106) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2661,Z6518,Z2661,Z2661⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5148 u106 106) u107 107),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,(R (R Z5770 u106 106) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R Z6747 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3716,(R Z7387 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4163 u112 112),(R Z7568 u30 30),(R u68 Z166 68)⟩,⟨Z1121,(R Z5302 u127 127),Z1121,Z1121⟩,⟨(R (R Z2081 u103 103) u112 112),Z6002,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2954 57),Z6919,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4490,Z7701,(R u68 Z378 68)⟩,⟨(R u90 Z1315 90),(R Z5521 u103 103),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u14 Z2367 14),Z6302,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3233 u64 64),Z7075,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4692 u127 127),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1564,(R Z5688 u112 112),Z1564,Z1564⟩,⟨Z2693,Z6582,Z2693,Z2693⟩,⟨Z3540,(R Z7238 u30 30),Z3540,Z3540⟩⟩,⟨⟨(R Z964 u91 91),(R Z5174 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z5787 u106 106) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),Z6780,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3776,(R Z7422 u64 64),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R (R Z7452 u30 30) u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z5223,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,(R Z5838 u112 112),Z1942,Z1942⟩,⟨Z2894,Z6821,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z218 65),(R Z4220 u107 107),Z7618,(R u65 Z218 65)⟩,⟨Z1161,(R Z5448 u91 91),Z1161,Z1161⟩,⟨Z2162,Z6110,Z2162,Z2162⟩,⟨Z3052,Z6977,Z3052,Z3052⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4564 u106 106) u112 112),(R (R Z7753 u30 30) u64 64),(R u90 Z469 90)⟩,⟨Z1346,(R Z5549 u106 106),Z1346,Z1346⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3352,(R Z7127 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R Z5064 u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1698 65),(R (R Z5719 u103 103) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),Z6674,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3619,Z7298,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,Z7475,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5257 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,Z5854,Z1970,Z1970⟩,⟨Z2910,Z6850,Z2910,Z2910⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4336 u91 91) u107 107),(R Z7647 u30 30),(R Z302 u15 15)⟩,⟨(R u32 Z1191 32),(R (R Z5470 u91 91) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2259,Z6178,Z2259,Z2259⟩,⟨Z3094,Z7023,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z563 4),(R Z4601 u107 107),(R Z7790 u64 64),(R u4 Z563 4)⟩,⟨(R u90 Z1436 90),(R Z5580 u127 127),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2634,Z6462,Z2634,Z2634⟩,⟨Z3422,(R Z7162 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z5108 u112 112),Z811,Z811⟩,⟨(R Z1764 u106 106),(R Z5747 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2753,Z6734,Z2753,Z2753⟩,⟨Z3677,(R Z7352 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4124,Z7513,(R u4 Z154 4)⟩,⟨Z1105,(R Z5279 u107 107),Z1105,Z1105⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R u121 Z2937 121),Z6885,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4396 u112 112),Z7678,(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),(R Z5497 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6246,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7059,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4669 u112 112) u127 127),Z7844,(R u79 Z637 79)⟩,⟨(R u90 Z1531 90),(R Z5668 u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2667,(R Z6534 u30 30),Z2667,Z2667⟩,⟨Z3498,Z7196,Z3498,Z3498⟩⟩,⟨⟨(R u90 Z899 90),(R Z5153 u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1828 4),(R Z5774 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z6755,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3725,(R Z7397 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4172,(R Z7577 u64 64),(R u68 Z170 68)⟩,⟨Z1125,(R Z5309 u127 127),Z1125,Z1125⟩,⟨(R u57 Z2091 57),Z6022,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2977 121),(R Z6931 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4502,(R Z7722 u64 64),(R u1 Z392 1)⟩,⟨(R u90 Z1322 90),Z5528,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2465,Z6318,Z2465,Z2465⟩,⟨Z3301,Z7080,Z3301,Z3301⟩⟩,⟨⟨(R u14 Z670 14),(R Z4705 u127 127),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u79 Z1593 79),(R (R Z5692 u112 112) u127 127),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2703,Z6602,Z2703,Z2703⟩,⟨Z3575,(R Z7248 u30 30),Z3575,Z3575⟩⟩,⟨⟨(R Z969 u91 91),Z5179,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z5798 u107 107) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2833 117),Z6784,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3786,Z7429,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,Z7457,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5228 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1950,(R (R Z5842 u112 112) u127 127),Z1950,Z1950⟩,⟨Z2898,(R Z6829 u30 30),Z2898,Z2898⟩⟩,⟨⟨(R u14 Z242 14),Z4238,(R Z7633 u30 30),(R u14 Z242 14)⟩,⟨Z1165,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1165,Z1165⟩,⟨(R Z2212 u47 47),Z6126,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3075 u64 64),(R Z6991 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4569 u106 106),(R (R Z7758 u30 30) u64 64),(R Z514 u15 15)⟩,⟨Z1358,(R Z5555 u107 107),Z1358,Z1358⟩,⟨Z2582,(R Z6410 u30 30),Z2582,Z2582⟩,⟨Z3359,(R Z7132 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5072 u127 127),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1729,(R (R Z5723 u103 103) u107 107),Z1729,Z1729⟩,⟨(R u53 Z2736 53),Z6694,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R Z7306 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7481,Z88⟩,⟨(R u117 Z1067 117),(R Z5263 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z5860,Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z6856,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4350 u91 91),Z7652,(R Z307 u15 15)⟩,⟨(R u32 Z1200 32),(R (R Z5476 u91 91) u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2268,(R Z6194 u30 30),Z2268,Z2268⟩,⟨Z3098,Z7032,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z577 68),(R Z4614 u107 107),Z7806,(R u68 Z577 68)⟩,⟨(R Z1469 u30 30),(R Z5585 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,⟨Z3428,(R Z7169 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R Z5131 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5751 u103 103) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z6738 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3694,(R Z7358 u30 30),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4142,(R Z7525 u30 30),(R u4 Z158 4)⟩,⟨Z1113,(R (R Z5284 u107 107) u127 127),Z1113,Z1113⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨(R u121 Z2944 121),Z6892,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4406,(R Z7687 u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5501 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2359,Z6266,Z2359,Z2359⟩,⟨(R (R Z3184 u30 30) u64 64),Z7066,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z4674,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5673 u107 107) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2672,(R Z6549 u30 30),Z2672,Z2672⟩,⟨Z3505,Z7211,Z3505,Z3505⟩⟩,⟨⟨Z917,(R (R Z5158 u107 107) u112 112),Z917,Z917⟩,⟨(R u4 Z1836 4),(R (R Z5778 u106 106) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z6767,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3756,(R Z7410 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4178,Z7584,(R u68 Z174 68)⟩,⟨Z1129,(R Z5419 u91 91),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6038,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4516 u103 103) u106 106),(R Z7729 u64 64),(R u65 Z418 65)⟩,⟨(R u90 Z1329 90),(R (R Z5533 u103 103) u107 107),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6334,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u127 127),Z7091,(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u79 Z732 79),Z4714,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1614 32),Z5703,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2713,Z6622,Z2713,Z2713⟩,⟨Z3586,Z7259,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z978 4),Z5188,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1883 53),(R Z5802 u107 107),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2859,Z6788,Z2859,Z2859⟩,⟨Z3799,Z7435,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R Z7444 u30 30),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z5208 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5810 u107 107) u127 127),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R Z2883 u64 64),Z6802,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4188 u127 127),(R (R Z7596 u30 30) u64 64),(R u65 Z202 65)⟩,⟨Z1151,(R Z5427 u91 91),Z1151,Z1151⟩,⟨Z2149,Z6070,Z2149,Z2149⟩,⟨(R u57 Z3011 57),(R Z6958 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4536 u103 103),(R Z7737 u30 30),(R u65 Z428 65)⟩,⟨(R u90 Z1335 90),(R (R Z5541 u103 103) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2480 u64 64),Z6358,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3323,(R Z7108 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z737 79),(R Z4730 u127 127),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5708 u103 103) u106 106) u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2718,Z6646,Z2718,Z2718⟩,⟨Z3595,(R Z7282 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7464,(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z5234 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,(R Z5847 u112 112),Z1961,Z1961⟩,⟨Z2903,(R Z6839 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R Z275 u78 78),(R Z4250 u127 127),Z7639,(R Z275 u78 78)⟩,⟨Z1179,(R (R Z5461 u91 91) u103 103),Z1179,Z1179⟩,⟨Z2247,Z6146,Z2247,Z2247⟩,⟨Z3086,Z7003,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z548 4),(R Z4582 u106 106),(R Z7775 u64 64),(R u4 Z548 4)⟩,⟨Z1394,(R Z5567 u112 112),Z1394,Z1394⟩,⟨Z2607,Z6430,Z2607,Z2607⟩,⟨Z3385,Z7140,Z3385,Z3385⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z5095 u91 91) u112 112),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1739,(R (R Z5735 u103 103) u112 112),Z1739,Z1739⟩,⟨(R u117 Z2742 117),Z6719,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3644,(R Z7331 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,Z7492,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1097 u30 30),(R (R Z5270 u106 106) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1990,Z5866,Z1990,Z1990⟩,⟨(R u57 Z2927 57),Z6870,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z334,(R Z4364 u91 91),(R Z7659 u64 64),Z334⟩,⟨Z1215,(R (R Z5488 u91 91) u112 112),Z1215,Z1215⟩,⟨(R (R Z2293 u107 107) u112 112),Z6214,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3103,Z7048,Z3103,Z3103⟩⟩,⟨⟨(R u68 Z587 68),(R Z4653 u112 112),Z7818,(R u68 Z587 68)⟩,⟨Z1476,(R Z5659 u103 103),Z1476,Z1476⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3458,Z7179,Z3458,Z3458⟩⟩,⟨⟨Z877,(R (R Z5141 u103 103) u112 112),Z877,Z877⟩,⟨(R Z1815 u107 107),(R (R (R Z5760 u106 106) u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2762 53),Z6743,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3710,Z7366,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4154 u107 107),Z7562,(R u68 Z163 68)⟩,⟨Z1118,(R Z5296 u112 112),Z1118,Z1118⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5990 u30 30),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2949 57),Z6913,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4418 u127 127),(R (R Z7696 u30 30) u64 64),(R u68 Z372 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5506 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u14 Z2364 14),(R Z6290 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3207 u125 125),(R Z7072 u30 30),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u14 Z656 14),Z4686,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u32 Z1558 32),(R Z5678 u107 107),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2690,(R (R Z6566 u30 30) u64 64),Z2690,Z2690⟩,⟨Z3536,(R Z7228 u30 30),Z3536,Z3536⟩⟩,⟨⟨Z941,(R (R Z5164 u107 107) u127 127),Z941,Z941⟩,⟨(R u68 Z1853 68),(R Z5784 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),Z6774,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3763,Z7418,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z7448 u30 30),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5219 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,(R Z5814 u107 107),Z1935,Z1935⟩,⟨Z2891,(R Z6817 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z212 65),Z4206,Z7601,(R u65 Z212 65)⟩,⟨Z1157,(R (R Z5444 u91 91) u106 106),Z1157,Z1157⟩,⟨Z2158,(R Z6098 u64 64),Z2158,Z2158⟩,⟨(R u57 Z3015 57),(R Z6972 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z440,(R (R Z4561 u106 106) u112 112),(R Z7744 u30 30),Z440⟩,⟨(R u90 Z1339 90),(R Z5546 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,(R Z7118 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5061,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u65 Z1689 65),(R (R Z5715 u103 103) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,Z7295,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,Z7470,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5251 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R (R Z5851 u112 112) u127 127),Z1966,Z1966⟩,⟨Z2907,(R Z6846 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4326 u91 91) u103 103),(R Z7644 u30 30),(R Z280 u78 78)⟩,⟨Z1183,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1183,Z1183⟩,⟨Z2255,(R Z6166 u64 64),Z2255,Z2255⟩,⟨Z3091,(R Z7015 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4593 u107 107) u112 112),Z7783,(R u4 Z557 4)⟩,⟨(R u32 Z1413 32),(R (R Z5571 u112 112) u127 127),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2611,Z6450,Z2611,Z2611⟩,⟨Z3413,Z7154,Z3413,Z3413⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z5104 u103 103),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1761,(R Z5743 u103 103),Z1761,Z1761⟩,⟨(R u117 Z2748 117),(R Z6730 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3651,(R Z7342 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4121,Z7504,(R u4 Z144 4)⟩,⟨(R Z1102 u30 30),(R Z5275 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2032,(R Z5870 u127 127),Z2032,Z2032⟩,⟨(R u121 Z2933 121),Z6879,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4368 u91 91) u127 127),Z7673,(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R (R Z5492 u91 91) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6234,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7055,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z595,(R Z4666 u112 112),(R Z7836 u64 64),Z595⟩,⟨(R Z1496 u125 125),(R (R Z5665 u106 106) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z5150 u106 106) u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1822 4),(R (R Z5771 u106 106) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z6748,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3719,Z7388,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4164 u112 112),Z7569,(R u68 Z167 68)⟩,⟨Z1122,Z5305,Z1122,Z1122⟩,⟨(R Z2082 u112 112),Z6006,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2973 121),Z6920,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4492,(R Z7704 u64 64),(R u68 Z379 68)⟩,⟨(R u90 Z1316 90),(R Z5522 u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u14 Z2368 14),Z6306,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7076,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4698,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1566,(R Z5689 u112 112),Z1566,Z1566⟩,⟨Z2694,Z6586,Z2694,Z2694⟩,⟨Z3545,Z7242,Z3545,Z3545⟩⟩,⟨⟨Z966,(R Z5175 u112 112),Z966,Z966⟩,⟨(R u68 Z1860 68),(R (R Z5788 u106 106) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),Z6781,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3778,(R Z7424 u30 30),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7454,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z5224 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,(R Z5839 u112 112),Z1945,Z1945⟩,⟨Z2895,Z6823,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z219 65),Z4230,(R Z7622 u64 64),(R u65 Z219 65)⟩,⟨Z1162,(R Z5451 u91 91),Z1162,Z1162⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨Z3072,Z6978,Z3072,Z3072⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4566 u106 106),(R Z7754 u30 30),(R (R Z488 u78 78) u106 106)⟩,⟨Z1347,(R (R Z5550 u106 106) u127 127),Z1347,Z1347⟩,⟨Z2576,(R Z6398 u64 64),Z2576,Z2576⟩,⟨Z3353,(R Z7128 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5066 u112 112),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u65 Z1700 65),(R (R Z5720 u103 103) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z7301,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,Z7477,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5258 u103 103) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R Z5856 u127 127),Z1971,Z1971⟩,⟨Z2911,Z6851,Z2911,Z2911⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4342 u91 91) u112 112),(R Z7648 u30 30),(R Z303 u15 15)⟩,⟨(R u32 Z1193 32),(R (R Z5471 u91 91) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2264,Z6182,Z2264,Z2264⟩,⟨Z3095,(R Z7026 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z564 4),(R Z4604 u107 107),(R Z7793 u64 64),(R u4 Z564 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5582,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2635,Z6470,Z2635,Z2635⟩,⟨Z3424,Z7163,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R Z5114 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5748 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2754 53),Z6735,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3680,(R Z7353 u30 30),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4130 u91 91),Z7514,(R u4 Z155 4)⟩,⟨Z1107,(R Z5281 u107 107),Z1107,Z1107⟩,⟨Z2044,Z5958,Z2044,Z2044⟩,⟨(R u121 Z2938 121),Z6886,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4398,(R Z7681 u64 64),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),(R (R Z5498 u91 91) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6250,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7062,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R (R Z4670 u112 112) u127 127),(R Z7845 u64 64),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u90 Z1533 90),(R Z5669 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2668,(R Z6538 u30 30),Z2668,Z2668⟩,⟨Z3500,Z7197,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z901 90),(R Z5154 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1831 4),(R Z5775 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z6760,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3729,Z7399,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4174,(R Z7578 u30 30),(R u68 Z171 68)⟩,⟨Z1126,Z5310,Z1126,Z1126⟩,⟨(R u57 Z2093 57),(R Z6026 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6934,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,Z7723,(R u1 Z398 1)⟩,⟨(R u90 Z1325 90),Z5530,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2467,Z6322,Z2467,Z2467⟩,⟨(R (R Z3311 u112 112) u127 127),(R Z7081 u64 64),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4706 u127 127),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5697 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2706,Z6606,Z2706,Z2706⟩,⟨Z3577,(R Z7251 u30 30),Z3577,Z3577⟩⟩,⟨⟨Z970,(R Z5182 u127 127),Z970,Z970⟩,⟨Z1865,(R (R Z5799 u107 107) u112 112),Z1865,Z1865⟩,⟨(R u117 Z2836 117),Z6785,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3787,Z7430,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,Z7459,(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z5229,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,(R Z5843 u112 112),Z1952,Z1952⟩,⟨Z2899,Z6830,Z2899,Z2899⟩⟩,⟨⟨(R u14 Z248 14),Z4240,Z7634,(R u14 Z248 14)⟩,⟨Z1173,(R (R (R Z5455 u91 91) u103 103) u107 107),Z1173,Z1173⟩,⟨(R Z2215 u47 47),(R Z6130 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3078 u64 64),(R Z6992 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4572 u106 106),(R Z7759 u30 30),(R Z515 u15 15)⟩,⟨Z1363,(R Z5556 u107 107),Z1363,Z1363⟩,⟨Z2585,Z6414,Z2585,Z2585⟩,⟨Z3373,(R Z7133 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z5088 u91 91),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1734,(R (R (R Z5724 u103 103) u107 107) u127 127),Z1734,Z1734⟩,⟨(R u117 Z2737 117),(R Z6710 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,Z7316,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R Z7482 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5264 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z5861 u127 127),Z1975,Z1975⟩,⟨(R u57 Z2918 57),Z6859,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z310,(R Z4352 u91 91),Z7653,Z310⟩,⟨(R u32 Z1202 32),(R (R Z5477 u91 91) u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),Z6198,(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨Z3099,(R Z7036 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4618 u107 107) u127 127),(R Z7807 u64 64),(R u68 Z580 68)⟩,⟨(R Z1470 u30 30),(R Z5586 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2647,(R Z6490 u64 64),Z2647,Z2647⟩,⟨Z3430,(R Z7172 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),Z5134,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R (R Z5752 u103 103) u127 127),Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z6739,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3696,(R Z7360 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4149 u106 106),(R (R Z7530 u30 30) u64 64),(R u68 Z159 68)⟩,⟨Z1114,(R Z5292 u112 112),Z1114,Z1114⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨(R (R u121 Z2945 121) u125 125),Z6897,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),Z4410,(R Z7688 u30 30),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),(R (R Z5502 u91 91) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2360,Z6270,Z2360,Z2360⟩,⟨Z3199,(R Z7067 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u109 Z644 109),Z4676,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,(R Z5674 u107 107),Z1553,Z1553⟩,⟨Z2677,(R Z6550 u30 30),Z2677,Z2677⟩,⟨Z3527,(R Z7217 u30 30),Z3527,Z3527⟩⟩,⟨⟨Z926,(R Z5159 u107 107),Z926,Z926⟩,⟨(R u4 Z1837 4),(R Z5779 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z6768,Z2806,Z2806⟩,⟨Z3758,Z7411,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z175,Z4181,Z7586,Z175⟩,⟨Z1134,(R (R Z5420 u91 91) u103 103),Z1134,Z1134⟩,⟨Z2138,Z6042,Z2138,Z2138⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4520 u103 103) u107 107),(R Z7733 u30 30),(R u65 Z421 65)⟩,⟨(R u90 Z1330 90),(R (R Z5535 u103 103) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2476 u47 47),Z6342,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u127 127),Z7095,(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u79 Z733 79),Z4715,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1623 32),(R Z5704 u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2714,(R Z6626 u64 64),Z2714,Z2714⟩,⟨Z3589,Z7260,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z980 4),(R Z5189 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),(R Z5804 u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2878,Z6789,Z2878,Z2878⟩,⟨Z3800,Z7438,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37407 ok37407)
