import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s23246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116991671687872519) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 1026919677798596660) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1022439170734014478) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 114359947362336) (lf 2023651) (lf 2023651))) (node (node (lf 1646761) (lf 117656670388310) (lf 1646761) (lf 1646761)) (node (lf 1482805) (lf 112156226453562) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 10738229280) (lf 136904298930329) (lf 136904298930329)) (lf 14020088513050675347516)) (node (node (lf 12147957909) (lf 7527082324569524437036) (lf 12147957909) (lf 12147957909)) (node (lf 12685025441) (lf 9298185946023162839116) (lf 12685025441) (lf 12685025441)) (node (lf 8707908163813707907236) (lf 1022435876628267088) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391803)) (node (node (lf 1269911) (lf 123151745237038) (lf 1269911) (lf 1269911)) (node (lf 5167947789) (lf 1080989262411497562) (lf 5167947789) (lf 5167947789)) (node (lf 1941613) (lf 5903633724897170210836) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1204363) (lf 138547391594550) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1116991672091082804) (lf 11611234467) (lf 11611234467)) (node (lf 1098997070428668052) (lf 1044959918052671508) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852564533) (lf 8560081975002093977638) (lf 7852564533) (lf 7852564533))) (node (node (lf 774698310208405636) (lf 126452897726554) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 1008923970718318650) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690034775) (lf 1022418281623388198) (lf 53332690034775) (lf 53332690034775)) (lf 3178761)) (node (node (lf 3825410069) (lf 1026915279751823404) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045)) (lf 3440975)) (node (node (lf 1843361) (lf 1117010363385823278) (lf 1843361) (lf 1843361)) (node (lf 100949364644900102929465414) (lf 1026943868799320160) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 96766955749396) (lf 15906676941) (lf 15906676941)) (lf 126452897726469))) (node (node (node (lf 1105927) (lf 138547525812282) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 1008919572671742006) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 1044959918186889238) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 127555160834096) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 123154363039840) (lf 3288473613) (lf 3288473613)) (node (lf 16711622825) (lf 1117018059967332410) (lf 16711622825) (lf 16711622825)) (node (lf 6510338137) (lf 1044959919931719728) (lf 6510338137) (lf 6510338137)) (lf 3277079)) (node (node (lf 10403070090) (lf 1135001672419590188) (lf 10403070090) (lf 10403070090)) (node (lf 5436416069) (lf 1117005965742243918) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 90169349013516) (lf 136904835899561) (lf 136904835899561)) (lf 3490139)) (node (node (lf 99517413499043) (lf 1135033558256893998) (lf 99517413499043) (lf 99517413499043)) (node (lf 53331750412365) (lf 9298276032309361573990) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 101165136543766) (lf 16175194319) (lf 16175194319)) (lf 1135001673158066220))) (node (node (node (lf 598033) (lf 963883578881130574) (lf 598033) (lf 598033)) (node (lf 11216124826914660876304) (lf 1026943867054456886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103972048137830297584074776) (lf 15234973722) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 122058944790596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675923) (lf 1135039056419192944) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810925) (lf 9298122895628379537484) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709957996704) (lf 1130517868296405052) (lf 123709957996704) (lf 123709957996704)) (lf 3408175)) (node (node (lf 499745) (lf 98962086723630) (lf 499745) (lf 499745)) (node (lf 1663051) (lf 1026938371241181270) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 6493974567954688507918) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391)) (node (node (lf 92370185240710) (lf 1008905279020417076) (lf 92370185240710) (lf 92370185240710)) (node (lf 132506252353743) (lf 1022439170599796748) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085497268139327664) (lf 103364428267546) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 138547391594542)))) (node (node (node (node (lf 286731) (lf 8925954102) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 98964502954036) (lf 11879653541) (lf 11879653541)) (node (lf 1728659) (lf 1022401787740766228) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 127554087092256) (lf 2056403) (lf 2056403))) (node (node (lf 1812062219) (lf 1026938371710943318) (lf 1812062219) (lf 1812062219)) (node (lf 33538661720085) (lf 1080976068271767610) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825607806998102042) (lf 1022413883442593828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 139105000063164)) (node (node (lf 10256777027746147745798) (lf 9297969755648862617644) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 1035940072937799756) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 16846028880) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 1826971) (lf 138546787074094) (lf 1826971) (lf 1826971)) (node (lf 1062963875027697860) (lf 1080990361923141722) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194605) (lf 6936669407425293664276) (lf 7584194605) (lf 7584194605)) (lf 3441021))) (node (node (node (lf 1597587) (lf 8456159239) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 123151745237046) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106587207) (lf 1022405086409916438) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114357) (lf 8191201136722760400934) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171471) (lf 136347495645191) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 117656200593466) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 1022431475763118118) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 10268893333) (lf 918828888023990316) (lf 10268893333) (lf 10268893333)) (node (lf 127008023060679) (lf 1035941170838716494) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 8191020978444014092300) (lf 66528037642341) (lf 66528037642341)) (lf 3260753)) (node (node (lf 2617548835) (lf 131948912263214) (lf 2617548835) (lf 2617548835)) (node (lf 131405666967751) (lf 9298240000213807661152) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906480301) (lf 107762072190996) (lf 15906480301) (lf 15906480301)) (lf 94566925844524))) (node (node (node (lf 581639) (lf 963882479369502796) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 117653784674358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804116066455) (lf 1022407285701640218) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 114361557975096) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1117018060839911524) (lf 5436219409) (lf 5436219409)) (node (lf 11585104750433446281242) (lf 1135039055815114810) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690018337) (lf 1022420481854636088) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 270363) (lf 1008900882987483180) (lf 270363) (lf 270363)) (node (lf 7047094345) (lf 1080981565830021206) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063144) (lf 101164465455116) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375461)) (node (node (lf 125905692598437) (lf 1135043453861691438) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843434513) (lf 1135039055949430896) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 122055857782806) (lf 62129722695761) (lf 62129722695761)) (lf 9060139054))) (node (node (node (lf 1253511) (lf 1008919575289135182) (lf 1253511) (lf 1253511)) (node (lf 16174686381) (lf 123153758814262) (lf 16174686381) (lf 16174686381)) (node (lf 16711885015) (lf 1022413883174158368) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933496) (lf 127556637229126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 136348368355448) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 1117004865827717196) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 16845865020) (lf 843875) (lf 843875)) (lf 3375413)) (node (node (lf 499725) (lf 1135006070465789998) (lf 499725) (lf 499725)) (node (lf 6107521091) (lf 9150666042126304673878) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 90169483231246) (lf 1941707) (lf 1941707)) (lf 3457393)) (node (node (lf 126455045701766) (lf 98964502691892) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353741) (lf 1022398488803180558) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 6493992592248802672672) (lf 974947) (lf 974947)) (lf 98964972421172)))) (node (node (node (node (lf 1138821) (lf 9060433974) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 8486529193584326639668) (lf 15637815465) (lf 15637815465)) (node (lf 14564352149) (lf 1022418280415428628) (lf 14564352149) (lf 14564352149)) (node (lf 1728691) (lf 6936804524210208047140) (lf 1728691) (lf 1728691))) (node (node (lf 13624254603) (lf 1135024762902249558) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447603) (lf 963883575726948410) (lf 103916265447603) (lf 103916265447603)) (node (lf 8389353549) (lf 1022425978070679588) (lf 8389353549) (lf 8389353549)) (lf 1720444884832141406)) (node (node (lf 14429642899) (lf 94564040228908) (lf 14429642899) (lf 14429642899)) (node (lf 11953832472922519257092) (lf 1117004866230616140) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 16846094424) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 999887088542466190) (lf 1135019264605519918) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1062962225558880396) (lf 1135039055815114842) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501005) (lf 6789122476433113088020) (lf 8389501005) (lf 8389501005)) (lf 3383707))) (node (node (node (lf 106501) (lf 123154228576314) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 112156226453558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1022413882503069718) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 8560118009296671146032) (lf 2007269) (lf 2007269))) (node (node (lf 13892706443) (lf 9060728922) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 131948912263226) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 1044959919260631078) (lf 69825364451407) (lf 69825364451407)) (lf 3260687)) (node (node (lf 10805780629) (lf 9298086849239174463532) (lf 10805780629) (lf 10805780629)) (node (lf 8486430125394151096454) (lf 113258154115150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 6936669403027247153164) (lf 132506789404901) (lf 132506789404901)) (lf 3178841)) (node (node (lf 12013854883) (lf 1026943867054456878) (lf 12013854883) (lf 12013854883)) (node (lf 122609439662223) (lf 9298194966416557129828) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 122055723565076) (lf 7584210991) (lf 7584210991)) (lf 918828890909671468))) (node (node (node (lf 1630343) (lf 1026932874287022156) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1117010363385823286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076770979996205891734) (lf 1022420479841370138) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 8191246184813662093372) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 125353252077668) (lf 10805715085) (lf 10805715085)) (node (lf 1548349) (lf 8265069198701746569292) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 1130517868027969592) (lf 53332287299617) (lf 53332287299617)) (lf 3227941)) (node (node (lf 4093861901) (lf 1035922480751755308) (lf 4093861901) (lf 4093861901)) (node (lf 14564270279) (lf 8412724221582542372950) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 122055186694156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359079)) (node (node (lf 8412490009117514285188) (lf 963869282075590708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101553901283135817486237712) (lf 1022401787203895308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 87971265249306) (lf 132507191877809) (lf 132507191877809)) (lf 117656804573230))) (node (node (node (lf 1253509) (lf 1080977169327194190) (lf 1253509) (lf 1253509)) (node (lf 1080961228892078224) (lf 1117019159478976566) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709622509721) (lf 1022424878290599968) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121530463204868280) (lf 122059750096976) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14161207443) (lf 138547525828732) (lf 14161207443) (lf 14161207443)) (node (lf 1548473) (lf 8486511192379956658252) (lf 1548473) (lf 1548473)) (node (lf 1859747) (lf 15235317828) (lf 1859747) (lf 1859747)) (lf 3424567)) (node (node (lf 14966595739) (lf 123151745204270) (lf 14966595739) (lf 14966595739)) (node (lf 13893198019) (lf 1135024762298269782) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 8191201123528620867598) (lf 1958091) (lf 1958091)) (lf 3539315)) (node (node (lf 3825541159) (lf 918833288486420532) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353681) (lf 1130491476929937422) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 6789194540624220913696) (lf 679987) (lf 679987)) (lf 98964972716084)))) (node (node (node (node (lf 1138823) (lf 126452763508790) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1035926878798266420) (lf 3154485291) (lf 3154485291)) (node (lf 16443285653) (lf 1130517865612050452) (lf 16443285653) (lf 16443285653)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 5167751181) (lf 123154362794074) (lf 5167751181) (lf 5167751181)) (node (lf 101716973625493) (lf 1117005965339246650) (lf 101716973625493) (lf 101716973625493)) (node (lf 794701) (lf 1044959919126413348) (lf 794701) (lf 794701)) (lf 3416479)) (node (node (lf 2214797335) (lf 918828887084318764) (lf 2214797335) (lf 2214797335)) (node (lf 15369609413) (lf 8412679181188222074958) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 15571116136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661)) (node (node (lf 1319065) (lf 113258154016814) (lf 1319065) (lf 1319065)) (node (lf 44535523106831) (lf 138546921832538) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 8191093040436098662420) (lf 16980517101) (lf 16980517101)) (lf 3506559))) (node (node (node (lf 1155205) (lf 126452763508794) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 1135019264605519926) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 1022431474689376278) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 103365904662576) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731791) (lf 1035951068658057312) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 1026943867054456890) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321423) (lf 1022420481317765168) (lf 15101321423) (lf 15101321423)) (lf 3326229)) (node (node (lf 14563942553) (lf 963864886713696300) (lf 14563942553) (lf 14563942553)) (node (lf 4899528773) (lf 1008919574685155406) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 6936696424625011425292) (lf 136904835915977) (lf 136904835915977)) (lf 3342681)) (node (node (lf 88253503491431971867082756) (lf 123153758814254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297806) (lf 9298276031209849946212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 87970996813846) (lf 8523735119) (lf 8523735119)) (lf 1035922481221517356))) (node (node (node (lf 598023) (lf 1117004866700378188) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 125351037190198) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1022435873004388378) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 118759872987196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14027071633) (lf 1135033558861054054) (lf 14027071633) (lf 14027071633)) (node (lf 4094124077) (lf 927853681880711244) (lf 4094124077) (lf 4094124077)) (node (lf 123709622460577) (lf 15235219512) (lf 123709622460577) (lf 123709622460577)) (lf 3309863)) (node (node (lf 4093911061) (lf 1116987274044571692) (lf 4093911061) (lf 4093911061)) (node (lf 15638012101) (lf 1008923972731666518) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 7305586271203111387150) (lf 909387) (lf 909387)) (lf 3260777)) (node (node (lf 1368103) (lf 98964502659124) (lf 1368103) (lf 1368103)) (node (lf 132505178595533) (lf 1022420478901846028) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587504) (lf 7305658335394219212826) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 125353251864622))) (node (node (node (lf 1384593) (lf 113258154016773) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 136347898544182) (lf 3959873587) (lf 3959873587)) (node (lf 15101272217) (lf 1022435873407041568) (lf 15101272217) (lf 15101272217)) (lf 1007707)) (node (node (lf 1220629) (lf 1008900880973807660) (lf 1220629) (lf 1220629)) (node (lf 1515681) (lf 1008918475173527628) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280612) (lf 1022439174492110918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227961)) (node (node (lf 1319055) (lf 112155286781998) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 1117015860944044122) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 114358739402766) (lf 2056395) (lf 2056395)) (lf 3424633)) (node (node (lf 7046766629) (lf 8265105214304626065460) (lf 7046766629) (lf 7046766629)) (node (lf 8855446076609906966672) (lf 1022418280012775438) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 8191201133424225517600) (lf 2007267) (lf 2007267)) (lf 1026919680147488820))))) (node (node (node (node (node (lf 548869) (lf 1135006071070359604) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 1080962874132348980) (lf 11879653543) (lf 11879653543)) (node (lf 6107586627) (lf 1044959917650018318) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 8191327234213792120864) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767374980) (lf 117656804606038) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286629) (lf 1008918473160097850) (lf 33538930286629) (lf 33538930286629)) (node (lf 9150593986187843141784) (lf 15235022880) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 139105000128748)) (node (node (lf 810731505810817156) (lf 810742496966901804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416589985) (lf 1026932873683042380) (lf 12416589985) (lf 12416589985)) (node (lf 9003056068993060733092) (lf 1022439175163199568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955)) (node (node (lf 14966546583) (lf 125351036928046) (lf 14966546583) (lf 14966546583)) (node (lf 114912724082829) (lf 1117018059967332442) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 6789077440436839301140) (lf 7584194661) (lf 7584194661)) (lf 3375485))) (node (node (node (lf 1335435) (lf 138547525812278) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1135006070600597556) (lf 11611234443) (lf 11611234443)) (node (lf 134154513055892) (lf 15234924564) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980582645) (lf 6936804525309719674918) (lf 16980582645) (lf 16980582645))) (node (node (lf 918813498284261508) (lf 131950321729626) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 1026938369496236090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034767) (lf 1022420480646676518) (lf 53332690034767) (lf 53332690034767)) (lf 3227913)) (node (node (lf 3825475609) (lf 1116987273641410604) (lf 3825475609) (lf 3825475609)) (node (lf 98530627489893313900199942) (lf 963883578411368526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 5903624713299868942348) (lf 66528037642343) (lf 66528037642343)) (lf 3457359)) (node (node (lf 15100813465) (lf 1135024762163740718) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644899552838074382) (lf 8855473106447699329120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 101165002326036) (lf 15906676909) (lf 15906676909)) (lf 131950455947269))) (node (node (node (lf 122887) (lf 8926511162) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 1080977167783411766) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804250415255) (lf 15234940950) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 8191201146618365050936) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 1035953267547095140) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 1135032458745249850) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 11811971120) (lf 6510338129) (lf 6510338129)) (lf 3293463)) (node (node (lf 2214813717) (lf 94566456442924) (lf 2214813717) (lf 2214813717)) (node (lf 5973286981) (lf 1135020364251758670) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 6494001588452941152268) (lf 136905372803273) (lf 136905372803273)) (lf 3539291)) (node (node (lf 125905692565667) (lf 126452293746734) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843434573) (lf 1117019159881777254) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 8191201127926667378710) (lf 16040911055) (lf 16040911055)) (lf 94566926499884))) (node (node (node (lf 79791760605869320014184452) (lf 963883579015348302) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 1035951066443415606) (lf 11879686313) (lf 11879686313)) (node (lf 12691900407449987383320) (lf 1022407286104293408) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905641107641) (lf 127556503011396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1812127763) (lf 131950321844336) (lf 1812127763) (lf 1812127763)) (node (lf 8389107765) (lf 1008918473160212556) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976446263456) (lf 1130522266342981692) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457327)) (node (node (lf 4093812749) (lf 1008905279020367918) (lf 4093812749) (lf 4093812749)) (node (lf 5302231115) (lf 8855473100950141190230) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125)) (lf 3375473)) (node (node (lf 1035920284480454790) (lf 1026919677798334516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085573265) (lf 1044959917515800588) (lf 123709085573265) (lf 123709085573265)) (node (lf 974965) (lf 114359544709146) (lf 974965) (lf 974965)) (lf 138547525812270)))) (node (node (node (node (lf 286739) (lf 112159112134710) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 8855446060660679245876) (lf 12416524453) (lf 12416524453)) (node (lf 14430134467) (lf 1022405086275698708) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 7305658340891777351716) (lf 2056371) (lf 2056371))) (node (node (lf 9597722763) (lf 1080981567373705302) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 1117004865827602490) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510305357) (lf 1022418281489170468) (lf 6510305357) (lf 6510305357)) (lf 1139548161054703804)) (node (node (lf 84023517546404981246148614) (lf 810742499382820908) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624729795) (lf 9150666036628746534988) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1022439175700070488) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 1237135) (lf 8456192046) (lf 1237135) (lf 1237135)) (node (lf 936861435992506508) (lf 1135033558256894042) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501029) (lf 8191048004439824875540) (lf 8389501029) (lf 8389501029)) (lf 3473789))) (node (node (node (lf 1597603) (lf 9060728886) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 138546787074102) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587159) (lf 1130491477466808342) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 103365233573926) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961448974183116652550) (lf 138547391594586) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437512781245968695334) (lf 123151745499194) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 69825498701903) (lf 1130517866820010022) (lf 69825498701903) (lf 69825498701903)) (lf 3244301)) (node (node (lf 10805780631) (lf 8265060173910305767468) (lf 10805780631) (lf 10805780631)) (node (lf 118211393151171) (lf 1080977167783510094) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 81373255860236) (lf 66527500738601) (lf 66527500738601)) (lf 3342673)) (node (node (lf 11208532131) (lf 136347495645230) (lf 11208532131) (lf 11208532131)) (node (lf 114912858267791) (lf 1080987064327864416) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 8191291198819703324692) (lf 7584211047) (lf 7584211047)) (lf 810742499852582956))) (node (node (node (lf 1171591) (lf 112159112249420) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1008923970718318646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571270) (lf 1022408385213284378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 122058139484216) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 1117018059967332359) (lf 9731956877) (lf 9731956877)) (node (lf 11585104750433446215706) (lf 1135043453861691450) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510288977) (lf 1022424879901212728) (lf 6510288977) (lf 6510288977)) (lf 3277089)) (node (node (lf 1812111373) (lf 9298185928430976794668) (lf 1812111373) (lf 1812111373)) (node (lf 7047159881) (lf 1117010363385856086) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 8191201122429109239820) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391845)) (node (node (lf 125906229469349) (lf 136347898544174) (lf 125906229469349) (lf 125906229469349)) (node (lf 62128917192781) (lf 1022395190134030348) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 127553416003606) (lf 62129454063665) (lf 62129454063665)) (lf 8925954094))) (node (node (node (lf 1384583) (lf 1026933973664432206) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 1035953265466703926) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384921) (lf 1022418281220735008) (lf 14564384921) (lf 14564384921)) (node (lf 1121531563521802424) (lf 8191327260602071187536) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 136347898544135) (lf 14161191059) (lf 14161191059)) (node (lf 16980091053) (lf 1135019264605634636) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 1022425980218163268) (lf 1876195) (lf 1876195)) (lf 3424565)) (node (node (lf 10805797015) (lf 98964502642734) (lf 10805797015) (lf 10805797015)) (node (lf 13893214411) (lf 9298239994716249522262) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 91268994875406) (lf 1941675) (lf 1941675)) (lf 3482023)) (node (node (lf 1384489) (lf 918833286070501428) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 1022399588314824718) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 6789140497428692369440) (lf 974931) (lf 974931)) (lf 98964972453940)))) (node (node (node (node (lf 1204357) (lf 123154228576310) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 9298185932829023305780) (lf 15637881001) (lf 15637881001)) (node (lf 16443449541) (lf 1022420479438716948) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056518695862450) (lf 101166076067876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403045515) (lf 117656670683222) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740181) (lf 113255738097722) (lf 101716973740181) (lf 101716973740181)) (node (lf 745549) (lf 1022431475628900388) (lf 745549) (lf 745549)) (lf 1720444884832075870)) (node (node (lf 963853893275631750) (lf 1008900880973873196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11953940561512800755716) (lf 1135019264740130892) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 1044959923018727518) (lf 131407143297191) (lf 131407143297191)) (lf 3227973)) (node (node (lf 1318945) (lf 113255738097710) (lf 1318945) (lf 1318945)) (node (lf 1062963875027648652) (lf 131949851967578) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389500973) (lf 6936696429023057936404) (lf 8389500973) (lf 8389500973)) (lf 3408255))) (node (node (node (lf 172037) (lf 123154362794042) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 1008918473160097846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641372183) (lf 1022418280549646358) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 101166881374256) (lf 16443547829) (lf 16443547829))) (node (node (lf 927820697673220230) (lf 1026943869269082208) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279136309) (lf 136347495645242) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364418639) (lf 15235072038) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)) (node (node (lf 12416393365) (lf 963864884297777196) (lf 12416393365) (lf 12416393365)) (node (lf 8486466154191170060422) (lf 8486511193479468286030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 8191048000041778364428) (lf 136904835916005) (lf 136904835916005)) (lf 3211609)) (node (node (lf 8338730055520019054755) (lf 1035951066443415598) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8781650092566125297862) (lf 1035953267077333092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 127553281785876) (lf 8523735143) (lf 8523735143)) (lf 94566926204972))) (node (node (node (lf 139271) (lf 1035940073407561804) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 1135024762163740726) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061472918) (lf 1130506870898262042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 108864268189756) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 125353386295396) (lf 11879456909) (lf 11879456909)) (node (lf 33539064504365) (lf 8855365009061525962828) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738332016672) (lf 1022435875017654328) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309861)) (node (node (lf 221197) (lf 9150666019036560490540) (lf 221197) (lf 221197)) (node (lf 15638012103) (lf 8486511197877514797142) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 127552744914956) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 8412526037914533249156) (lf 98962086740020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 101553901350691461298454544) (lf 1022405085738827788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 90170288537626) (lf 132507057660081) (lf 132507057660081)) (lf 8926216238))) (node (node (node (lf 1384581) (lf 1117005965339246599) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 126452293746742) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 1130511269347491872) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 94561892679724) (lf 12013756563) (lf 12013756563)) (node (lf 1548465) (lf 8855446073854818779212) (lf 1548465) (lf 1548465)) (node (lf 1876069) (lf 16845930564) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 10805764239) (lf 131948911968302) (lf 10805764239) (lf 10805764239)) (node (lf 13893197963) (lf 1026943867054456922) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 103363622961166) (lf 1958059) (lf 1958059)) (lf 3252619)) (node (node (lf 7046766631) (lf 927840485325258804) (lf 7046766631) (lf 7046766631)) (node (lf 8855446076609906966728) (lf 1022407284896333838) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 111830139851395718072385586) (lf 7674638256163890004000) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008905281503756340)))) (node (node (node (node (lf 1204359) (lf 126452897726518) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 9150666023434607001652) (lf 3959791659) (lf 3959791659)) (node (lf 134154915823812) (lf 1022435872601735188) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121131061) (lf 122056797306916) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000834017446539126980612) (lf 125353251864666) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 1135020364117164090) (lf 103915996881045) (lf 103915996881045)) (node (lf 1024097) (lf 15235055652) (lf 1024097) (lf 1024097)) (lf 3482023)) (node (node (lf 3825410071) (lf 963864884029112364) (lf 3825410071) (lf 3825410071)) (node (lf 8412634141899923931268) (lf 8486466157483194499150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 5903597691702104670220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 15100813465) (lf 117653784674350) (lf 15100813465) (lf 15100813465)) (node (lf 52232238784527) (lf 8486529217773582450784) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177933) (lf 8560027921910960783380) (lf 16175177933) (lf 16175177933)) (lf 3539327))) (node (node (node (lf 1220741) (lf 131950321729594) (lf 1220741) (lf 1220741)) (node (lf 103915460059277) (lf 112158642372662) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610110881991) (lf 1130517865746268182) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 107763951239216) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473615) (lf 1135030260326170720) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 1080987063388209210) (lf 12416622761) (lf 12416622761)) (node (lf 14967038159) (lf 1022425978875985968) (lf 14967038159) (lf 14967038159)) (lf 3162391)) (node (node (lf 14564139161) (lf 1008900880974168108) (lf 14564139161) (lf 14564139161)) (node (lf 5436416071) (lf 1035941172449427534) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 8191075021639542636556) (lf 136904835915945) (lf 136904835915945)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 1080989262411497518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 1117018060370149476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 6789194535126662774806) (lf 8523735087) (lf 8523735087)) (lf 1080958477495304236))) (node (node (node (lf 139269) (lf 1117004866834595916) (lf 139269) (lf 139269)) (node (lf 26941189365801) (lf 131948912263222) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882073) (lf 1022439171539320858) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 8560289152679581302844) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14027202705) (lf 1135033558995271782) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860077) (lf 963882476483821644) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958062288) (lf 16845832248) (lf 123709958062288) (lf 123709958062288)) (lf 3375405)) (node (node (lf 270357) (lf 1135001672554086444) (lf 270357) (lf 270357)) (node (lf 14564335817) (lf 8486529212276024311894) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 82472901722126) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 56628540203047) (lf 918833285130829876) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858316945) (lf 1022425976460066828) (lf 114912858316945) (lf 114912858316945)) (node (lf 8892402629997261095088) (lf 8560081968405024210970) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 126452763508782))) (node (node (node (lf 1646737) (lf 113258624172110) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 138546921832502) (lf 12148170915) (lf 12148170915)) (node (lf 16711885001) (lf 1022439171941974048) (lf 16711885001) (lf 16711885001)) (lf 1007675)) (node (node (lf 3556974613) (lf 1135001672419229740) (lf 3556974613) (lf 3556974613)) (node (lf 1450145) (lf 8486529206778466173004) (lf 1450145) (lf 1450145)) (node (lf 107598678076771388835266596) (lf 1044959921408114758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)) (node (node (lf 14966595727) (lf 113254932627502) (lf 14966595727) (lf 14966595727)) (node (lf 5436448837) (lf 1135030259721961562) (lf 5436448837) (lf 5436448837)) (node (lf 2056363) (lf 118756785979406) (lf 2056363) (lf 2056363)) (lf 3449251)) (node (node (lf 3825606697) (lf 9298122882434240004148) (lf 3825606697) (lf 3825606697)) (node (lf 8855446076609906933904) (lf 1022425976594284558) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 103364830920736) (lf 2007251) (lf 2007251)) (lf 1035926879268028468))))) (node (node (node (node (node (lf 155655) (lf 1135006071204577332) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 1116991671688183860) (lf 12416524455) (lf 12416524455)) (node (lf 1761491) (lf 15234875406) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 118757993938976) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 1008923973201428566) (lf 1138699) (lf 1138699)) (node (lf 33538930286613) (lf 1026932871938015290) (lf 33538930286613) (lf 33538930286613)) (node (lf 6376087579) (lf 16845635616) (lf 6376087579) (lf 6376087579)) (lf 1139548161054703804)) (node (node (lf 1237015) (lf 8412526040109193527340) (lf 1237015) (lf 1237015)) (node (lf 103366442483872) (lf 8855473095452583051340) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003074083391570215076) (lf 1044959922079203408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723)) (node (node (lf 1269903) (lf 131948912001070) (lf 1269903) (lf 1269903)) (node (lf 114912724033677) (lf 1135032458745249882) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 82473304375316) (lf 8389533805) (lf 8389533805)) (lf 3391869))) (node (node (node (lf 1597579) (lf 8456159237) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 112155286782006) (lf 94569476931722) (lf 94569476931722)) (node (lf 134154915709076) (lf 16845537300) (lf 134154915709076) (lf 134154915709076)) (node (lf 16712114405) (lf 8560118003799113007142) (lf 16712114405) (lf 16712114405))) (node (node (lf 918828891447050372) (lf 136347495645189) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 1117010363385823290) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701915) (lf 1022424878693253158) (lf 69825498701915) (lf 69825498701915)) (lf 3260681)) (node (node (lf 5972959257) (lf 1135001672419328044) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 1008919572671840334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 6493920523659648335884) (lf 62129454243881) (lf 62129454243881)) (lf 3178833)) (node (node (lf 15100813457) (lf 123151745499182) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300615) (lf 9298194964217533874272) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 8191201126827155750932) (lf 16980484301) (lf 16980484301)) (lf 136348368306183))) (node (node (node (lf 188423) (lf 927853682350473292) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 1135020364117164086) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 16845553686) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 103366441533496) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 1035953267681312868) (lf 3288604689) (lf 3288604689)) (node (lf 1116994424494424216) (lf 1135033558256894010) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510338081) (lf 15235153968) (lf 6510338081) (lf 6510338081)) (lf 3326231)) (node (node (lf 2214813709) (lf 8855446056262632734764) (lf 2214813709) (lf 2214813709)) (node (lf 7047028805) (lf 1008923970718351446) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 6936723446222775697420) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 125906229436579) (lf 1135039055815114798) (lf 125906229436579) (lf 125906229436579)) (node (lf 62127843434569) (lf 1135033558391292006) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436235982) (lf 103364159832086) (lf 131957436235982) (lf 131957436235982)) (lf 98964972404782))) (node (node (node (lf 1106053) (lf 113258623877198) (lf 1106053) (lf 1106053)) (node (lf 132503030833321) (lf 1080987063388209206) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272279) (lf 1022408385615937568) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 114362497499206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 1135043454465704056) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 1026932871938129996) (lf 8389107757) (lf 8389107757)) (node (lf 123709555343520) (lf 1022439173821022268) (lf 123709555343520) (lf 123709555343520)) (lf 3260721)) (node (node (lf 172045) (lf 1026919677798285358) (lf 172045) (lf 172045)) (node (lf 6107537483) (lf 9150621006130030886998) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 87970459942926) (lf 1941731) (lf 1941731)) (lf 3408241)) (node (node (lf 1035920284480454790) (lf 1116991671687921716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132505178595473) (lf 15234859020) (lf 132505178595473) (lf 132505178595473)) (node (lf 958547) (lf 122056126218266) (lf 958547) (lf 958547)) (lf 8926511150)))) (node (node (node (node (lf 548883) (lf 113258757996598) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 9298167918430513791028) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 1130491477332590612) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 91270471270436) (lf 1859795) (lf 1859795))) (node (node (lf 10403029131) (lf 1117010364258517078) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 1135019264605519930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402715) (lf 1022420480512458788) (lf 8389402715) (lf 8389402715)) (lf 14093884496544902529118)) (node (node (lf 10256777044238889312262) (lf 94561892745260) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8338874188302428700867) (lf 1080976069211586636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1044959922616074328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 1826967) (lf 112156226453550) (lf 1826967) (lf 1826967)) (node (lf 8707800064226900869260) (lf 126452293746778) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 84672327663636) (lf 7315693645) (lf 7315693645)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 112159112134714) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 8456192054) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 1022407285433204758) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 114360350015526) (lf 2072821) (lf 2072821))) (node (node (lf 9961593089371192508422) (lf 138547525812314) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11437512781245968695318) (lf 125351037190202) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 52232909938767) (lf 1022435873809694758) (lf 52232909938767) (lf 52232909938767)) (lf 3162383)) (node (node (lf 12416393367) (lf 8412634126500250615852) (lf 12416393367) (lf 12416393367)) (node (lf 127008023109831) (lf 1117005965339344974) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 82472767504396) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 11476967587) (lf 138546787336238) (lf 11476967587) (lf 11476967587)) (node (lf 122609573945487) (lf 9298276029010826690656) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 114359142055956) (lf 8523751535) (lf 8523751535)) (lf 94566925910060))) (node (node (node (lf 1237127) (lf 1008918475643289676) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1035945568885194806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191327264458147414166) (lf 1022413882771505178) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 127555697705016) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456911) (lf 1135032459349426276) (lf 11879456911) (lf 11879456911)) (node (lf 94905178115550791936065562) (lf 138546921832506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288929) (lf 1022425979412856888) (lf 6510288929) (lf 6510288929)) (lf 3178789)) (node (node (lf 4093861909) (lf 1026915281496997932) (lf 4093861909) (lf 4093861909)) (node (lf 13490512069) (lf 1135024762163773526) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 103363488743436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424613)) (node (node (lf 125906229502117) (lf 138546921832494) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192777) (lf 1022398488668962828) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 6936696432321592819738) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 112159112134702))) (node (node (node (lf 1646727) (lf 1026933973798649934) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 1080989262411497526) (lf 16174686377) (lf 16174686377)) (node (lf 123709622509769) (lf 1130504672277626912) (lf 123709622509769) (lf 123709622509769)) (node (lf 9187586568371679461560) (lf 118761215164496) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403111059) (lf 138546921832453) (lf 10403111059) (lf 10403111059)) (node (lf 139100905971885) (lf 112158642487372) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 1022431477776384068) (lf 1892579) (lf 1892579)) (lf 3473717)) (node (node (lf 10805797007) (lf 3892756526) (lf 10805797007) (lf 10805797007)) (node (lf 13758980291) (lf 9298276023513268551766) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 7674638246268285353998) (lf 1958115) (lf 1958115)) (lf 3391859)) (node (node (lf 2751782949) (lf 8855355988668131672116) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579089) (lf 1022401787338113038) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 90170691190816) (lf 974899) (lf 974899)) (lf 918833288956182580)))) (node (node (node (node (lf 1335429) (lf 123154362794038) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1026919679543509044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564237461) (lf 1022425976996937748) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 8191201135623248773156) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 117656804900950) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995733) (lf 1008919572671742010) (lf 103915996995733) (lf 103915996995733)) (node (lf 1024091) (lf 1130517866685792292) (lf 1024091) (lf 1024091)) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 1135001672419295276) (lf 1253401) (lf 1253401)) (node (lf 13758931139) (lf 963883575995449422) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 15235530846) (lf 135805189808295) (lf 135805189808295)) (lf 3260741)) (node (node (lf 6509830169) (lf 1008919572671741998) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 1135043453861691482) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 8191075026037589147668) (lf 7315497005) (lf 7315497005)) (lf 3441023))) (node (node (node (lf 303109) (lf 125353251864634) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 1035940071326974006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 1130506870629826582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 8191201142220318539824) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 1026943869403299936) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 138546787336250) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025162959) (lf 16845684774) (lf 123710025162959) (lf 123710025162959)) (lf 3195157)) (node (node (lf 14563877013) (lf 8265105209906579554348) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489772093574) (lf 8855446074954330406990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803303) (lf 84671790792716) (lf 136905372803303) (lf 136905372803303)) (lf 3227993)) (node (node (lf 1351717) (lf 1080987063388209198) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 9150666049822886068324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 6125012669280108625942) (lf 7449927759) (lf 7449927759)) (lf 1008900883457245228))) (node (node (node (lf 204807) (lf 1035940073541779532) (lf 204807) (lf 204807)) (node (lf 11142328842871013457958) (lf 117656200593462) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9076798001593970114710) (lf 1022425977399590938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 8191291220809935880252) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14026940557) (lf 1080990363332509798) (lf 14026940557) (lf 14026940557)) (node (lf 4094124085) (lf 9150512914241415659596) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 1022439173552586808) (lf 123710025179345) (lf 123710025179345)) (lf 3227943)) (node (node (lf 499739) (lf 1080958477025542188) (lf 499739) (lf 499739)) (node (lf 14027399365) (lf 8855446079352376918102) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 81373390077966) (lf 892971) (lf 892971)) (lf 3424615)) (node (node (lf 8412526040113556504708) (lf 1008905279020384308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901350691461164236816) (lf 1022408384273760268) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 6494001596149522546714) (lf 132506789224625) (lf 132506789224625)) (lf 9060433966))) (node (node (node (lf 1646725) (lf 1135020364721520718) (lf 1646725) (lf 1646725)) (node (lf 3691421747) (lf 1135039055815114806) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 1022425977802244128) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 122060286967896) (lf 1024123) (lf 1024123))) (node (node (lf 14161240211) (lf 918828887084220460) (lf 14161240211) (lf 14161240211)) (node (lf 1548449) (lf 9150593979034708475980) (lf 1548449) (lf 1548449)) (node (lf 57731139018789) (lf 1022431477910601798) (lf 57731139018789) (lf 57731139018789)) (lf 3522871)) (node (node (lf 1319063) (lf 136347495350318) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 1035951066443415642) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 107761669537806) (lf 1859787) (lf 1859787)) (lf 3375481)) (node (node (lf 3288670245) (lf 9298086853637220974644) (lf 3288670245) (lf 3288670245)) (node (lf 8265082710607389065360) (lf 1022408384407977998) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023669) (lf 96767761055776) (lf 2023669) (lf 2023669)) (lf 1026919680013271092)))) (node (node (node (node (lf 1335431) (lf 131950321729590) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1080962875072053300) (lf 3959808043) (lf 3959808043)) (node (lf 118761350267028) (lf 1022439171136667668) (lf 118761350267028) (lf 118761350267028)) (node (lf 8389566565) (lf 127554355527716) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552835723) (lf 125353386082394) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 113258154016826) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1024077) (lf 16845668388) (lf 1024077) (lf 1024077)) (lf 3514795)) (node (node (lf 5972893719) (lf 94564040261676) (lf 5972893719) (lf 5972893719)) (node (lf 1630279) (lf 8855401038958056620110) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6493893502061884063756) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 1319057) (lf 1008923970718318638) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 8855464099248444571744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177901) (lf 90169885884436) (lf 16175177901) (lf 16175177901)) (lf 113258757996549))) (node (node (node (lf 1351813) (lf 136348368306234) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 963883575726948406) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 1022435872735952918) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 114361021104176) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957263) (lf 1135030260460388448) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 1135030259721961530) (lf 12416622745) (lf 12416622745)) (node (lf 123160269340878) (lf 1022431476434206768) (lf 123160269340878) (lf 123160269340878)) (lf 3211543)) (node (node (lf 1269787) (lf 1026915279752085548) (lf 1269787) (lf 1269787)) (node (lf 5973286983) (lf 9298239990318203011150) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803301) (lf 87970325725196) (lf 136905372803301) (lf 136905372803301)) (lf 3440987)) (node (node (lf 88255274414891845003001860) (lf 1135032458745249838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 1135032458879664228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 7674674279463350894614) (lf 7449731119) (lf 7449731119)) (lf 1116987274514333740))) (node (node (node (lf 204817) (lf 1135019265209892940) (lf 204817) (lf 204817)) (node (lf 26941189365777) (lf 138546787336246) (lf 26941189365777) (lf 26941189365777)) (node (lf 12691792317210438467608) (lf 1130525562596212762) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775456473) (lf 122058407919676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7674638256168252850316) (lf 126452763705446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 8486466156383682871372) (lf 8389107771) (lf 8389107771)) (node (lf 1013431976446263456) (lf 1022425979681292348) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440941)) (node (node (lf 4093911053) (lf 98959670804526) (lf 4093911053) (lf 4093911053)) (node (lf 15638077641) (lf 9150611998930776129622) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 6125012664882062114830) (lf 811051) (lf 811051)) (lf 3391851)) (node (node (lf 88858040197222780681601030) (lf 963869282075623476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573321) (lf 1022431474018287628) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919390896) (lf 96767358402586) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131950321729582))) (node (node (node (lf 1384601) (lf 113258154016775) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 927853678659469370) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 1130525562998865952) (lf 16711884953) (lf 16711884953)) (lf 2072827)) (node (node (lf 10182836929063844724740) (lf 94566456082476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685090993) (lf 8855464088253328293964) (lf 12685090993) (lf 12685090993)) (node (lf 9003074085041039229124) (lf 15235334214) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309881)) (node (node (lf 1826977) (lf 117653516009518) (lf 1826977) (lf 1826977)) (node (lf 44535388872717) (lf 123153758814298) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 122055320911886) (lf 1663147) (lf 1663147)) (lf 3473785)) (node (node (lf 7046832169) (lf 963869284760207412) (lf 7046832169) (lf 7046832169)) (node (lf 8855446076609772716176) (lf 1022431474152505358) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 7969930276531855818784) (lf 2007219) (lf 2007219)) (lf 1080962875541815348))))) (node (node (node (node (node (lf 155659) (lf 98964973010996) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1135006070466101300) (lf 15637749927) (lf 15637749927)) (node (lf 1728707) (lf 16845488142) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 122056528871456) (lf 2056419) (lf 2056419))) (node (node (lf 1006739467) (lf 1008923973335646294) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1035940071326974010) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905995) (lf 1022408385884373028) (lf 52232909905995) (lf 52232909905995)) (lf 139105000128700)) (node (node (lf 10256632912558071889926) (lf 8855247897879028072492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4765294659) (lf 9150621000632472748108) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 15235416144) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 14966546575) (lf 136347495383086) (lf 14966546575) (lf 14966546575)) (node (lf 130306155323533) (lf 125352782102618) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 5903651739295679725588) (lf 7584194637) (lf 7584194637)) (lf 3416479))) (node (node (node (lf 1335443) (lf 8926511158) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 6040272950) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1022401787874983958) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 101166210285606) (lf 2040053) (lf 2040053))) (node (node (lf 918828891648401540) (lf 136348368306266) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424645268) (lf 1135024762163740730) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690001999) (lf 1022425978204897318) (lf 53332690001999) (lf 53332690001999)) (lf 3293449)) (node (node (lf 5973155865) (lf 94566456180780) (lf 5973155865) (lf 5973155865)) (node (lf 113812943986883) (lf 1026933971449757774) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500754985) (lf 6936642381429482881036) (lf 66527500754985) (lf 66527500754985)) (lf 3244369)) (node (node (lf 1335331) (lf 125351037190190) (lf 1335331) (lf 1335331)) (node (lf 122609573945543) (lf 1035951068054077536) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484269) (lf 103364025614356) (lf 16980484269) (lf 16980484269)) (lf 138547525812229))) (node (node (node (lf 319495) (lf 927853682484691020) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 113258154016822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609976533143) (lf 1022405086678351898) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 107764488110136) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 1080989263820882020) (lf 5436088337) (lf 5436088337)) (node (lf 11585104750433446281258) (lf 1117024657037197370) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690018385) (lf 16845766704) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 4093911067) (lf 9298167914032467279916) (lf 4093911067) (lf 4093911067)) (node (lf 5973352521) (lf 1026938369496268886) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063176) (lf 96766418878476) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375457)) (node (node (lf 99517413531813) (lf 131949851967534) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192783) (lf 9298276037806919712880) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 114359276273686) (lf 1974385) (lf 1974385)) (lf 8925921326))) (node (node (node (lf 1187975) (lf 113258758094926) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1135030259721961526) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 1130494776672829472) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521933528) (lf 122059079008326) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403094675) (lf 1135043454599921784) (lf 10403094675) (lf 10403094675)) (node (lf 12685058221) (lf 1080976068271882316) (lf 12685058221) (lf 12685058221)) (node (lf 827491) (lf 15235252284) (lf 827491) (lf 827491)) (lf 3309873)) (node (node (lf 499733) (lf 1080962874132037678) (lf 499733) (lf 499733)) (node (lf 6107553867) (lf 9298194958719975735382) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 6125057700878335901710) (lf 2056429) (lf 2056429)) (lf 3441009)) (node (node (lf 126455112851590) (lf 1135006070465839156) (lf 126455112851590) (lf 126455112851590)) (node (lf 123709085556937) (lf 16845471756) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 127553684439066) (lf 958515) (lf 958515)) (lf 9060728878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573238) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1008905281033994292) (lf 12416589993) (lf 12416589993)) (node (lf 14564352197) (lf 1022407285298987028) (lf 14564352197) (lf 14564352197)) (node (lf 1859763) (lf 96768029491236) (lf 1859763) (lf 1859763))) (node (node (lf 11476770955) (lf 1135024762768031830) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 112158642372666) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794715) (lf 1130506871569350692) (lf 794715) (lf 794715)) (lf 1720444884832141422)) (node (node (lf 14429659287) (lf 963864884029079596) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 9298276018015710412876) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 15235481688) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178821)) (node (node (lf 1826959) (lf 1117004865827602478) (lf 1826959) (lf 1826959)) (node (lf 1062963875027697804) (lf 1117024657037197402) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693613) (lf 6493974571253223391252) (lf 7315693613) (lf 7315693613)) (lf 3359103))) (node (node (node (lf 1089541) (lf 9060433978) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 927853678659469366) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775720983) (lf 1022408384944848918) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 122056931524646) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892722831) (lf 8926511194) (lf 13892722831) (lf 13892722831)) (node (lf 11437512780695877238806) (lf 126450683035706) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 1022439172344627238) (lf 69825364451415) (lf 69825364451415)) (lf 3244303)) (node (node (lf 14563877015) (lf 9298077842039919706156) (lf 14563877015) (lf 14563877015)) (node (lf 7896134315035445444742) (lf 1135020364117262414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 5903651734897633214476) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473751)) (node (node (lf 11476983971) (lf 8456454190) (lf 11476983971) (lf 11476983971)) (node (lf 131405666967695) (lf 1135030259856408672) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 118757188632596) (lf 7584211023) (lf 7584211023)) (lf 94566925942828))) (node (node (node (lf 1368199) (lf 1026932874152804428) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1080981565829988406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061571222) (lf 1022418280818081818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 107764756545596) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940559) (lf 1135032459483644004) (lf 14026940559) (lf 14026940559)) (node (lf 11585104749883086422042) (lf 927853679464792140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510223393) (lf 1022431476971077688) (lf 6510223393) (lf 6510223393)) (lf 3195173)) (node (node (lf 221205) (lf 9298194935630231552044) (lf 221205) (lf 221205)) (node (lf 14027399367) (lf 117656200626262) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 114358605185036) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 918833285130797108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101553310987325458780586000) (lf 1022399588180606988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992432) (lf 8191075029336124031002) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 113258623778862))) (node (node (node (lf 1187973) (lf 1080977169192976462) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 125352782102582) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930391) (lf 1022420480244023328) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531562716496056) (lf 8560289163674697580624) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013723795) (lf 138547391611004) (lf 12013723795) (lf 12013723795)) (node (lf 138551150149804) (lf 8412724216084984234060) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779)) (lf 3408183)) (node (node (lf 1319067) (lf 112155286749230) (lf 1319067) (lf 1319067)) (node (lf 13758980235) (lf 1117010363788755030) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 101164599672846) (lf 2056431) (lf 2056431)) (lf 3424627)) (node (node (lf 3288670247) (lf 9150503893848021368884) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353737) (lf 1022405085873045518) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 91270202834976) (lf 811059) (lf 811059)) (lf 927840488210939956)))) (node (node (node (node (lf 1597573) (lf 125353251864630) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9298194940028278063156) (lf 1400875) (lf 1400875)) (node (lf 16443449493) (lf 1022431474555158548) (lf 16443449493) (lf 16443449493)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 7453250302387237781643) (lf 123154228576346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 1026933971449659450) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389402701) (lf 1022439172210409508) (lf 8389402701) (lf 8389402701)) (lf 3195139)) (node (node (lf 1677910037) (lf 94566456148012) (lf 1677910037) (lf 1677910037)) (node (lf 13758963909) (lf 8265105228598277226574) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394310) (lf 16846143582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293509)) (node (node (lf 1297089471455625232) (lf 1135020364117164078) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 52232238784583) (lf 136347898544218) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177957) (lf 87970862596116) (lf 16175177957) (lf 16175177957)) (lf 3473791))) (node (node (node (lf 565253) (lf 125353386082362) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1080976068271767606) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 8560136023695180660784) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 1035951068523839584) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 8456454202) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101321431) (lf 1022418282294476848) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 12416458905) (lf 9298122878036193493036) (lf 12416458905) (lf 12416458905)) (node (lf 1646665) (lf 9298167932724164952142) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 6493974566855176880140) (lf 132506789404841) (lf 132506789404841)) (lf 3277145)) (node (node (lf 55528894341157) (lf 1135030259721961518) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781587041621250719886) (lf 1080989263351119972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 6789122477532624715798) (lf 7449927727) (lf 7449927727)) (lf 1026915281966759980))) (node (node (node (lf 335879) (lf 1080976069681348684) (lf 335879) (lf 335879)) (node (lf 11142328842320922066958) (lf 123151745499190) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1777753) (lf 1022431474957811738) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 114361826410556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879587985) (lf 1117019160351539302) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860085) (lf 9298086866831360507980) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025113761) (lf 1044959920468590648) (lf 123710025113761) (lf 123710025113761)) (lf 3260711)) (node (node (lf 2214764557) (lf 9298276000423524368428) (lf 2214764557) (lf 2214764557)) (node (lf 14564270277) (lf 9298167937122211463254) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 5903633721598635327502) (lf 909411) (lf 909411)) (lf 3457383)) (node (node (lf 8412526040113757855876) (lf 1135006070465806388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 123709085573325) (lf 1022418279878557708) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919587536) (lf 6789149501329412243482) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 123154362794030))) (node (node (node (lf 1253521) (lf 1135020364855738446) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 131949851967542) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1022431475360464928) (lf 16711950553) (lf 16711950553)) (node (lf 1040507) (lf 127558247841886) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 94564040163372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515697) (lf 9298167931624653324364) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280644) (lf 1022435875957178438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577)) (node (node (lf 14966595735) (lf 138546787041326) (lf 14966595735) (lf 14966595735)) (node (lf 5167996997) (lf 1080987063388209242) (lf 5167996997) (lf 5167996997)) (node (lf 1859755) (lf 108861181181966) (lf 1859755) (lf 1859755)) (lf 3408249)) (node (node (lf 3825541157) (lf 963869282344288308) (lf 3825541157) (lf 3825541157)) (node (lf 8855378520966094717072) (lf 1022413881966198798) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056437) (lf 101165807632416) (lf 2056437) (lf 2056437)) (lf 1026919677798285319)))) (node (node (node (node (lf 1597575) (lf 136348368306230) (lf 1597575) (lf 1597575)) (node (lf 3959775243) (lf 9298276004821570879540) (lf 3959775243) (lf 3959775243)) (node (lf 134154915823764) (lf 1130525562193559572) (lf 134154915823764) (lf 134154915823764)) (node (lf 8389566517) (lf 6789194543922755797030) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552868493) (lf 126452763508826) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 117653784674362) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 1022413883576811558) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 2214797333) (lf 1008900880973905964) (lf 2214797333) (lf 2214797333)) (node (lf 56630687899719) (lf 9150548944137946316878) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 5534689831825006821388) (lf 62129454243941) (lf 62129454243941)) (lf 3342663)) (node (node (lf 15100813457) (lf 1080981565829988398) (lf 15100813457) (lf 15100813457)) (node (lf 52232104501263) (lf 9298185957018279116896) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 91269397528596) (lf 16980484325) (lf 16980484325)) (lf 125353386082309))) (node (node (node (lf 1613957) (lf 138547391594554) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 113255738097718) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804250415303) (lf 1022439171270885398) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 122057602613296) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 123154228822112) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 123153758814266) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1022439173015715888) (lf 1843297) (lf 1843297)) (lf 3227927)) (node (node (lf 6107389979) (lf 1116987273641672748) (lf 6107389979) (lf 6107389979)) (node (lf 7047028807) (lf 1080977168723214414) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 8191093036038052151308) (lf 136904835899593) (lf 136904835899593)) (lf 3473755)) (node (node (lf 95119098552483) (lf 125352782102574) (lf 95119098552483) (lf 95119098552483)) (node (lf 1712209) (lf 1080990362862747750) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 8560117995003019984918) (lf 16175194343) (lf 16175194343)) (lf 1135001673023848492))) (node (node (node (lf 335889) (lf 112159112544332) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 8456454198) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 1044959918455324698) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775325369) (lf 127555966140476) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 126452897923174) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 9150548943038434689100) (lf 4094074925) (lf 4094074925)) (node (lf 123709958062240) (lf 1022431477239513148) (lf 123709958062240) (lf 123709958062240)) (lf 3457325)) (node (node (lf 270349) (lf 98959939239982) (lf 270349) (lf 270349)) (node (lf 15638143177) (lf 9298185951520720978006) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 84671925010446) (lf 614443) (lf 614443)) (lf 3457387)) (node (node (lf 88859811084653856798556166) (lf 98962086772788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132505178595529) (lf 1022435872064864268) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367650955440) (lf 8191201130125690634266) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 136348368306222))) (node (node (node (lf 1646745) (lf 113258758389838) (lf 1646745) (lf 1646745)) (node (lf 98968060313746) (lf 963882476215304250) (lf 98968060313746) (lf 98968060313746)) (node (lf 136904298930377) (lf 1044959918857977888) (lf 136904298930377) (lf 136904298930377)) (lf 2072701)) (node (node (lf 12147925139) (lf 810742494819418156) (lf 12147925139) (lf 12147925139)) (node (lf 12685090977) (lf 9150611993433217990732) (lf 12685090977) (lf 12685090977)) (node (lf 9003074085041039229092) (lf 16845946950) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035)) (node (node (lf 10403111055) (lf 6040272942) (lf 10403111055) (lf 10403111055)) (node (lf 5436448781) (lf 1035953265466703962) (lf 5436448781) (lf 5436448781)) (node (lf 9224444023323630321834) (lf 127552879132686) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3187075)) (node (node (lf 7046897705) (lf 1008905279020679220) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 1022435872199081998) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8191291205416773091360) (lf 2056439) (lf 2056439)) (lf 1116991672560844852))))))
set_option maxRecDepth 524288 in
private def p23246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ab42a288cf0cca175429a8653120a12f444e83b1031a0ccc01583091e5e045409a860b05e63b1c49089e3018e336c65a8c9d19e631140f88047006a0d041548ed693c731b45f88c2b18ce303463981f1008602f4154803306823b5a490c60b0bee0a846708cd1187632ac64a8c1905120aa44eb490588e63cba467c13901af035c041489d8af215bc1d9818f076d21de252804b00a2236c1db85b30c8221dc34a87970ed61d5c78f846911211fe62b787f90bb121b616d82d70f551fe62fb85ff05ee19a209dc8370c0e17fc2b785f702761fe429e85d90bae13f433484ff041e036c01f8083003a083c15f8269039d1fe641b856f12421fe410785450bb120de2ff856f0bee150c2eb835b0ccd1fe6490813b10da20dc5098ce904de1fe241bc921027621b42bd856f0bba233c67487f901aa093415f8837113a278a41bc2d712091fe615f87f91d4e20d416b87f48ff320dc16b87f8919f2e1446688cf01060fc41f68b9f09162c02752c0d90105248609d886d0bfe17dc33485450a862482509c8cd119e3cba490cce912420b5450949218ade20dc41a8f431242020a509c60b0ade17dc48282a100760b7446780831e5e24862ee80d90609241616e8a12827721b430585ff0bee04ec29e8ce9058619ac66d8139026a0a8461282851426278c18282db04d2241209dc5ff0bee199c09d8668913b0b84490486d8bfe17dc178866b1e9a21b409c8c8490db3d342fb85ff05e219a42a185450cd63cdc7528c85113a15e42b785dd1a123ce406b80831d76012c67f83b7180e0e644364f4d8bee17fc17886690cd63cdc7528f4d1e9e3d442ff85f70cd611dc24a8b729ea3133c6844f4f8a86151444e4f3f894a2d1a44ec477113a123479f8f44913b22745b983ed092e2b927a6c5f70bfe0bc47a5c47d0cd53d2625e8d16913b227444d80829e8f12bc2588b189e8b22cc45a80829e8720dc41a8f2e9e833a243774f3f87da0fc4577849116e51a9603186a50e6d3cf61a3812509a2118c1ea8f3b8e6a1dcc393426b84d6020a79ccd090af200fc01c838d19e62f9c1be884e8da31dcc36848d391a2234c0414f378bfe15bc2fb853d0bb20bf43344f35819e020a799c13b01053a965c28ea5091e2e7a752cb85119e2334752849316013cc62588b209d4b17fc2bc856f0bee0fa42ee85d7071e08442a180d3010612040d18ea49e5f09bc13680829e5b0b2c7958488884b07d40dc441d883a17ec2124f2b8e121c343a146918cf61a4276fc67d1dbd1cb63bd872c9e53036c0414f278e1a1c22773c76b0ead15862b08ee70e093b8e33d8ee28f1f1e3c37f868f8cee1a3c2f682c69e4b3a843c14f23864233f2774c4e91dd13c8632085b30d193c7e190850a8d0b16643424f1d87b20eda78dc36b07113c661ac80829e2f1b2c78ac6a500c51be63b986f89e2708342a746fd8e8a1bf2785c4651e151a7e34f86da9e23166c2eb47858b5a1a323afc75f0ac11a6634c87849e1f1a7c3c186809e1b0c641c44f0b880a113a784c5fd0c22107a776c457083d1a4e33b86928d23191434849ef880e1024016445388a627bc2d28eec88a7124c502444d88a6180c2264f078b763c1633b86450d1d3c0e1b9837100593c0633b86410b661a3a287c4e90a1d1d6e27685c3065a194428d47418d3e1d6c2b0469d8d3a1d0277fc7870e750db61b7836d00590fe61fc873a9dfb3bac3ca4efb89de13c40164ef98c8612cc3464ef78b4a1a2277ac7850f0e1d92779ce790ec53bc62d68eef8cee1a3a3aec4eb0c56167c27f46e19dba1e3a12bc4e90ac21d7434c86e10ea61e4c12b850f073e1a52776ceef143d1a6e27487010e0a1a6434d86e10ea61d7c12b8eed0a1d3bbe24a8a049ddb0e742b04eeb8ef61d5273ece7d0ac13ba6190850e8e5f1d5c3b5872e9db31a5476c82549dcf1dac3af4e9b9d361a52772c13f1d393b8e13c82c69dc3087413c82ce8d1b19dc3464edf8c5a1a0a76ec7910f053b6e3b586e29db31b8c3b587969daf0adc03186fb0d4b1d843524ed586120cc2153c03d040206ac0e9429d853a17f415340eb809e080c0f040a1807208fc05040e981d603a43094ed3869e0ea41fb4ed1807604cc0414ecf8a220d4c75f451389da144c2bf430b80a20c2c1b5832e9d9b31d419d8c769d970d341a783889d93170c1b5857e9d8f15340e9866105413afe0278ebe9d8b013c10280829d87039c0814ec181ce04cc0814ebf83ca00ac1994ebd869e0e9c1fd4ebb80a20d4c0414eb9858a14cc0e94eb79c12172c7004eb584863ac2759ceb1014616a41244eb180720282367c7810d9d3abe100804f03560792756c04f0406079a755c3e701053aa633e859f0c561a12753c2c10586020a752c4e50cd6199c06a82c105863a8e1ae80829d431e4437f4e9f8cee09e432282cf1d161a3a1fcc6990f250fce1f9807b07f10cae195802c9d0f16547434e9d8cee16ec10e86931d373a2c1654e998cfa169c31682eb0d093a5e27584fc9d2b0afc15047479cf21d1a749c6230d0f19f43434e91839a3a3e27583190a093a3630f859305c21a02745c7931d131e1c3804e87813208d2742c277058d3a0e2478b888d1719f43454e818d5a1dfc3924e7f8cee16ec10c868f0ac21e4c73ec7870eb939ee30b85910d0139e63c8878e8a93129c1b183210741151e2a380810a91) (q (ReplayFast.packedGroup 6 0x1cc032839d0a6a00540f187e111b200f441088bb83b6383236ec74d0ef61b72139c39d0a6a23643f085b70a3a00fc27e88cd09ce00ec01e8b01100618a415f829d0546208416882e704e619240ed87bf107e143410c867b11752c061ce853511b216dc28e803f09fa23342738039007a06dc3df82690496094410b82d1107e19ec13b88210c92076c4ebc50d1177063416348759db61c1241bc77b07fe2c02408c1b719190e761ce803d19360e7401f84fd119a33c427a8d188ff307b465847c98b820f842eb4755807200f42ec85730495095e10c858f036e095a1cec62707391a562df8518873b23bc1ce88750b82175c1f083d910ba22ec24588aa873b0e7425584b31176223c327846f0ccd0e762dc839d104219141348694873b00fc27e88cd00ca005403987bf073a236432685bf03c214621cec58f00220e54032806f01661f8400a80730a0e078c1ce882100ea005c1ca80650a0e0cc432082190b7219dc01c803d03b6095c76c8229045635121cec6410b1e1f8410c85b90cee0b4441081db0d363b8c41f42578c8216e433b81db1ace382c1ce825689fb13ac27e4695807200f412882d105ce200c1258677042e20fc34a82770f263a2416346ad8eaa1dec39044fd8c4a14f427e41158d5a04523bfc2bf05451cd6234844a8d5b00ec01f86090bee108a351c76b0e9d19ce23b842087a7010c3bf86ad01590ec62d9850a82771dcc3518062822b275c2fb85ff106e1fe42a2856f0f92177409d81150762204429a851d09e619cc30586070af6171c3298d09190a031c1e9866504de020c239812f026a30940198c1f19fe0cec615826903ae1cd475681b2985718742c584e705460a840da82d109f21a043a6877b0f11307e6128033018e0ccc015830919e60d0439acc45008a336c09181e3196a0aa40f88ed687a734242fb85ff1022321406386531a220d1c09284d107a61c9c3b9873508c52f9e096808293af0e5409d87f9022a1f241d8856f0bba20dc2ff85f704de3cbc753866b08e612044eb4811919e035c33547318e621aee3bf86ba901b120404140d7826e035a1d8c56f0a6a14742738579009601441db83b10cca20345f388108edb1e1c3b685f297cf342467f8399180d2046304804d00a217fc22888631a2210c467f480d809a31121d8c579009615bc02883b7009a17fc2fb866b0762311440682a919b520360278cb48763115c4158811103620342d984b117ce11bc407840106420ec25f3c48d10291f461cc843110c51f263fc883717ce17fc2fb87c90cd617547538d11198e18242ff804d0096013c0288c45180e32d467f845104a610c43e846b58f021ad25f3c0d501b22f9a485c90b05ae249a5f3cc8502be2f9a3e4c7c907e20f9423489d68f9319942ea85450f912c8e219839f10c51f2623e80830096013c0268cdb198e31146038cb50552094c3e44a1381c204224ebc4bd1a2e1c0638084a393ae128425184a51645275e4eb8b39095a2d624ebc4af09622c5a380c70116fa241659284b316891c063778b4f094e2cc2377c4a909562c5208ac7f90a6a151428e813b106e15bc08a85dd0dde17fc2fb866b0ce61c0443b89d7120a033c0418473027204d45098c1f098a321260fcbaf18332dec2578b569427284c1d68d169427033c05984bd0126317463e8143183d275e43b84e7139a26b44db89c1094a16cc32086950f2e1dac3ab846908fa268c0418f1f07ca265a482c5ff0bee19ac339870103ce32d46038253198d227619983bc90ef1204402c3f101051c0627388ad11e2236c23b85b30c821f8c41188bd03b6129444e850c8ddf1fe4332856f022a177429a85450a3a04ec27988370af60afc16186ef0e023a9c00e81d305e20922380c56f0bba15ec06a82f104991bbe27981d70dde21043e089d710091bbe27981d709ce19cc30485ff01060fc41f283ed120a0cd450986ef020a30643808a2310ee285a60cc94f10ee256a509ca130e0225044ad84b112611c064eb87009427288c50384b113e9241630485ff14260414377849f08962412377c2b10ce6306438089d71446285c32086ee93af0b4c0db82f1191d1c064f381b719391bd6320864914f51bbe4eb821b0ce630ac15686ef0dea1e1c38687010f360b1c1698a230b661a52615ca5d14ce122c51c49d784ee09e44eb4c19924a253c48a895b0c8a09e42d98695055a1e54378c77b0de1284e30485ff142530363108bf18ef62c063b785f2942711444828f4893c71dcc39a49218efe1ab2482c72f17322d0c2568b708e5f1cbc7988b4c8e5f12bc2598b2e822b045439748778c8216cc2288877089d227677e869490ef127c18e86951dfa142a397c5ff0bee0bdc335418d9dce1c1208ac7f90baa14d42a2851d0276139c41b85790ade115c08a8b9911e22f1423b8baf031a127c234847d16e212f40418401019a0edc4e6831d0b6e0ec632384350e5e142a0c6cb990af215bc68b84a309422d0c5b883b3077211cc0668eba822b11dc3fc85d50a8a20dc2bc856f031a2dec4568115093e12ac2548b2f169a0ee423980cd010506363fc8535106e06345d2887708e62d5c25786410b662af412c867304d2251c4db821b07623b6243bc8bd1e5d0ec60ed8a66831b1fe42ea85350a3a04ec27388370ce615e42b7887708fa3cba08ac7f9106e345c29a813b09e6) (ReplayFast.packedGroup 6 0x3ae61eb8eb386d63ab62d08f0c9d3711dc3374e8d8c8e1e5c3ca8ee70e5a0ec421a851d08ae19ba742c5a10c62152618c8e9687830f042a44cdb8b4a1a0a655c62b0b3e1a0a0ebc20903ad31ce311866884cf08442a5426384ce098c04146d98d421b641304a138c461a0a44ec4590cad21de10e82ce8e431c843968434876b15c41da479186120cca374c6210dd11e1e33d8f2c8f03082c75c477b89d622721b9c01906e51de61f788768ee700e47594771818e3cf23b5c6471e3d15262da85488ed313a465544398c0610e22b0c1590ac11d8633d8c728ebf011450943b189d20ec23acc59d19b5035e10780d6884b00d421242cb8cf60b2a27bc4e709ed142e274850a837700d40dd41bd806a06f20dcc03503710c4601b8310813700c404d410b808a042a084c04502110436022810c820f011408340fd806603f2055c043015502b602180ac83bf011c0ef41dd808e0772189c03706250c96024832486470124191450d89d214323a5c7870e951d463c887508e2b1d8438a46d78ec21b5a3a6c7610eb11b963b086e48d631d8435847298ec21ca238ec7610e391c4e3b987128dab1dcc36a46bf8ee61afa3a2c76b0ebd1ce63b587688e571dec3bc46eb8ef61baa38cc77b0e991c2e38587188e3f1c2c39c47118e161caa373c70b0e3d1b663a286e68da71d1436c46a98e8a1b4a007c781001d1a9e3c087108be71dc42f940638d52018a350c6a700c51a5e3508062801f1a5c007470d8b7619dc09f821d1d351c26384870d1cf71e6c346473b8f261e1c39d8488858f19ec16342cf8cf60b3a164c67b05910b3633d82cc9c1b19d473d44898cf2122227cc4e709f113ee27384fa8e9f18a43a747db87b21f6a3b7c59b0edd323e2cd8c8e822b19f408a46858cfa1a12050c0d30141382e0288ed49b9b19f477b4d678b723be26a2c03b1d81345e1038ece9a2300ec76141e1809e07820f2c04f03c907a602781e886670144199433180a20cc2197c051065d0cd6028833483cf013c0f341d1807a0742052c0390149028e01c80a2836713c40d9430d89de0c32081c03b020502ce02580b28a3713b428d4113809a044a053c039014d13fe27584fe8a0713ac281451989da146228bc4ed0a2d073e01e81ce83af00f40eb41d3807a074a0eac03d03a90c6e01f831a917719d4746450189d61402282c4eb0a091a2633e86888d0719f434144fd8cea22ea116c59709f908a611682291a8134261b5838e99ff184c07b8cb48817102c206802c99a337ec72b84d11cb132d62bb8575012e3bea655c5b30a1931b62fc86010ccd275e2c781b7046122ee33c867717312276278857703a6092a429c6271e952116320864316cd20e6327844f0bf619aa406c64f0c4e11a433546738b7616cc4e04373804a0dcc44e46718c4e19ca337c66f0bea19c2058c3730162025a405c47f10191f6e2e0836b07711dfe0ad815f1a511dbe2e083d90bb91d5e313847b0ccd1d562e083e50bb90f7e2e0854307be175a37fc2bf05391b8e09f88ae80cb019434dc6290e9e184434d437789d20dda34dc03b007e108a1bbc5b70c92342212bc7b90f5a1ea43d784e90b6e19240ed821d13ad078e30e821d192901960f18cff0cea00fc27e8065002a01cc40581e10d2a095c3e287f50fd61fec273858b043a09e416381db0c9216dc382869b0ed61b8c3f7425780ca01cc00a81e319fe202c0f086950cea00fc27e83770b26095c3ec88351186086463984e903b619242db87050d361dac43586e38dc61d5c2e082551956143212bc1e319fe202c1bb82750c3e0194039801503c21a5433a803b007e139c12b87cb0fb6086c16386490e061dec3b78cd084af078c67f880b06ee06dc27380150022164c30f806500e6078434a867500de00e400b803d007e01d410c875518e61bfc3c887490db632d427d82350ae217041c080b306620e44429884504ae217a3aac1b70d2a00f445d883886ef0194039801503c21a5433a803f09fa0ddc3ec88350f6e230c639826909d2076c32485b70e0a1d543b5851d0eae14321bbc039007a00fc1bb87a904d2092c2be849d18d90dde01c803d06ee1dfc134824b042e204c2dd858b0c3e1e3c4184d0983b61432418c49b106133fe01c803d05a2336c43687eb19e70b843d74cdb84d2094264ac5bb0f1f19d43c748d182423b5a409c03b007e325234fc69f0dfd1dfe30f8675007e13f43d487af0f6e31cc2c5877e887317ec21c866a90171274405881286ef00fc27e88d10f8609a43aa8c3b0a3a0ddc46e4cd18be60ffc31384229017323c40546e989ce1d2437484f9051614741588668998f18742c586818cea1a0234ac4ed0d2932d627387490db613e41188cab8a3a09642ec46df8ed61b7a64ece171b4e0a1c7224c9588ee1072647c039007e0fa41c94c7d8296311a409c49b102531ce10e8e848d2b14d4326869498db0e443e64c679876076412c825498bb06dc70b4c458b820f842ee4c3b8a6a30ae2df85d88f1f1a0476e878e8e471dac3914c1f895e1a32580c5611a72052c6e645618286055c69843778b16139c30f8675007200fc42185610fca087413b82c706c21bfc3c8874909ee0ddc1c8885e8eff3c3c37f456190861f9410e8277058e16dc2b0474f807600f43bf46ed84fe184a1cec67b043a0b1a139c28b0e9e1dac37641e384e6))) (q (ReplayFast.packedGroup 6 0x12c44544053809235dc002863500aa11040298d65089235bc0ce832880ab011c6b58c05180e01246bb8635000a0a440d8844100fa04ac0f280531ac900160238d6b009235dc0028445025a04bc75f8d6f1af6144432a8d7e800b0a040028055088a040435c8d550e661ad407e4445888a18d40238d6b009235dc6038c050f491ae602a8059025604bc6b28d7b1f42118a149c4450c6a0a040238d6b009235dc0028055180e301432982931aaa03f435c871f13c6345c3d2812d025e19ba4f1c0491aee015402c84270882117c6bd429381ca04a4089863505220a4c4064445888a01246bb8351069a01fc31a8421080a1024089444580fe18d40248d77180e301407289e31ade0a4c22249e3809235dc1a8808100fe01ec31a83289197195427a88ca8e2b1c5439b47f7850e13d43fb47a5822600a40778515066511260238d6b009235dc6038c05052206c40f2816b2052357c7e582ff052635cc0a68d548653011c6b580491aee301c602832903ca009c0d884458522044a194cd7b008e35ac0248d77009a301c60285110a2a40a46bf80ef0caa044c3d2832901050a4622284490c25014e0248d77180a301c22484450c26109c6bd8fa1008e35ac28890291afe014c32a8d6f1f960a441498d7302b23552029c05300aa016423089e3205f1b240cb4ebf80fe01f475f502d840a0792815c0e50252044a814c5110a2a199a7d0c0471ad601246bb84d1099235e46be834f1f42111c014802b022601f40f05027825204b46aa82871add40960d581ce99b718b466d502381a63ac2810c1310205407e28d8f2d0a2d4076282820d1d2d406e2d4824ea03304d46884fd78c323f5a80bcd4b1c2a08ac71a45d381a20e3a2e8c5d30ba215fa80ac5df060619ba809cea7010615143374f5b88d23d6a808c4ed0ca23dee2028f7aa01f1664344500d8dc21a32805c5991dbd178679785df8bc2158c2ef50098b360fa42eb476b89d21daa803c6230d091d463a88782a00b1e2c39c85cca00711947ff5001865a19442254fff8342137a60fc643183d3ff61df851d0b993fee29486569d9313b47644ff98c4e336a7fbcf270f363bba747c6311d1d3f567ea86569feb3bbc2ad82c69fe719647f8c72b0ecd11c62cc86828337066c23884e287c71d0436d419f833e0f8a7f7c41b083a180c2048ed90cd5101e30184070cce3fb61ac831a9fd716b42c383cb0b993fa610d82c69fcf16947b34fe5863208b27f1c62d0d0d3f861eb81a11fbf12e42704f1b87ae3c6a748c5a91d2114fe29f8cc705ba3c3e24a897e91e71e5c3ca86a30e5613e432c81b51e1d14fe29f82e505c60b744af898311e618d40e685a30a0a0c6424e89789fa3181414f453f893616143408495093a14fa4b0cfd10f2d1f5618c85a10a0a0a6c211453f8c2a185c30f8961134e263418c85a10a0a00f40e289a50faa26ac23b841b083a1024080836d0a7d3f760e685a304913f6e3a587649f2f3e5c3ca4fd9880a120a7ebc52909ed3f563a587768a7f16841c483911d2e03542a0853f01053f4e28f84f69fa31ce42e74fcf8c3e0b5c3404fcd8632108a7acc5a31eb13e0677985cc8cc73a0c5d1465f8a8a019404143938cc21974309430b86660cbc1858f8081e304b4331865f022603be07880ef0c250e2e1c9856907153f2e096820505893f2635d81069f8f009c01181408dcf18cc28246c58dce1b121ddc30706210ed61da83ba9f8b134473a4fc380fa120a7e0c0db07f93efe03b84829f7b03541fd400b820e002c0ee4fbb8bea180c20f4fb98ac615c41c74fb78272120a5b2c51f16c93ed62e58e769f67020403c83fa87a702241e94f6b8b4e3daa7d8c383070e15fa7d7c1f7006a011408d8f149f5b120c313864d0c25104e20784130c253eae1d580b281e703cc7d4c08d02813e9e07986129f4b08040f04fa38882044a7d0c3a7088e0cba7cfc08d01451a3e73c8ea10d1d3e762f485ef1f373bbc7ccce8b058d102e04780d501450cae2058f8b089604441954f19807e3c62006cf1500c61b04373810b001a0c8a7cbc72b0cb13e5625484af16e537ce05d80b91be53e4e04480ac9f23031c05e8d609f1f0d1c6824f8d99ee32b42848d0c9f17102c2274f898c823c0477e83b08f230d343c84f878e561e520dcc1a903713cfe11e81d096a32d8479f8b509f0b00fc01c838c9f0703440534f818b8615fa7bfc5bb0d193df60fc8f14928b282c5ce81b712893dee31a86129ef3169c7bbc2eb0d153dd62e18651065a145a7b9c1b70c4213e27b8c55f059d3dbe2f6868c9edb0b5c3b04f6b8c5e1a2a7b4c63b17e13d9e31782e90d153d9623b86669ec73c0c2bf4ec78c663b1a7b0c51d06ed3d7e045802c9ebb19343144f5b8c9e18a631482bf0cd53d660e684fe9eaf147428c4e918c623a4274ac6291d293d5613c82c89ea708140f34f51839a3d3e2d185049e9b09dc1664f4b826e020a2a4c5330a913d2629986669e870afc3344f3d804609fa79cc4570cad1b8637086809e6f11fc29c86669e63101420d4f2d840e0782385c3110e16018a78fc72b0a3a195a787c2b1053d3b062cf8ec09e1b189c23d866a87c70f8c2714ef9834a3a9a77bc2130a953b7630c85210cb13b6609981028dd306dc37445498b42152276ac0e902053b3e1eb84e09d8f073414f4ec38632106a760c62b1d2d) (q (ReplayFast.packedGroup 6 0x4747ac41b983da06e260dc12518350a9e01c82a68f4b16743d2419b896e066a0cfc4b9033d3cde3268f369dbb18ec76e5039827240e21b7c36f20ad40c626c90308ef715943bd4fd78b063f5a3b5c5b50ed53cfe1048f3e9be702f46f94f9181923e422a4c6250a911da632087688ebf045c3af43b18c820ec2770c67b1dc13e860458fa0800b010c0024d75819635d27a8c6331ea104562b381149c170d347054ff79fee3b8a7a0c27d1e81420e3708f04a1033a84163507f8aa615547cd4f33841e3cca83ec0d5014d41ee3188502a0f30d3c1d38334a0ef195415b400d801a000c00086c1021541d6022811d027513fe31284fea0e717042ed90718ad20ee2837c4c707360f3a836c1ff024e04ea835c1270caa118a834c0d320b5419e74083ce9f8315cc2be83bc8dcb17547e08e8f0aa11b2e2b185730491098613086e50d95419606780b281b7084406d4fa581b20ff2128c0d504a13d0613d802c9d4b06ac7d2412b82563a92157c279055e3d0416347158e2a0c42831c5fb0c0619aa21cc44d0c9e10e4225506189de13b4306860108963f4e1a783309f7f01ec7df47478b063f4a269c7850e8e134a82fc2d505914176068905b811a3ac278cc59b0422175478c8388a0b3185c8065057813a088c04b4fa7843a3a7a230cf150e6e118207ac0f51f4d415632a845e9d1f16847474fb19f62028a829c01b002604d41ad8082a0a30d44041504f811202b25cecb9d0cc509461c280a2848f091c2b58250a09b1b1419247158e2a1172825c3530665412606880a2a08f034475850458426020a821c6fd0d85410629e85970bb140fe04580cb014540f61838433064540ee1068ebaa0730d6c26c8482a06f004c00d8082a06b004400c8082a0670cec1cb83cea0630d6c06c83f481d3040c31380e8a05f193c32683328e170124183870aa05303d40a05027852e3512812c08f012215fa7e5c201204902b61cc80ac9f47094c0554fa181963ac27bec40508a91c6e19c830706460c44353871a9eef185c3404f6b85da3daa3e4c5970f913d662188108813708ac04d4ebf80fa01fc288854e808f011c751c6a10dfa0ad26bfc035023a01141a58f7c9a43009405941bd83da06a40de4cef880a11a4313842080071c7478a800306451126062844899db0fec1fa859b0721036e06d8ea28ac300dc1a18f14828f158469081471a4d33262d385f91eed32662188c408e971d2c3a942a79af60a9a608cc0f191633241448c1097fb02e45fe4c138b9631da583c51f160d0d066768cef068234123fccd7f0ff232620dcc28903712da601e8039049d2d9606480bb17f92d7627584ed16d22d945ae4c0f9d7e304c1418c0e9d7f0a141438c8c9aff07e40f98c8699db0d241a28cec82b335fc0ac8147181135fe609814318a12f7605f80c717b935ee00c806701450a6614c84469aeb022c0594c9f993e33040f78cb0993f07f40f98c9e88770d4421d4d6f8baa3bda6b5c14918b5306e08c811f187a014c60d4d69823a10bc398c1090e6211726afc0b71e29356e39b846280a704a4029444789d613c42234ba3973a2e6c2948ba2973b14842918b9c98e313d46384d1782320422665c049008a30da610c0a3180f00840814aa18c02183427684ef08a2113c1d3833093c73464482cd0f0caa3362475ce8b0ec1232e05783b890e7133c2668d00900313ac278820d03a51dee037807901aa036c3bd443b89da13bc21d833289a3343c68384d119051fde1aa831a8f4b099410985d88e9b0aa4614432980760ca2399cc9918420a1c66b46b986aa03541c283fc8d6b1e4c74482c88a5f13ac276806d00d6152a209cc7f0292056c2098c5f184201a46884515991613d466544f389e62f4c0a4815b17a240645e644f382be054c0b28c472032302a209c1490825112609d902e888f082c0e944458946241220cccf91a1610c461f441398be056c0af8c2117c60ca607382a7811a3bea148c4eb09da04be03f807d0a9504b62d686391ddd03c63198f5880b312bc2528aa080af2a7c2548aaa800b01140028d5a80ab1a9422e4005980e301402480471aee35ac02a85110a2a04bc00286670cd211040784005980a301c0238d6b009235dc02a8515025e03bc002812d1af5001614884f3000a011c6b58fcb1ade301460380491aee015428a812f01de14446bf850700b2015c32a852f0e9a1cdc4f186b902250a4600280471ad63f2c6b78c05180e01246bb80550a2a04bc07785111afe0a9c6b482911af619544009027050e040c6aa4293836209fa148c0471ad6301460380491aee015428a812f01de04b2097c0491aee011c6b580550a2235fc28a8005180e30142fe86270c623f2c1538d6f1ad204bc6bd8413082e35d43fb8d5480ab011c6b580491aee301c602805503ca009c0d8829305223afc0894293809235dc0238d6b00aa0794013812d1af63abc6b480050c4e18c47e58d6f025e35fc1a9854c825f18c431388cb0caa35d44008419050e3552096c12f1f4501560238d6b1d5e35a40248d77010201f402a8d7b08820ccc014811280ab011c6b582051ade081c6bf807d000a115c32a866f10020a1c6aa805381ca040a002c0471ad601246bb8c07180a18d40028291036207a40248d77000a011c6b584411af6111c6be82930a220cb46bf8053040a35bc32a887311d6) (ReplayFast.packedGroup 6 0x433c16c90090ab23a7c6748969134610ac87446598c7e09e416c8f9a83773d5482b8b7b0c7e3d5432c86730f263a242cb81a91282155c16a8a07039a3a440dd46599eaa06a438387931d122e1445588ad0342250430c855704d20b541828a070f4a0af487286588ce719cc77750578e0e407e3c98e89219d1c1e7aa863f217626b2339d0e90e0e19ca41bc72b106d40462b88390a013186413c82b3036e3fa416990d50e0520de2738619106e285a800c61b20d53fee2498aee9fbf124c5794f5583523f8a50bcfd713ea0c3c22b841a93eb18647fd499187c23f7a497c59b07d20d7c1ab909b2011241e026810f10091f2608080828d23124c4c845f39282124c49745579eaa3b8c09f821d13590b262ce81bb84d2091c36582490816421a0d4c2d105921ad42ab87c9035243cc25289070d2106a616882790c7e0b242f9872b0de21bac7cd82b30c3641ac146828b055a0aac32d81f308b206a4361875e835306a40dd494f9c1611423e4c2d105921ad431f82791f36155c82b8f270f361a4425289ac885719cc80f827b20210b262ab82d10c7e1ad416482d104f23e6c4db42c985a21ad4215855713ea43cc09f855708560b4435a87c913ea43cc31f82791f360b2479385590f361a44780849f134610142329001142e0b9c4a750f3940e0b9c4a049f585a2415c793879b0d22127c10d8ff70f921ad431f82791f36155c4fa84af1346101423290010ce527d616886b50c7e09e47cd855713591f26168863f0d6a10ac2ab89f505a21f242dc8eef120f1e4c7448f5521e6241a4fac2d10d6a155c10d90e91fed1f264fa82e712611c1e29887c88ab33c9c3cd87070d3a1004257868d0ab21222879c2d105ce43ca776c44f0ca2382a483c13f140d1b4e2028465089a113c2fa86511c16108235ac63f0c2e4362215c61b08551aa6291876a83bf101480041bb8da61aa40ef8edd0375155e16882eb05d2155c30d86b48aaf0ba417582d104f218fc2f9872b0dd6155c1ff862d0d6a0acc776828c8d6b09e466d900b21ee240c483813f0d6a04b287bc21b1fee16b44f6849314053bb632d80f91dd910ae168863f04f2155c2f9872b0de21bac159906b051a196c15680e1022e0d2c2158730a1eb0cb422a4f118b823c42877c21b21dd43ce7aa9057027e2502878c5b909621a32874c5bb21d1436613c907f0d02436486d50ef8b5a3fda876c5690ae21762875c07900ee0b12874c5b9132d439e0d08304a1cb147440285de88db12dc0cd84e308da3cba32cc2790c7e26b485d8f9b0f2a0b6439589410cb209a41588304a1c70fa427050e19aea06427d3c5bb1f4d437e328844e8763148c1d850dd85be086412f8232a11f087416c809904be0b1c34f908ea1b741fc37050d98f06156c7508ee28c5f0ba43178686a1af16742ec47158b5a1c5286ac6eb05153e162cd803f007234bc7c250d38b5a16e459a50d1807e00e41c850cf85b2415a866c21b1fed1e9610586cb0f49432e0ed87030de20aaa788c3d91e210636770818d06ed3f562948fd51fad42a68548376a19318e43c243f987f2307a863c2690edd431627685471a311b762c1825f1ee61b744eb5049811a41227cdc5bb043a3e6a861c25f12c11d267508748a15b0d9c85650c18ae6093264ac2db0436164c64a4b9b8a522e6a85fce790db50a9601e803b0549407e19686510b86407a287c1db0a1d42f62e083d90bb5155e33b8556a17716ec7774ff58b5a161437045f38e063fd22abc5570be62fc47938ff58f2a3fd22abc55d0aad42e61a9844c8f0f04fc3c3508d87b242327c2c075007e00e40378ced1f0934262cd83d91a1134be1ec836b0719058e0b18d2ea16f00fc01e8504835706ac12550b589d216d41b387449ed313a47b44461869611822f7c55d0bde0b1a859c94d0a3e2542858c64d0a2d42be1b18744a15b16f43a246d7809e014428d41dd83ba1b5c360450d8b56148c31d850ca157148c31d86588ddb00a401586ec9fb73f6c2e64f579db61ce412a85cf03b23d5a854c51d01e106ce13d82210365093e2b4857d049d429e01e8039048d42961ab84dca1470f5c68442338132165411950a186ce12225e0c5291781427e06980a6a13b158c84dc5710711426606a905aa12f147c5e250958a462eca849c095011a0e3a5b7cb97168212b45b7509181320f8a74bd01d0a9e3a5a847c589046542361b5859b0fb63e841c7508b9a9a3784844c08d0149421e134859d0bb91bce0ed82ab04aa3b6c3794fd18bea3f420e0c51d0b9d06ce0e081b29d570fac75550858b0614a435187391fae0dec2e64f979f2e04b24b0c5ad0b0604b42948960a10708644eb458d8b1a139c0db821905be1d0436d8e86a1031e0c2ad908098cf319c34a43e384be08641f182329fe73fcc2e750778a5241be8358f8702591b863708eee900b0fbc402506d9f9e3c947b64fe984ee0b4c7f4506b856618fc32c465f8a86197a7d6c4ed1f590036022800c865712ec19547158b0a420a372c2110dc91c2e1a18714881f0ce438540038092000a203c40f080d1e0601e87809fef19147fb5059824e41da7d1c34720dd3e761a5906c8fab18e482c405981123e8a02bc05900ad18ce31987d48aaf155c7ce505784f23fa2782c5ad1e09413e1a5906a825701340954f59817a413a04dc0c1013502b605e80ac83db)))) (q (q (ReplayFast.packedGroup 6 0x159412681c701aa020a84bc385063509ae27584f1007a082413581d0994b321c27a8ca490230b84408495992b214844a84c7198e2318a5ded09717792b165de81b712b5285627584ed142a147c50c47678b5616bc59d47198ece1c6430685f90c3a2b1427b512980f601e42a5511789da13bc88b4bbb89da2eea859c4eb09da42ca84ac4a1170d2eee5dd85290a3e2f0a5ddc4eb09da42545dd512784120742609cc7f182631a24aac1b712a944960db8c9aa24718342fc912186ae107a868c5211f4542c6335835f04cd42861af854aa1170d6c1fd46dd84321b72838c35d0f1d41ae5108a150a4228622b5c56b0ae61762828d0511ba2054c69e50518292057c69a503ba076365c0af8d2aa077056c81d4f3586b63cd281dc1651a793e662b190709bdb00ec01c803d1b3a35040ab8dec9e3b0b7c40144ff8b4614cc27f4e6d899e133473646ad88d2199a1e0c3c10d5a1daa774c5430a8a020a76ecd79073e3992769ce711cce0e646be4bc78b820144025836b1e392ed62dc906a975b14d485848d185c6447a438c03d207521be43784a9095e2dda437cb55094a2d2235ac04d00a211522bec87110de00b227dc3d707150e961bb8a8686d30da42444345869e3b4c1fb83a50afd0a3e0289050851715f42b590d0846b09dc35a42318f263a243ca86eb0f2e1b7c351858f043609dc1698621036e3d8c7718231051608d414784fb068a07f44684b8f89e207a46574b0b8b6e21d2563c2db0436254e2dd85e28ab3190c2ac4659971e19642498b0a8cb319644a98bad178e286e1758dcc8cb32e3c5638659092a2f1a32cc2d9044e2e3c09f8cdb1616026432c8a1b05d2422a32cccdb1616086c16c8b8f027e09dc16687050dbe3a1c65581b71769156e25784010ab2196416787930ab61a325d6c495171d2de620090a095eb0d3c199464995ea2de228dc6471dd10a4e3248edc81df13b4328832d0b8620dc309851b01de0a4a57acbad09262bd25d6c49519b62eb23c7c4ed09d615322f1c78f0bc6179c7cc45e39dde178c3c7511f8b0a1a0243ac8ab03b621d412a511d841a0742774c5b51dd1436e046802ca10317c42f5870910ed03e60da80f9051d41fe83f90db21021a0288dc635007a00ec15149c586d6271288cc5471cbd3ffe25b8ffe913b18f444e511786a60cc288ac4b709bd444e71d84f51c1d05fe2e1832d106e05fc1de5111825a294a51ec12d1479443e2548aa6a21b28fc0968a92a21739e47834235846a030411851099ce21364703510787d21392882cab5220704b452e4a75959204b453a4a39825a28e2880c5b90b7625ea87fc2d912293e1e31c90c91f0e27d286cc2db21b126460d08990a15b087485650fd8c8a1a3287dc54d0bbd43e6258870ca1ef12e41da4f6f8cee16e41b187450e0a1e5c7b782c6a1eb16b434950e58a3e1daa86ac64521b1432e2d785b1133143167798eee9773148c28f8bb8a15f11dc313866aa1530ecc822c35106652b16187841a955f0d748224a87958a2a1c2498aae958b336c562509b89521e163218784a0d718e4346468585d61a1282fc13901060d441ad83b4958b2b1424a8aae8dab1014234844e8d7f3e1c60f400b8d7e1b540055059847e41a282bc1311a21407e010807702053fc616f82729fbb0c3c07c84229f971554000805497e3166c5f847a58eba3f2c28c426584ca1e927d1c4eb21893e1605e8fa29ee707fc82c4059817601627b8cc8f1f0934be2cd8d2e9ec7163c7b94f558b323d9a479c61911e5011e01a804693830aec4e042738b1e3dcc0db82729e7314845db477f8efe36540b28d3a9dbb09e486588aa96c32d8449c900913f92fc61f485dc8abb1cf43a18bf11e4e15741664e9f8b36175c78c85dc938b0f641d949c1841a0a724decee72151167e2cf90b68d97071c124422384d20b9c7a881cd1fba1b2c3ac822304a2421a298c5310a011a7e34f8e8692d314a44fa8ff10b5e0f1c2e6493185763b42455c279073920de32890f48f9308840f0473186120c6a32cce891dfe1962383c51d01e22e120efc5ad0b9904b613c863f1eaa04b40ef869111563e9a348c48f135910ae3188e850632147479c841a835317047b1412d9eaa04b40d48b7b1eaa04b421581a9938206a22aac11d0e610f261e483a0825b06a44e085550e0e06a409687931d121e5c35187951eaa18fc13c867b027e1ad47d389690c6a20dc3488e91137917ce31a841b083e0c5c3e445558352270438381a9025a1e4c7448eff0f2e1ce435187951eaa18fc13c867b027e433c35a82cf121215542af85f30c6a1f043df85ad106e252c2d083191d0a3a3c78d851d038a24c42e684b1077e12241c483ff06da03fc211470783521c1c4e0c61705ba1c52383cf550c7e09e438389ad115705547cd47079eaa3e9c4d646b5827e417a339c41f084611d418d46599ee212220d4c1df0351155e2c890ae83bf0b7435a41a983523d545c8813f1f4e27120ddc465096e077a0d4c1bb03523d54215c13f1f4e26da0d4c1bb1eaa18fc215865904d2167462290e903523bbc3c98e890ce6155c16a89691d221a420d4c59d04d231147aa81a90c7e439c87482b11dde1e543958673137a3b7434889c107d216fc8434673827e3e9a215c1bb1eaa18fc215901f0ce5196609f8fa711f510ae7aa8659043606a431f89bd027e) (q (ReplayFast.packedGroup 6 0x13bc57a463b89e213bc01c90da8a87084c3329070879b022c05043c18a42147c32c428d8a3a19a2139c5cf1dea447a023c4eb051a29bc13986010bf2150c02386690a3a18ec1e08cc905d2245c4ec874914590f061468543008e09cc30085f90cd220ac2b6856514f60f342ee83c114760fb4429865e878318042fc82730cd215143358827105615b42b285dd0ef229a428e84ed14e620344298a550cbe0f043aa8a46879b13ac1468543008e18ec16886010bf209cc334866b06be194c2768825105229dc2a581eb0eee20441e690af14d10f366628cd91906341c0628123079a3b5a408c4ed14e616ac2758a6f0b1614741df9005198d1dde1468543008e0bd431dc6010bf209cc334866b06be20ac2758a6f0aee183c2b284ed0d160c1453d81390eee18ec2a547778ada15942ee80d90cbd011e2a184eb051a29bc139856d0aee183c2b285f9008e1a2c53d89050bb21774838863b841a092414f891710222762023c4ed051a29cc2758a6f14f214847d182f5051a29e42a1856d0aca171c89885dd0e9a41c40f5820d0c760b442758a6f0c3213b45398521104a20a41398cc519b2326c6598c831a1e0314091877714f6162c663878b0d4613dc1a18047036e1b623bbc4eb112a29ba31dc2d109da0a34539863b09d629bc30c852108ae326c32b87770d32331c53d889599920ba448b81b713b1150e14682f3104e20ac13986010c1e13ac27885f9121619a433588950422150c134826f0106074409a829f18222762485c5f90aca1a2c53d84eb04e6183c2788ce7120a09a4136891703a20b8414f89d8920b13b453984eb14de434453c48958c0213ac27685f9216219a243ac4ed09e2080c0f24447888e31aa3bdc03b09e213bc04980e700590a361468cad139a12544d7474d89da13c48994671985e31042848c36888f1d34632428d851a13b427881e9088e32ca146c67104f213b4275828d05a20e743828f271dce1e341bb8bb3120a15946648f6711290a3630085f904e60a34334866b06be13b427881e90aca1a2c43a90e7060a04e40bc819d02fa1dec0ed894c8ef715b42ba877b17ea32bc01e8871041a329c1de8083073e21fa43ac5f90aca1a2c3008273051a19a4335835f0ce2087427684f103d2183c275825904ce09a4562829f112a16dc0ed88751216321a44ac4eb09da2ecc4a8874914310a362b284ed0bf222540ed828d05e61a2c67382dd17890a36276889503b609cc2b285f9051a1a2c873894d978a126c5d3428d89da22545e184eb03b62ecc33882790aca0b441ce87050e063c9c35186eb0f1a0a344a8874914323d9c482ccc717890a3616884ed09d62ecc30c860d0bf233241738bc51432162c159828d1fba13da44ac4ed09e207a4659477b990e09cc2bb860f09d615942fc8ca304920a7c485467189da13c40f48cb30c0217e4139851d0cd22ef42b2856d0bb209a44a68ac50bae183c27584ed0ef6076c5e18bb311ba2414804835b20d63cbc08082a2888f2a1c0ed898a84e709cc68c82f112aa09cc2b6857709d615942768671137e0bdc2ec8bbd177e29dc15f81db088e321c1248894937f0bdc338856504e615b42ec89c68ce3171c4df8bbb057e285427884eb0582074c2fc856505e21a2c33882f70aee159412490b313860b8465c49c384be42ca4dfc4eb09da270c4e3851f137d2f0e5e18a7903b6272a656c5651dbd32465d0851f1755288e5118cf4943b287463a4bbd977613ac27686591e722efa5dbcbb706960d246804bb79f1e3432511cd050a1232a250ecc650a1231fa3f3c7e71a31255627684f12059237e67584f519211f9e659850919f91dee41588df03b61f9a338c4eb09da2ef2268cd1919e213d464d427389da19c489e866509d6134477b835d04e60bfc27246718ce244f415f88010aee15942fc868b04921dec6734895976e255450e477b89d644fa338c4d1227a13ac2768ef706ba09cc332830309c9134689e86650aca17e4338877b112a0b0c1378a2309a12256300856d0aea1834276804d0096014446f83b708a221fc79188948ce344f42a182730cca13b4278821303ca15b42b285dd188a445c33884ed009a20ac46f87e71542076c44a8cad185e10c46534671a27a13ac277854304e615b45f8831b0aca17741f882130c1a3b44338477b89d613b41ae8d6e89a31a2c32f4273a27a1474158857709d615942fc82bf05ee0bc4400868b049244942688ba114d2283c5d7894904ea1884170827289a344f415f880105f20b0c33284ed09e2084c0f284eb228213446598c9b06ba076c77b89bf0fca1dea8a0c4eb14de44f42bb8565057e0bdc178880113b2092464d81b7122d449627584ed176628648928950a27f242c64d477b92d61f9c0db90130ef623f289ec4ed09d6151c10990710ada159417b85dca27744ec4ad82dd124d44ee16c82e515991d267b187491fd144e681a8eb0a24f0d7c4ac4c7d98fa055c0a28c0892b308443c7494d89d613b44ac894c958b13ac2789126944715b42b282fd0bb9242e4858ac51445242e48582e105b627a289bc4eb09da084c1ac854ca26b2f4c634822b18c544ce10381e498fb31f46054c8b996e322c1158bd6991307dc0fd8c88a26315b42b285d8a25f18042fc866aa25b0b9c182512b86b6183c2fc82a1026a44aa650cca10a123332895c03d0aee) (ReplayFast.packedGroup 6 0x25c705860d008602a401f85f9083e060c03581eb196a037c072832b18b22f4462a8c27067a00c405b811d0d2e1aec0f6432b82a62f920c1c60d0bf2107c2b2857509d613bc18d838f01b2060c27680971c1600fc09580fb01062a84195804f02aa054c5ec8bcf17b62f7c5ea829708622f5c154880e8657010c62c8bd118aa309c19e8031016e05a408e843118a2220c14b829b091e313c62481f700a9060e01f860d09d613bc03f807d00d201dc09c81830635025e2ba856d0152025c0be83bc862f123c40840978aee15d404b803f0c021834307860709da13c42fc80510f2232d4088832b082a33fa042c0a919e215b42ba84ed001a0214705879109760ee2148c3cf07a61c92042c00302fa0212085c10b164a125459b41838be603ea085c49b091e2cba07dc60d0bf20c5c20f8131206e040a056c0ad15ae125456740ad8926127459740858aea33c4006856d01520edc08580d10306021420a8131015a03ec1ba80a30042285408140fb8c1a180422585750ada02a41db80fb19ea33dc1488e811f0903ee07d8d01085a121458a40fb817a3d643598711098640ca056c60d0c02112c2ba856d01520edc62c8c5518ae10b426184db162d02166788183001a042c068804309d613bc043835706360dd41bf8c5518ae302405e84c30676059c1e78c510e4e1c9438886d1124202b4019808500123ac405082270486313462481f5084a03ec031437f829e305c60a80bd09860cec153d0671eb1060e62d8183029e30720c1cc5b19f20034681833b017a15d42b680a9076e042c20a8d0b09960a443598711079e0dd40c14291817a3e4a0c1cd031a16132c26d8a2c8217003468384ed072a382c1cc8cfc813715b4275856509da151c4ac85dc801b13ac2778355212d000e0548cf10ada15d4276800d0136000c0c1808d04a20ee4705810b0c02060c076860d09da33c42b685750152023412883b91c16115406880a320ba3324148837f054e011a1bfcc1d02ce0bd467242a78c8613b46788e0b01c204e422b86010c1a11542ba856d09d61cbc257813b164e219c23b861d1d3e2cb47ea8b2a852315b42ba80a907722c5424a8b208307308c0b28be48277011c300860d09da382c22a84a30dde1112094cc1d02ca2f82085ca191a060e6467c40fd9a0e34542638d0e81c31064070842d085e30da070ccf7086630f2001c09b001a02a4678856d0aea31ec60580e1077231dc05e839b09da382c63a8c0b01c231dc63d816502ce130c5e98c6f20b203f40768c29086642942768e0b1d9a31d4605860d0bf2107c2328477000503b602680ec81fb18043068a4710d21154076c0ed0c75038627584ef06aa0c6c1c2816517a5026e0b88c82800713b458d84eb1632038408b84ef06360dd458f80030a421adc3608c7f01fa042c89b82b318d5000e63b84eb09da1ca400183d103d6153460940878c1a17e420f400d815233c401f86010ada15d4275856509de17e420a80e7073e0034043817118f231dc04d8efb0652424c5e9831b02d20dfc1ac834d18de31fc1db8c75204e0e64635866d0caa2b5204dcc7718f202a42b68575009a01444e18c29076e1f4463a4087801a039c20a8043015215b42ba84eb09da13bc6858d030772132c1a380bd1c1633e41cc808706360a9c1ac8be11a2600c41bf8169079e339439390271f3a3352043c0e70aca424c0a0400d882a010c27584ed09de0d5418d8375070a003470581291a162f8463d8cf90062021c05b816902620cf46728d11204e0a6c66a8c97024e07dc09d86ab01360c0465f412986ea04a426b8c828253010c27584f102e231e45e98c75010e02dc0b4833d18de409c6358127030601f4094810103a630a4631912f08623ebc3c7873720aa31fa0c1c171204e31ac093833d006234440c1829b1852318c21881f71f5e04ec39b86ab08be026c329865518d21b9463f400d89d613bc1aa831b070a1054054839507b216ac1d384bb02e218042fc8c7917a631d405b816918de409c635800d02520a446148c7f0cda10c432a8b5c801b409c6358127067a13b42788d1103060a6c6148c63086207dc00682a903d231922d5c4150c0215b42ba860d09da31ec1de816b089e1e421cfc0e71f5233c420a84eb0aca13b42778a3b06aa0c6c3a690a307d2382c24f9061077e13ac2b284ed0bf21a0c023872f092a0e7c5958b29164e160c2d5851f0e3217321cfc39f19f91d3624f841509da1d3470590610ef60e7c67b84c1148d1d361aa84eb09de0c6c24f8415008602a401f86010ada15d430685770aca13b41de83db00a21e44213844f0252014c04181eb02d631e45e984c1006202dc0b48c6f204e0a6c635812700aa0d2c63f80db0e9a31a4125913518ca094c47c477b893e039c8308a4709821dec8108c78948f1114023477b8aca126c247877a9477127c2ba8cf1015215b4275856509da13bc1dc838f1c160c6c03f8d1114322852516cad109262c9250cc39b073e33d250aca15159e12743178b2e942b159424984951dbe2b5a4e1c6010c1a013402884509143228445c848d11b526fe0258f5e92ab35fc6ad494d826a242e1ad8482920b13ac2768ba2912b039477d482b892a123c2498af6905313ac276848f092a2e945cf851f1751209624c849b15d520465a2849b16991dee7b38b2e8ef3012c3bd477789da))) (q (ReplayFast.packedGroup 6 0x18342fc841a810f0d3c550400d80c202d400180bf017200340438bdd1796025c43a8be317aa07745ed83070a12031c5e780ed17a2038c07b83250d8a345a07bc1dd17b6000c1878575086610c45f08bdf075a13541ad8cec81db000c0ee8bdb060e1de40c38bcd17c210cc826875e818f02fc04380b903162f2a043c00d018e021c13383cd009621d466f8ca901da04940c580f6824b13c42758f3f19260ca460b81b9044e41a207bc0c7010e003400184f109d63cfc64981bd09ea3414133804b0072022c77d80b50c1a183c07b82110072180430684ed09de078c0c7904b1d7604d422740ed818e021c006826710ea32a4025803901163bec06f83cd00ba1b340768c391f920aa417b8cce81db00e4076812502b106f600682f7010e031c006826710ea32a41e68cdf09e213ac79f8c9300ba017c30784ed0bf2333c14f8283142206f436786f7056a076c4b240878172021c60241dd87560392043c0870bf2000c187804b06521834211418380060c3c46f85091949041632282790ab5021e04580b5010e02ca072c4ed09de3f4a043c087001a025c072818b1881039604380e50316309a072c4f1001a13ac79f8097010e0eb41d580e510ea062c00184eb09da30b433884f501fb12145bf40e5831630fa04bc35d012d021e006808b009600e477d80df10ea017403080b5000602cc1ca83ad075603946578ca7060e10cc043810881cb1834307810501ee037c006805d016a039468b810701c20aa4829820f19aa10cc66640e580c21b0438e81490006316c81e8c548143077408340878d821c74191400d818a3312001c00302b633c400684151845018e19f8f1480ab13ac2788c9f1e7e1fe2006c00302be2f940018cf1001a015406380c504ce32f404580a102c2337a02ac60d0bf2107c0438cf1001a000c2b6857500aa1de4076832900a2270c6bd83b706ea018c601818301ca218a031c05101da0cac5db887301fa0a4403187110e3e0f546808cf5187210c422e4063808213ac15385210a4e1e7c03142a7808213ac27688c50f4214ac031429189d613b42948523118903f602880ed06562edc43980fd0e221c7c2318d0117fe33dc1cc83ce81fb15d42b68051076e013c02080ed06562edc2b284ed01fa176c64f80630f3a1e8c3d082a7144503f6076832b09d613c479f90590ff2018c0b0803519190156678800d010e03f414c829100a6000c60d8bb710e6064c678803f082605242768c591892309c01a81f9008a015421384310f223152148c0fd00060a5c0eac14906790496026889481fb04940438cf1001a000c2b6860f09d6159427885f901fa171c2ed8f3f053e08fc84f837502920cda07ec0030292049400182910c02021c2fc866d19e200345db887318be316462b8c4f01fa05840ff865918a2172c14d8c4d1892028401a808b17da010c352904e824b000c148808719e200345db887309d613c40298125071e0754121833d82c2314219bcc5918ae03f43b841258006064c678803f082604940a48c59189225546134125829203f2043c4eb09de33c41ac831b06ea021c001800d10e613b419b8125067a0144705879106520e54213837f0292315a1bfc347079e3cec22e433d80060cdc27584ef19e20d6418d8375010e003419e8cf506fe01ac194814918a90cf619b84eb09de33c41ac831b06ea021c001800d10e6064c300860d071e0cf41bf8c5701da0ca42288c3908621394443433d867a0124092806b03d608341088329189a312401a8448871f0524001437f89d613b43c7854b0ca6171c3b8433789d613bc67883590636021c001800d10e6064c19b83290292316219bcd01009601442978bc717fe33dc1cc84e510d10cae092811918790a9e2e58bf7073232ea148c1250246334a133c0c717f9078e2b685751aea063c1d941839a1a326467d412983d2085207ecc5918be195462740fb95c2125456d408581c61552001c003010a320a058c2131da1021667880b1010a03ec26d817b180903ee07e835901f503f6602817b01f903ee27584ef0636099c30085f9013603ec33540b199e2183404285f9083e0034602877917ca054c6304085807e15dc20a8085001a13640f1804b02f605cc0b68183025202c477d42678aea159406c85d283c72fa40b28bca810b1054042803f0aea15941c784f109de3014025808b005a060e306860f02e605b407b40fb89d613bc1ac831b042644dc15f80fa81fb15942b685d718da346407e813b920a1922095c04b1e5d0396682839919f502a62c782db03c5025e27584ed0baa099a042c60d09d613bc2fc91210635000e6788003010a311c04b800d18ee02f40a78c0b082a31e4265834701520dd40728c7507320a9a072c0bd09da382c1ca82908153003463b80a90ada15d427584ef063601ec1a680a7076e31d4664813a812f311c0a98bd2810b000c6788085015200fc27680971c1604ac036833706aa0d5c8918cb501be039419584bf0aca15d41c785f90d06060c0a98bcf17b62f7c21885548657183430084510aca15d41c785f90d06060c0a9882b179e2f6c5ef84311021060e62a8c5702770e64056412b812e15d4054803f09d61594277831b071e03640c1841509b20fec195812b02fa04a609d812886570364300860d0c1e181c2fc806b196a33fc08890391d4e1514334418389da) (q (ReplayFast.packedGroup 6 0x2a619b80a90fb21f2c3e3861d084102a619b85930b7608640548c8f1062131e16d85e28153213c054882c894721646478358890b0cdc3fa444b8b2e112a231c039007e42ec77787cd0b7234bc3e7445f85a21bfa22ec03b007a0b4437f886c889700f401f85308893166c2ce87b0888b00e401e8445025a111c3d787591075111e17387ae888b00e401e86590f7a0b9c3ac443ba19a1fa2216c6351e8510963df80e10f6d108632290d8883300f401f85a10a09104e2d685ce882316645094291807a00fc148432b807600f419543d383b21a521e8c03f119a08b447043cf8c9a14d433343cd879a22142528880879b12a425788968767189c7b243ad828204fc6e9439f807600fc20284650841056631c803b007e107409284571092195c35f884a827701c4037803b007200bc00b803d007e01cc03a8e8f083a0e2c6478125077e13541eb8551118e222419781591aa2442473b8db11cc2399c08f80bf0a5a103a095c12b02750e3e25290c886ff0d6401e8e8f007200fc697848d114614a444d435999b61924472848d114d0cf6038803b007e01d420e8fd908450cde01e803f0c62165c282432b85d21bfa191c48b117d0c4e2738c0c862300ec01f863522360c0e3088422856b00ec01f82a78bea180c21142918c4a3d3a133cd271b2605146c4423f906a038441f41e3902e038441041dd8b16164c3db41bd9042200c15988e48373068423784de831f2224257889a830f2124257884a8307139c3a086db13ad05ee3f784b10fe105c640387f3094a1fc20acc8d3096621aa09dc88109662192095c12b095e12b443d412b912612c44304125807600fc232841c81c318ac2cf40bd869a1cc205ac0cf069e0eac6908330810f00c40218d5e80c301e403e8c071d61017e20884170c2501766218003061e18342fc8187017a017426c841a80bb03840c38087016a000c187860d0c1e13ac27885f900ba3ac401080c70272017c88e842302060bd414f405f81c218042fc8669010e01747d0805f02e2061c05e80e1016a3ac4010907d018e018409c8003061e183427585f90846040c0928fe701ca10ec846813b02b2126c4148b84824b061c300860d02fa1152030c6010bf219a481c405f85f6061a02ec0e1017a061c043803900060c3c306860f09d613c42fc80c706b604e4211805d1e7e08fc131829f0036040a02ec003061e17e43068423030e02d40638139017a0d6c66480e1010e00e402e80610ada15dc2b2805f2072109c09281090d7a1a9c09581dd051e0bd4124820d0bb20ff41ba831302b205c666080bb18050566276813b0782126c4148b8a825702f40c3806100061804306845502f612ec0ac9031060e0dd41884125a07204e41ad860d1992180430784ed0bf2037c07180b302060b9c14f912b038e3abc02888a10d6a1e3c0ac817118be1424625405f80060c3c2fc860d0846061c063813901c202f4043805d00c2017c307865308d21ddc0928159060e04ac06f810305020b9c14f912b1af60dd418887170dfa0ae465b80bb17f104ae0ac865301c218042fc812b0cd1056665d80bb17f504ae0708187017a0174030805f000615b42ba85770aca0c1c0be82f5077a0924818880106ea0a0418887170e1e1bf435d82b9021210cc66a412582f2061a070c18701c2000c187860d0aee15942fc82ff0606092414c842281c3061c09b80bd010e02d4001830f0c1a17e475880190042108c20d810306b624c205ec0bd0187000c187860d0bf2108a05ec087030e030c2b2857500060c3c05a80bd00420e2405140bd8262183c27584f10bf202cc08180bd1e7e0c0414f40c3830e021c06180b3060602f65b28bf7017a32f2061c299030e021c05a857700420bfc1818772816700e427884ef137d021e5f28087018202dc5fb800d02f231a2043c0c30166021c3bb8be5016e0034001830f09d613b404b80e110ea0c0c6148bef18f231fc50e8c7508622d6c6388185053231f2070c0c3012e02cc043877717ca02dc006860109da17e43368875024a05640708c3d188230cc338812a82b318042fc866d18d613b463c8c7f143a04ae32a8a7081c321d430080970bf219b4043877709da278c5388a511f1a10c4070817b17f5049643a82fb088d021e300860d010e1142061c15917c902ce5f280c31a0e04945f280c1016e02d41ad8187027204ac5fb804b03ba060c1fd81b9031e004405941b98c0218347db817b08a9063e2b685651dd217620c1c00302562f9406080b717ee077465d8c31072a0eb465f843307021c6a095c187024a2f9405b812b03ba3012095c303031e025c43a8671030604ac6018bfb0a122fd20c1c8750c1e13ac01e803b223606e40c18ca10fea0c0460741b98c1e446c01d803d19621ccc66b82a90fd1063e04b835b0c1e13ac27688750606063c095803d0076230c88d88190ff61ccc001830f09ea329428a82a9185904ae025809702720d6c300860d0bf2233c3348fb708aa04ac1d68fb2831f000c27584ed17d6300c5fa8bf90552206c535881909ea233c1048bf2830f0034641412597ca030405b80c3001a000c18785750aca13b4063812502b213643bb84d5185231a463a8c7b012e21d42198381143a0e4456e41598186341a092cd070c02183426c84d517de077422a40f780060c3c076c5750aca0e42063c003061e) (ReplayFast.packedGroup 6 0x5c01d803d05d23dac14e82b102e218e40c1881d03c61eb430c85830a52097c7f941838026049400b812d10761ebc861823e82e305647b5832b024a16ec3de881f107a0b648664159824a005c01d803d02b2208441f821d025a063c22f88e482b3005c4018159007600f40c181711b39060e00b812510421914112883e82e305c414282f7046505c60b88159007a383a0b8c01700262384092803b007e096412f87bf214e0b440b8883e82b3005c00988e1024a00ec01f815904b2097c3df90a705a20b9c41f880302e305c411288e50c8633bc4474159830604942dd8017007600f40ac8803057e208441f829d043a0b447fb4159802e04940ac821d107d056600b801311c2060c0c387bf052223342c1803b007e06f40ac8763082613d46d48289050e393c17e8e46837b005c00988e10306061c3df8291119a160c09285bb007600f401f8da122260a242e7883f0d1e1d8a0c3c183002e004c47081250b7619dc0378039007e01cc11382190b1206dc13888cd1c76351c661862502f610643b2885d06f239f20c1c017024a00e447281871a8e060c3df8219045e063e0c781248307005c0c188e4830f005c00988e1030e2584466418780de004c0398271002e238401e803f0b463d4428285011006185428e906f1041060e0c390a682f700f401f90b70a0616040e04159802e049488588208027004c0fc817b03060562009c17b02b200ec01c8f550306004c1158d4d1a5606f414382f11a9106f609285bb08761faa009c15902f6060c01e8e1705ea37b2008c039007a350401d8d9d002600440a581411ba5060e01c803d045105ee0bd81bd05a2060c8038f5500e201cc12a82c50465095601d803d05060a146ce4233807600f470982891b4506f60c18f550fd605ec16c8158830705ec1688017007600f40c18803053a208415f883f025a23920c1c01702f605641408f1c82f704940ac82190b8e005c15a817b03060f44466844b037a2362112c2771f3506f600b88e50c72200c2dd8821037a09d43794183802e05ec15a880302b200f40db81831c1e0c046f64183807a385a0bdc1250b76056410c82b501c2005c0bd87f5047e3fa413b87051f363b6c31c864104aa23241e988c282f719dc09285bb02b2086415a8039007a00fc2c7817b065e08940db81831a820de470c4225824a08642dd87eb05da08ca0bdc015002205641138677024a16ec10c82b50b32089433e8039007e34bc19b87eb0fe205ec77243378b1e00e401e803f036e060c7078c9b06c217441c6432f824a08642dd87ed105a275c176c68f0db50ad67aa81f9824a056410c818f8b76005c4108ff7107d056600b8159201e00e401e87590f7d056600b81590f7e16740c7806511c9063e00b8187907e05c631c82d1024a005c7cd827705ce200a0acc2eb02b2166416881250b761eac3d7821d04ee1d847cd87050c72190476d87bd18ce1ee20acc2d1024a16ec176813b8f5e08747fb87ac824b049400b87e10f8e1f2c096832b0fbd04963e280170fc203843ec8125036e1ea417587d31b9a124c3e6412b85d6429a092c7d30026004401e83ad0f9502a63118f78805f0cdc3d44017805e005c2488497112d00be00b802f09362132017c017015216b42e3807100de00ec01c803d007e01cc03a8e8f07160efc1fd802f079a33bc19e85510c2a18d40b8812506b20dfc2948f44824b161401d803d0b9a36cc70e876505121a6488f402f80de01d405485c7002e00fc01c838b07f60e5401e8e8f0076107422b807100e600bc31384830aa2109c0928e771cc63af438d8e68824b00f47478017015201c4037807300ea0d641bf8f871e8900be01f803907160efc00b80a90b0a00ec19e8cef024a077c28e802e824b02a43b18e790f0a22142468880805f00fc01d801700de02a42e3803900ea0e2c1fd836b0722158c01e8e8f056a0494017851f0256145c75e8d3f02ca3662092c0a90b8e01bc017851f09ea04ac28b8ebd024904ae45b848d113d049601f8e60805f22cc246889a802f02a42e3803b007200bc00b803d007e01cc03a849d024a0e7c20e8813025604ec747838b0aa20efc1eb84d522120cbc73b8e1b1aa236c4730811f1cce07e405f840e827700ec01f841d08ae1274092839f0256204c05485ad007a216430b81591f0e147483d884e824b18c431386350c2a1274054803b007200f401f841d024a115c0c7911f05a204ac09d88590ffe0a2c45d901b0f7904ee31886271f0e04ec427412b807200fc0c384fb0255063e05487890f061cac73c84210c7227d40c790c8884302a42d6888d183e229a19bcf070f5902a624e80a8849f124c3e940a981521084224824f0fda0cdc427858b0f9a41b4416424f849e323c223424f849e154c2c58485007200fc697807100de01cc03a8337191e1f644358f4509561a4c3c98e891eda20d2127c24f191e1fcc24687f0849f00e401e861f088a118c3c986990d020b441278f70888b19fc31c8444894716fc5d64449884200f442b87fd1d1e231c2c587dd20da20ea222c44900ca128a210c0a9007a00fc22284490dce1082223c7b3091a1ed2210c42105a20b9c22381dd0f52145610e8952884300ec01c803d0eb20a7421087ac888b02a401d803d0f760b9c40e829d08430afc22240a9807a02a43ee88571d1e231c30e8c951075))))) (q (q (q (ReplayFast.packedGroup 6 0x2df2223c51f1ec510a631e8eeb0e563da428584290cad11162db850e88770acc31f865a840b078410282070cd1091e106821303f108e613b8312841712a42578b7a8143083c10582468017035411c90251f6100262d68c1f210a1e5a003c1ef00161abc055800700120282167c279027e0b3a210c9bb084229b2212c64d0a721d5a210c5bb21f9107e2cc85dc87cb0f94465441986ba0ff2207c19d0332020a186c33d0619101e29e85d6880714f407843dd81aa0fda191c3230ed509c60698270833f068425c819f07ba138a1f1c1a10972137a1eec3dd03b90db616182c106da0e3427243d3a17e1a321e8c647064216d4256836708021c841d043cd90560ad45bd401180223cd21e4c0111dd10a3e008828e876f00442f043ad8022417a0d4c01103510e7e0088906872b0044236438d80223aaa1bfc01110090df60088f4081b7004406d43798022404a1b9c0111f150db60088ef884c7004413143698022202a06bc01101ad0d960088f2e86c30044781435980220db219ec01113dd0cde0088ec4865f004475d402d802200b2041c01101050cae0ed851b06473bf46b3431183ce3d4c103866e8603139c31082750ed90bf6008835b1e510a1e2d882868027086c00942ed8c86156a0bfc4bb02fd0b8633c90ac85af18847f840938786024a15ac48f10490a9630f88d0854713b45c742a18b76420214fc40306d10a462d690ca851b18d414f428b8c6a0a8210bc405042d0a2631a88f2850f16241f142858c3641ba141c5af0791095e33a855684ab186c83b424f806e103a11fc5fb080d08ce11e9068845f004418c840913de0db404e839084571014234817a8433158c2b483b6842f014402684690c9e1142108c4cb1bfd07e631a82a283c714dc61541dd80223a9a0e0c011155d005600a8b9509262c3a00ac49d002906f6202864f0e6906b603d80790a9d063e00886030cce418c1098f4a82f7189c20f4159806600c4691412b8b0618f422c896881270d8c2d783a080eb024c1b9407383e20aa415b9043021901c632786270d5901be6d381571a9901960128029028100fe0678faa807b0474084403b8b4e091c12681ad03a500e600880831e660844334402f802201345f34015892a2ba2008c0390022209c0178015031e331c3c18ea11156056201cc12b0c6a00ec01f82d106060a92017c01110850056095863500de00e400a803d007e01cc01787cb106a1b9c20c85031ea2165c0f08809105a1ebc138883b04be019441e8533150e02640ed8d4280cb00bc3e5803f025620d47a887af007a1b9c2cb883b04be16c431a85030a3a1604404818f0c2e18fc7f982b1062100be095801100e201bc01f807300ea00bc7a888d2805f05640c7812b007a00fc0de80650dce1edc16d881711561c1479387390f1a0704464802f118e16c412f817a83833ddc0c7406582b2063c095863500ca1edc20c87ad0f6207043de82dd11563c9470641c182561eb413c803d007e18d4281851d031e19d422e853304ad01960de812b0d3601920bdc12b0e9e181415f8635051a173a032c18f05b605640e0876502f607744558f270f1a1a0430b80651191077640b8597103905ee0958635002201c4037807300ea16c412f817b11a507060c78e890d3222ac3408617103d06f60c7812b007a00fc2c086e703b9019601e803f025618d4281851d0dce165c0c785e70c2e0e7432c87050a663b9c40e837711a900be0178064831f00bc00888ee830f158c808413b84be420a095c0110fca210c10e802f11de04ec16b82770256238c2c281871f9d05c62c2906c825704ac01782ef007200f42ce826902e2092a0c3c7831d421b8c1664171805e0044477849d0516217a0acc0110fc904ae008812b100e00bc01c803d0eb200440ac88ef08ba33ca0acc039007a1d6400887c300e600fc116801100e201bc03a88d3007a3172095c01111d204ac09dc011100d04ae01c803d0eb200443e1802f002223bc17087e500e201bc00a803d00e601d40f08827058a0acc7088e23036e076c469844b11b9049610e8b0a805f00444578cdb10be00bc19140e183b6146a017c81301c200bc008807300e201bc03a88d2805f00bc1278cdb0f9900be805802f09ce19642c185b1114e19e466d8edf1fc621642d382d106ca42443de402f8022402c471862d1fc618bc2948f7905a2201c36e87c2802f08743c3401385b206dc34f8fe88023056400880a9002e05c43ff883d05aa04940ac80110152005c17585a716d220f407088c9002619642c18573042e429c12c81710ffe16ec11287610c6e19043828f5711ad004609285bb037a04ec0088159002e06f43de8623024a004c0b8812b0f76160c0c3818f0b7600ec01c803f05a20a243458d2b1b52169427a87b1005e0df47c041bd824a004c0b88187031e056409581b70021063e3fe825f0f55061e009806f00e609c401d80391b4205946a3412b80de01cc13880e1007600e401e88c70f6e1fd412f8e0f1b42351c09582871c7238cc17f81571be904ae01d8039045e0a24692401780e6004c03a815901c2194c2a8863902e2049400b803b007a063c0c3825904be04ac21287af0f56186429482251f2e0a0c1428d9a831f18e400981251076060c3fe418782b2038431c8171024a005c4b0823f0fea060e16a822482e3056400981250b76) (q (ReplayFast.packedGroup 6 0x120a30acda11b66172c6d645f38c6a0a5c33440cd819a00e22f6cda10b9636ca2f0c2b10ba6050c6d645db8a76020a2e9ceb71be917460ad8161029236220a6c11b0299154671b81551bb50a560b08294879b15440af815b1a490c062b285750711099e1ac83010619058e15a83cd093a1254571414d8552001a024c0450091051e0a38267029a058c6c345cf81023f0a2dbc123049d0a560af81491a61017e14a805e8b57168c74b4295852a156a2aacc6f02aa311a2a8c5551b1d0f464ca899d13660f444d242418aa2126c0904237846e09042bf459f8ac643022ccc59f0b32059c0b48d228b3f058403745999a7205946c9411f8a52148c57d4117823e045a2c7c3510669156e09a8ed48aaf0234814455582ca34da2a9c5ad0ecd0c36186802c8aa32ee45e08bb08a9b187c88f453d950e2a9c54d83d11569125e1af8f128093012424b4117822e360408d8d9083df07ac0f381ee86e30dc408c81231b76172c6df43038bfa0c0a1b8c119024636f2199c3b506e20cca29bc0c50a791406280853c823f047c2a641f583ea07ec6f5450181921402021c0450085141602782030105072e26381cb01790f2e1e583c7108d010e0218d56824314dc32441178242047c08b8db68693012c282433b867639cc19f8e6486770d2419d8e68841f0824107829c817f02fc6b080b71a6d153609181191b0514f66f98f911ad914de2918b9a817f02fc05c8d1c8a570d7c24142738b0a185c13945278a5a1a320efc5ad03be14b4862415182a239c2280c0bb1ac5131e028834d010512960718d68892f010c6ac40c18176030468d40638092018a242c4c51b5511b606a83fc8843125c24241ffa21a2cb20f7c1ff084207f40f78e24884307fc70f81f31c6107fe0f881ff03f638820aece2703de38ca0a3c26702ba051a0a8c65907960f1c56a414d829a054469142679602099a003c253000d01ce08d807288232ccc54a8995052629021cbced307360e5c6bb434783ee07ec7074315857e42ba180c31500590bb60b48d3c85b7053c6cb41c186021e4a09bc13701b20702163c21b098d09fe2c98ac6847f086c16d8ff68023012c0084085868e0212058c05106a602c20e4c38501aa0d54098825120fa35ec041802503921fda0bdc13f05d902a674982e919b602a465584770a4e09fc11f866f02f60bfc76c84e500521fda161c4a1084107665558493150502a666d82c31d260ba420880a903b2129429b82c7092e21bc02b850f07a6423c210c50112750f4e4ce84af13490b1e66d81d9094a14dc74982e9082202a4163898113c228a455d891f0b620f4a163ccdb03b2129429b8e9305d20b44054852b058e244c49d846d11f10b1e74982d104360b1c793879b0e0a1b7c174841101523a1c65589450842423c0db89628843108484789b08a6f3a4c17480a919562e845078abf00262522252ccdb09320762250c4a1094a12a449944a19286128449c4531804e040a297c493156114b632286410c862932287c2770a1d14ae2f682d104ee09e44ae89d90e1a274a293c62308ee3fba13fce9319b632ac7f68029047e0ba418780030822188c33e827f0a4e0e4c326812f02063eea0ecce9305d20b4420880a903b1145e55484a1156d1416066808283b30764480850513b50b0e74982e90c4619f4327851706ea1014038880d058603a46778cab0a4d03a623484050c9e014c07486d508a212ec88b4527861e3fb400186ec8a2f145c7fc81d90a3711bc7ff4519843a3fda28bce9305d2145c66d89da8a2f3a4c17482d1082202a466d89010a0b14144f6450f84ea28a2103c04f040e020a282c9f10b5a43344e743d3a1ba19141e940f581ea184c79e81408a0714740384501895e24d227ac5690ac6012c02883bc892f125c25284a913ed125e4ff84af13f112165078a09094227f223fcfc51ce1111e6a58da502ae37e2169c64f0da908a680b82291c7d0ac66ee8de30b96379a155c64f2172199a0ecc2d30f2607640548e891fd209dc16a839d11e907660ec827514490766054891905a6076415587970d462a1c2238cab15090aae2088a8883b332ac542864d05a61e5437887970d4639e431185031ec60b4428e868b18e6158c158851903b22a3c512864505550b4e23f8485092e140454780a90502170c27a864d0c4609dc1698fe91d42140c5814501892e2a3c24b8b09092e1044586847f092e140428f87488a0332ac5814497890a11fc20880a9092e09dc1698fe91d42140457985890a0a3c0457845058502188c32685c30dd213d457745019fd23a8416982770502104405486230a022b9c2528f211d0619342e184f515fa140e2c786e889eb193427a450185a616b48668500892f2a0c20884970c8a140651b8a31094a43d224bc4111de22a22242c48515a22be4519864521e22b8a242c47f092e0b4c2428ad908222b4c2d690cd145d1216208848509f7123c57644f58a661e9224bca7d151e1044242c5b9095643d43468645146d11fe054892b0152123c494427f805200ac13f446d8c8a1c32231d035206e050222fc5b90d1a359c790864514990fbe0ff811b01760cfc36c4199833206741e441a3834a068c1f783c908fe13641db43ef834a068c1bc83c907de4052225c44b12790b2e10e82ca88bb184c20d830f0005112e24a84931296336c49644498926) (ReplayFast.packedGroup 6 0x3fec5b942898f2a1cac3cb86a30a520a243088a168d673f7c5bb46ad820a2eba34bc69705ca0b7448f4697928e0b6455e463f8c7e0b7417189e088931124324468f820a12545558b77134a0b741a3410596f62d5c55e8a67027e0412345c60b175d1126224860b092a2aac0968a568a2f057c6fd422195062be40968a3283a718f45ac405780ae145a050c2690b3a1d6412680a10442074a176c16105d919b606a8f9e8c6709a433843a98b260ea2311c2e511fd132e51c8b0e898b43bc51842398cf608e220cd12908310846262821088ff39b470284cb1c01084623f82111c05133631184cc898b130426284c31bf9189639d90f0899b381c2668e748c4713042628e048c1712545be45e980ae2afa224c449157908964e7822512dd16ae2b485710bb911ae247849b08d502467d080a520fa02441dc450f8efe416c35b43ed923a026454040dd87da037204ec09d04cd133e6f281491c0d112e24d848f172111262258bae85af112457c415797562aec0968a648027133c0968a33122627540098a608297278448f8ab91452143c15982d68287050c6ca8d3b0296373a0a2c48f09322b9a0a1c1431b160514694414382ae050c69945958b7e119c87d409b8ada159404d85d68af3399c73b85091c5d06fe1b781be899f2afc507894914d240245d0446d8b820ef2235cb95220a2e62233c35f06b6177a225c12d14cd004606680110bb9110e34a8125117111060258051076910fe1b1858c887b2a6c5228fa7132d0f9655e89b71f4e299a1d7c59b2179062e0c585690ea90eae7458f7e8753162c225439b8b72165410d8fe91ede3c9c2f48e7a870f1f9c46240cd809603321a3c5850a290c961928e01098a39c2192c4c3099e381a085c41502161892003c2f3000d092e1838339064905760fd815c836306c410242419ea61ab20fcc6792169062e2e083e482ff17044e24129823a3f2a077c4bb01dd032e59c83c315f1017e543851f1585001e17882f502fe105c20a812908d2119c00385c70316017c328843f0886092c04580cb03f23e8481f8eb5048a16ac1ba868f04820d1a02fc17f082e105435981630cfa32b402f424b887a110c0c8418b88ce10142e380d508da0e0c7de84bb0496022c1d783ab0afe062c22a424b8976105c0c884430882014c305816b077a15b47bd41f999b640fa0bfc2f5000e0b6a0b5c56f0af20ef2094c2f5000e4142085c5670af20e4205ec35b013f03641fd4007830a02f4003862d19b61a0c1229088800f02f4046866d000e12ec05e808d08d2119c23584050b8e027c0b5905d2092034441b82430dca151c0a08027025240da04fc007097602f423385c7013e11b434b409f88d210142e386e506d605fc2a3868b0b8e0dac25d80d50d720e1c15383a903023df2003c0bd011a19b40b1816f08ce02f40c484050dca11ac0c085c71f7a02340798141004e1b8c0fc82ef013e045c280868b040e001c125815b021635541cd8db0817b18cc33e862d19b632ac34185630aca15a405e862309760ef2311c16f0c4502f6202843f017a017c21146238c6618b434185651956336c33e84690b8e0fcc379805f0ca2151c2e9815f0c451bce23386331956336c31684050846019418d46338c661bcc0b184bb06d6105c20a8095030e10fc1de46f388d218cc25d84050b8e40ec0b5883702c61b942a382411b6605946a9469380ca0cc2319c4670b8e1bcc20a8633033a0fec1c581628c671bcc20b846b1a2211a420285c702c6025431986510a8e090434946f382de40ea067c0cf21151aae25d83b48bff37d46b280bb000d17de3138668870f030c35585f7070d15fe30085ff0afe3ac2377ce711f6a38fa305c60b0c1e017a376cba5092a2dd2374c94904be26e21c3c0c30d720e1c21186090afd1b9e7ed84f885870b0c25089488dcb18c47e6409581ce1054076814100be02542b3839083eb07d46f481f71be11b8e1218eb500f2074234fcb511f2a42545d0411f823e1a7a36dcb6f0db612c42578b1e8db72cb42598b4a8dab04b452c44139de23bcc20946d189de13b42ba856d21511a4624d86908d9f1b3c0a4815f1a651b3e6e781531a751b3681581908d7f1afc0aa81611b9d1afe6fc81491bbd172e71a8e5b0b96395235bc6b71b9e053c6ca46b78292056c6c546b38602017c2b3857907111ab675281e904f60a322ccd0690b310e1e0618387070a3ac4211860920491aae2bf90988d4b008c0d787728d3f2c1c57f469b811a19b60738140868f0d1c336469789c2058a349ce0902be354a347c35f1d2e151a338c2bf06090e5e1cb8edd1da517b62f686711b2d17b60ad85ec8c7f2af416a8a0c84971a3c31f41bf84ce06fc125406f80de37ea060cd2d02ae361205fc0c1017d1a3e6e38e2d05523922345c5d302b618521a3c3471c9919c60b08da68bdb059c6fd40079bea35942f68db9000e37ba2f6cdf71b720aa46f742db8ce20b6c0a48d8c8aff16a411d857e8bc3174c15885e1028617b233fcc8302923182060c0c5018117462e882da8ce3056c16dc2db1ba119b67268e411ce639a47318dcb0236032412745378232048c6e0424b8b52088412545018a6e140232dc7c91d4a092a31fce3d1c5a39246e38d790176046c003463b857e0a3214ac29505da37ea312c41700bd188e6a38d530b96353a30cc06d00d2))) (q (ReplayFast.packedGroup 6 0x1d433882e7057e11f40c28467012a3f1c03284630a8a0d842fb90ed014240bc0f4846d042a1c0414d850e812b00ac0248185015202540738141011a03740b140958092062c01580750ce20b9c15f81850302045438080350efe155c84c80f301290286313847d022a1a5432681b11f5901d623e81850092119c054802b0c7e406405783050cca0b042ef90ed0142426403a80b9088d01d619b869500e902e60c587008143199487685df0582119c2ce80a11876035403a40af809202a4177859d1876406401582f108fa061423380af1f8e019423181e9208a151410a90ed048611b408540af80920bc480c818503020454015818b0e0200d43bf80f30aae035404ac3930bbd01d6041828f08da1c62024c04905e60bdc054802b08fa11ec3138075012a02bc3668349019a08247e840af828e083c14e80d3047a44e204ac63f012a032a04ecde1029237ea03ac47b08fa012417982f70152194c015813d030a060403a8281017a027434b82dd1066098a04ecdfb1c8a35cc29b80b9032e1b2437c82b903e207dc7158ea51c2d01d602482f3005640642f6404980560124332830505a21974054807501960b6c366809505ce3e8407b8162812b1ab42c2809d099d01d601580490cca0c1432e8661015201d40738141011a02540b14075815206140c0802b0092199418282d10cba198428e807505ce3f1c10286ad0196161408b85ff0c161254408815b0c86104c3948db080eb06140c0802b0092199432e86611f8e081408b85ff2076056c0618557184a03d2024c075015200ac02486ad0d7e17a437b86ff05ba08742d885850bc61a2a04ec4210bd241b437b404980ea012423d847d015200ac17885f70c9a0b6c366804b015e020c04e82e71f42414204ec2ef0206009c0f490510486085203ac0490152027420a90190c4e039c15f8669028211ec326808d00ea061c0b1409d805617b4313847b0092033c04e802b2075033e17885f7030a0f4c1da40bd87ca2eba04ec6b90aae108a024c04900560d6c1f98fbd019e3a14380809d0d9a050a04ec0a90e02027418286710c7e3514223409d81521c0435682d105e2032c2fb85850c6e041434540498152012417882bf0c7e04ea024c02b017a012487087010d9d012605e80a90ca600ac0c28501060a0b4402482ef050218d4334864d03de163c04e85d306e2065c36486f905720e5c2084049860a0b9c80c80490c9a17da024c1170a0207bc2c7809d009218542e98033032e0cec78b413b8e02172c06540bd815200ac0c0902b060a04ec17786350bc202f4334413b85a20b9c2f08b55175626d45058abb166a23ac6b3410b8e021dfa065cb5517561bfc219402b85f200aa05ec64d013b2d545d58a65136a2cd41958662806b33546008cbf187e0534151402b85f605d40be81790272115c01586491f6e173c30c8fbf207214ac1a883ad05ea177c065402b82ea05f40bc8139033a0bd4054802b013a00d42a2853503320a3c38c817f02c500d605481390ad617dc3268163077e119c22b83d90b361c642c783d10e02020c01a86970d9618fa01ac04903de171c6b88e431b8638d472d82531ca2046c05d8ea503d20cfc70a86a5006a08a436c409d82fa05e4199871c805702a417a819d02ea05bc0be8179027202741df835b1f4a02f40158207021604ec34b85a9036618fc1478e9102d63f04764854a8367147429d86ad05ba2aec2c282dd03be2afa09dcd711c86370c71a814d1c51042e37f810b0106221c46084af1131042e28e853b0a821a7c2c181df0d1500ae2fb864d0056397434b863f06de0a2c1208fd101fe06cc0e3828f027500ae74285e90dfe1a7c01588bd1182205416e861d0e2900ae742869f0bee193404181b503d23abc120802b004e1a9431f810b205e06fa0dac6f70dfe17dc3268637042a06d411c81c70e52154428f86ec8473160c27385b10bd2087427e863f084218843b087050e061a8c3a2823909f2121c28f8b74813b02a417a819d02de05f40bc813908f6027422083ad02c63e641da86d106d60ee42b785731f720c2c01287731d6221c40e382c30c7e0ac204ec16308f6184404187010586081c29d820d0b1e1b7414e828d082a03fc13d838b013a1a5c72a82531ca226541cc8d708dbb18fc72e42c38dde180a09dc72104cd042e37f86f70586108434f86dd0276042c36f878b0dc5053605d814c8e531bfc37b825f058515c62b68777077915a62b485710bad1c9655e86b3892a2aaa301c60316ed10ce55d89b50c861c345bb43d380ca40ba158c5e90dfe0ac438f813f07a60d1c5bd40cb88663aa46e680ca886719241cb8b1716722a5459a8b370c7a434c16e86170b0a403472984331b891846028839710d10a2e31a828b0c0a19a2065c7010c221acc7c38529019639ba301c49517510d862fd86030cd10c361b0830c821732445d340f781ee042a082c5ad020a403424a861d16e51c8644c849511790486324812117391c7e5be813f157d1c762ef853503321c6645c8887102a2304434832b0fad1c5e78682070bed1c4613490d68e1f0d4c75f820688bb17e4307860d08b91bce502845913ed167e03f807707f50cce19986f320e50cce2e083b920e614d419940a18b3e410405042539c6a35c41298e288dff21bc5d546f787a626e2379c35307691b8e45d8c188c23) (q (ReplayFast.packedGroup 6 0x2e6419085b50c8e13a420084ad06ce041439f873d0e463b9c39683a307420a0c3b58435086e17241e2852520ea0b840fc86af043e02aa057c05f01f200ac0d8817f05ba02bc064817b0b0a125409d8b9682f712545c640c98b0a154c33a8b3b10fa21e45a086470c2e148c13986810f161e2477387390e5610a4286850b0b9a42ac32b827704f207c418f80c908b63a8a057c093092a2e3416e849508ee297c0578a09057e19bc28e876b0ea63a240b840af85ba12542a6878b1dce43940ec876a81271254598405f815e017c59e85b915922e441fc810480bf03e4057809315362ad454383230a3a017c2498e851519024e2a98092812b2cbc09f8997148a09e404a40938e5e190c34687970f263b9c77f809305aa0b640bd81051716281c4a0832321ca1c1a0bdcb2f027e10f2049c72f0c861a343c98eff0f2e3b9c391817b020a2e2c190832321ca024c28e8b851d0a2baa0bdc6430d1a1e4c77f8b2f080204fc244855f1fee2912057c0f9015e2a1c11785b302f61e5c3918ee7028e12cc19084950646024c872851d15023a145564147892a2a4a057c0f9015e051c24a8b8914b60cac4d44147892a2caa057c2dd0b0a125428a8147015e359a0a3c2dd0b0a14544c940f9805603e40a3822996e2083e24a8b4e828f051c5a68aa70e5e083c8888b6c841f2c842dc8aa714a6191434687931d1208d410789fa828f051c0f7c4951691051e0a381d3892a2a7a0a3c147092a07365a5814b825a29220a3c2dd0b5a125452490d5219a051c30e893302962d1a0d9c495133503e607c802a8317440c5ca417b983e359c549416b8b0a16b437082c70c3a185c49f8b831d2200520a5c1cd09fd051e16e90d50c3e1874500849d0a9227aa07cc0f9028e29ec5a18acd139a08745cc82cf1e5604162568104828f03e40bf80f90296051c107817b03a5051e07c814b028e05ac0bdc61705ba05ec88f81b082f70b743c184951d4205c645589ae82d728844e581710cb1051e3268477215e10940b540f9831606cc0bd8ac9028e2a6c4c4820f159618d46b387931dfe12cc564864303422ad4200836701f2124c54681ef190239fc49282e71d220a24561414793ce09d454d8d670f2a1cac37887970e4612cc32181471596186c159828504aa10ec156851d158610c474280931519051e54d864d0c4e11dc55a8667080214cc0a3417b84520a0413c817b025a43a432181a11dde1e4c74490cf172a22b4879821b128108e63978a07037e26b2114c27902f6190c0efca07030626b20d9c1b3220208a40d9822f0b0a190c0d991011dde1e4c34c8635041e077c30b8495223e127416882e505122a0448e8e91155908a63218eef0f261a64114822f892a2ac2114c2a5092a277a0d9c643025a06cc1028659041f193418a41b384f2190c16e820520fe3e6c30f89668317062c5158a45096606cc6b3418b841e062a10dc6351eba3cdc338848104c5083e16e8643040a290c4b984b30e1a296a102c2dd0b0a3bc428a80ae83ef12cc05e41ef8b12160c4928e911585077e24a8ab2819b100409f84ad019a04120eccb870a3a3a1424e8aec83a712545cb41c1943e27240dfc2d5017906d62d4822e83671e4c77f810514b906c624a8b92831712545134187892a296a0bfc495156d05ae24a88b1093a0db4576414b892a297a0a3cacd0cee192c5668ac313ce07046b3414385c60b744ef413b8d521d447bb412189ce0a1a085c495134903d6302866a817339646e2842f1cb900ae05c802b01e903e60a4848881eb336c0ec402b8056402c05c40cd84ee186c090402b81ea192406680b90056042c5ac871f16fa100407c8a0f05d237342498af881f319ec16a82770c36124c57c8dcd05d6252410d82cd0e061bac1898ba106323a3c07c841c824319ec2ae410b81ea192405c812d02ae295c52585ad027e12bc2008c1f0f26124c77f8e891d32088424489131fce157c16c8f4d13a9041609f8b7881ef048488c40f5815202e2065c60108b902e639286ad0c16041405c84490056032c07b82dd01e9041605c802b089214d432686270ccd03de16e8f5d01ee25c44d990d50b66187486689b1080623e207bc2dd0a2a3e6c2c8858b04f228cc7f28a6081eb03d413b827913a903d67cd907f0c3e258a05cc02b0d1e2ebc55f82dd01722e9c5d58baf0b0a26e483680f7141e2e8453489b91156049438289bd0dd102e65d78bab0b0a2afc16e89b920da283c07b8ba101ea192430b80b9223d03de66380b98f063a8405c40f58c6a19347a440f3a252152c197835d076903767428f1f0f29033631c81d28027004c0a540498b2a1772015c049019a18b47df802b01ba336c82880e78d06169c05340dd819a01247df802b19b63e7c31790192075033e02982da819b012422440b9915629a2024c0a90d1602a402480b9097a11f40b1876f178e34241b58f1101a63c62065c6430c822d4a05ec3ab0ec102e60548049093e1ab435982dd019602e409f8b7b068e269205cc0cb017a190c05c407580ea359a05cce9d017226da05ecb45092a2d5a05cce9d0b5a1a34057c7930d3214fa050c5171a9902567bf8e8b10ed01d674582ca809302a4024807504d21a5c137825908fa11ec1b28505102a1f5c221883280eb01d402480a9005602543b78162812b1c0435b86cf2056438203ac02b0092) (ReplayFast.packedGroup 6 0x54134813b075e147405781870952190c093861b113a1dd473c868d0b761a42093c4a90c8604f42468ab3030626aa07dc0fb131102560b58a1b012902be057848f13ed02be2478a9f133602bc5a540958362033400a818b089612a4321909b0f261a640b8848f13be049c16e809482e3426c3c9869902e106c60b58a1b0179067e2478b4e82d73a6409d413d83822b2a066c015027a03340cf859b07b22f1c2e080a905de1dbc78883df02d609bc1b281d7033207740c3814d193a04d4668419f827a431c066c015097e03340548316831712fc18b417b9d0a3ff475940cd819a02a400a844b002a02a40bd8187893605fe2478a0682f7005484d87930d3202a40b8c643054a123c093416b8b2e101a082c14d020a279a0a6c2df05aa0b8c49241479c7e050e7178e4b1afa05346e4413d815204ee15a8014824f077c55a4121956e05c452f40cd815202f600a80a78936123c5cc40a5814a407c05340918b823e843ed8090812b16b42c282a50faa281200ac009002a025401540ab8c5e137c270907d002d025625c8cdb1dbe158c2d380910c5e12e40d084df002f40ec80c90508013005c00a900b19b600242978a8880133b7c2c08fe305a232ac66d8e990c5e02a404a80ab001212c42568aa8815716bc5408ab3155a277c48e83c30c4206dc29486e68013025414880ab017a262c4be898712f200244c140bd86ce19e405e80cd024229fc48d8aa30b1a2772090c3670cf21004249848902a624640908a84819b1cfc34e86df0f32432454789e921ba249a05eca8b158227942c6892281572adc4bf8a8107da2ab448e867706c6048204aca9915262a745488a7d00122a5a02fc12d14b5005e00a900b015218bc7f18e9919b632ac76f82d1002e196402f8b3f138e2c342de812680bf18e402f8b1d133e43e45a4405f8c72017c2498b2b135207dc501405f95a627b40668ae6802f0a4400b80ab00be2d8452a405f8c7a02f4093899912d603344d74017802e04b431c822500be0254524890f13a212c41cd405f892628fc4e9891109660e6a00bc05f0c86005a093c67b09262cc45048943087e2e1a05ec63d15b22bb406689f081572c442498b96802f1b6c58f8adf1342017c5a583630bd6005a02fc6db08a602f44c784931355005605580150056017c25c81a1024e3b3c546412789262ad200ac02b00be02ac00a410585aa0b6448440ad91563c9c3cd8f06802b3f8409e801501f6273200ac015043a049c0568b7114f6041416740ad815a049e8818b98820b04fc2ac8493162502ae02f80ab132200aa055c0ab0056017c0d084b9093a3b3c24a8aec8157017c01580ab020a068425c8ab11d9e12445444105820a293c0968659133e0b7445587051dce222c23b8147033e19bc7b08b62820b190c16e81050bce3e6c24a89a8820b0b7486a8186815700ac02f80ab027a04ec0e9812705a2161424a8a2702862acc4bf86351e0e12741448104824f16b409387831cf2307c5138f0712fd051e23b864d0b8642bc36b819e815704f405582dd0c8612540a3861f0c2e05ac50241478c860b747fa413d88ee0f8a09dc6390c862a92093ccc7092a1274082caad1d722a02057c639030502b624984ca812b28f458f40758daa2e0a02fc02b00be01d404a8acd156a2a9c4c48a9b034228ac1958a870b7e124c5468bf107d22104272892f08f20d9204ac075012a27345b88b431732041409f87431e4e3b8453d409580be00ac39780ad027e02bc04a8b2113462db41b382a10c72189204ac72f012902be09f872f012a2c8444889a306ce0a8400b848905a20b5416c869d13f624dc3cc81a10436117a04ac643012a041434e87991acd02b6397802b169a26b43218239031602b416882d91282068431940ad8c863dfc3c98e89012708747718a5c80eb00ac02f809300ea05fc24a9101153e2a4c4bf8ab30c8612cc24e8a8107d202b4172891d210e16fc05740ad8c2e1a343c98699093a2a043ca872b105e1f546638593155a02b448e4075892a01d45cb861711622cc45a781a1093a2bb488383e9125e11e41b283b717e216ac28e85bf213a3ab45c6830f170e1dac2c5874b09ed01d624a8074815b3a3c21581c3036901d60ff81cd0b720b74259807513561f5424e85930b16263447b89a707d209a42d58eac80eb12cc32185b903420b7410e80751efe04f43cb87931d121a6445585ef04ae28c4663827f0292414452c89111bf6090c74740938056017c049817f0126074c04980ac815f2a1c1958a26815b051c24a8a2712fe0cac54385350c9a0eca049c0ad041e024c24a82dd14be26bc455862708ee1c141e78ee701c22e32056c1a10c4e11dc1e791070a5a02bc05681b305ba43e424e8ada815f189c23b83cf015a02bc24a849d131903ee4bb812d139103e656a812d145d0326041836503c502be16e86430966359c05e87931d1222ac1ce85f1093a28d44e78321057e3a3202fc05f0452017c07c802b015e2c845b58aa716ce21145a6872f027e0d9c0648b6d0a462ed43cb87950f261a8c3958eff053e122424983ff0bca03ec21590ab0cae2d7c093870b1fad03265538f21169a0d9c09f87970f261a8c77f848909260ffc2f280fb0c4e11dc20d830f06321d1c5af40af80be074c0f780ab85ba161428a81b280bf03e402f80af178a2d0c4768acd1792)))) (q (q (ReplayFast.packedGroup 6 0x1742014c0270002002c0298d451db204cc202812b032211342278029058a40fc328808119b60cc47678128804f0624013406183e6018a013c17d20a2000403082ff004e00c2030c2db004f009c0058001084e014c76c8133014a018401090471d620354162846900e203a417780af19a20212013c0730002002c0138d450455009e00584bb0002009c0bb819d00ee01cc10b806f084a077203bc001001606740bb840500e6193c234807101621142039c00b1d320542013ce99019e009a037c64f080a33bc234894e804f000417b82f10ba2002c25b802708d204a2013c0011db2009c014800b080a04cc25d80990c9e01c422880e906a60cc42b3857b0f020922021c04302d2059c6954031806205540b38d8c808735340b28da6806337840a78da6800300c400590030002002c40682f31fc604a2018c00105e63f8c06e4001808600c400040658896180a021c00b101a0004019c1a1025100c617a8fe2802724fc12f89aa8003004c81d8013060a000417582db19b64222009c30500020bac0378031014a002c202805301524144688901919b601fc03e8077089e3f1c05583fd0ca2073c10880330a9e1d7400940318312000418282eb014a4142002c1e703d201f4298400180de002c21380dd020612fc05a8181030a05ac09e811700ca02fc039844d079a010c0cb86c70d76000400280c10ebe04346d18daf055207ec0188d9f01f236ca021c00b084e01bc08184bf016a06040c280dd02d604f40328073089a0f3405f811702b2010c70285ff1bee03e40fd80311c1101ce00b8065816a0604005806f01ba040c09e8185097e0c141778427011a08ec12281410cda03541eb838307ce01947d480df081a01cc22a8331022e052c0a680c5032e1b1c35d810902b636120a6c5ff190a144a0a5cda102b637d2039c65100e5050606e84e1020504f680c84de816b033c00580dd020606442328f0b089a138c32880b48207002c06e81030302052c094410381ba002c094812b05b50376005880d0133054400540738b8a15fa037d00b020604f403780731f8e03aa037c13d04d202bc081906905e606040c4816f001601bc68880dd07c2066a039c13d04d202bc081906905e605bc037813d04d202bc081906905e606140c0818902de002c2138d112032101403f844d089e0c74328814d0282353472e8e451b8a38ac6fd8e59013201cc2648220828339747228dc51c5637ec72c807302820aa432a84c91f12298a0a6c7db0d2504f60818185030206240b785c700160c1417782270b3a053409e84bf188a055c06e8117017e17fc1e6819702ba098206ed019089a019406e4157831205bc0ab416b88de20e20abd0e30cda13820a6c59d1f8e043a0a5c4691071040e081814b04d23e840bc82f30529052e08182fb020609b4005814b096e0644026839f0729052e08182f3201e04f6005880d0251040e8058102821f05340f04103820605d40be81a100160b4c0944103a016052c18282ef020604f4067817082070c14177859d0016055c0b584670206013408780532076090c06a8083042a197c0bdc4650251040e0b58157060a0bbc005814b032205c481d8135020600848328465218e058a0b8c19121c2431c81f416b82ae002c0a584df02d601340878053207603540b8834f06f204a20b8c4df087204a20b5c191089a02d420290de82af0c14177814b210e170482880cf21c104f62ce813c8027004c3244151896e04a209ec13d0cb605360f181e88297002c406800b096e05168058128828323f448b81db12a1029666d80a4810b314c61a8ce3010a338209ec1af035504ee202842281f703ec4e6412b80a60b4a094c46b0891049e226805106e504462fa85fb089d041602281288067192411081570a46124c5ba40318caa1182000c033006200040848d1e81f31c3c28881ac815f04140a680ae81bb3c2c32886d3066201fc68840cd811a3f1c1b981110281025629c85da807701ac03482c48017005404a8cdb001612642478ada8017037404a80a9002a033425384bf001612f466d83f302a212fc25e80a90076123c22c84990c7a129c25f83f315ce0f1c0958e6b09a62b9407c815b090903e609a84150a563b0206ed00b0129033600a848f001627cc04a862d0152005425f800b093211c406680f90e022cc45968b2b0c86186c7c3909b01ba2c9a066c0cd15b103e622c8b2c819b03e453e4095812a017c0bf8014817b123c52e4095812a017c00a848f1699025605e8015093602542548643037e1a4204ac48f1569017e24d801480170334005805f002a0254247814b153d02562478b4a80bf067c00a400b8016017c00a848f012a240c16c89de812b0b7c16a8075891e247202fc015019a002c04a813b0952017c24c848f13d6240c50286f30c5a11c450185ad21363e1c2c48797024e280202fc0cd0016025409d900b002a1264247807500be123c24c814512521314540407595d218b42388659027a426a02fc05f0c361164254864321363e1c3ca872b0cae147474280751559017e02f8ab0827b1e5c39c85ad1152229449f8ab3046216240bd8b82827703342358014824f1ce40bd40af85ba188a04ac09519b602f204ac0150077126427d400b812a16742e080af0cfa3324134868505d6107c3158711218e0b24005820d007502be0d88095019a) (q (ReplayFast.packedGroup 6 0x104028804d097e135c26c844d0029010601a80670096013403680411d32064404283fb0976023603f80148083019c00c8eb120a100d601a81a1008100d601a88c1102a0234324812d1065023601a801500d73d6c0004069811a00aa031c05100960e5a020c041009f01a4033806b00da118a01ac49b0069010600c80670082028c8284041978e01340258191010a05140008f5b097900d602880dd0ca602a425187a710821f8c46d821d00821f0405780010502208c06586f5006a23c486780cd055e097412d870502360ae477386fb088a018c3b4404181ba02a44208041027e22b2020c269044e037405487e300a2128c46d88410f4e171c02780410096013400082bf00e205bc41180cb031a37646da8d5d1baa0fbc6eb40dda01623c44118841025a239a067c06700da13d42d283f6819b210414988da81971f8c46d81db104502ce0598832818f113408884051dda3cc2061c0ef0eb63dd413d8f2c807f022c01f40bf818602fa062c3390775030e0b78ddd02aa0bd471c40c186ba081a05fcdf50326052c0a48ddd02be1a6c6a340818baa1392001c59b06d617043b780810006408a05ac35f1382020a059c4b7016602d400082e91b9a0b5a05ac12d096e02cc329806f1b9a295c2498220816712dc329812880ef185c31c8ff480bb01dc02e40b1810a00047aa8162815f0b7416c87c080e30afc03840ab88ca0152052c6350c9e0afc314866908e60f22038c2692259002e038880d0426002a001c003046d0286001855a8137000c1a24097800606a2040c003204901f6001861280f30aec15e837e80ef0b74172892280bb2b2c16c895680ab12fc00a40478bfa03d2005c00b101900be075810e804f214c38b40118b321742006c593058d000e0018011195a04a2001c027001a000c187830109b2031a013c00d000615b42b280c709b2009c2eb80810155009e00884ed09d6151c00684d906be026a006c01100060c3c27584ed09e20034013806b009e014403c802f143a31fc45c88c518e20744664849b11b500be013804f002201e4001830f001a01dc27684eb00fa011c076805506ea013402e805102c20654037802e808f12640234077804e013402e801100f201440278003061e310467d811900ee0dd40768055049d01de013800d00ce00640518096804f320c0618003061e01dc0768329001a009a04bc01102c2057c0378bd880ef00346568162804f004403781d4801b0044001830f004e013c02880790186025c1ba80ed19060154006829900ed025e0138097018e13540528003008e0e045f28097004e031c00880790aca15b403380510aea012c26a83bd00da0fdc05085d8814b15b4028857500960ef430686010d6a004403c804d1882300c67d8b231a25011e00884eb09da216c42a852110a1009e6568c83014a15b4063809709aa0d6c2b2802707e20f842ec80e508ca11e41358505008e000c18784eb09da34543f384d11e8e2dfa013c003061e15d42b284ed09de02bc78d8027015e0fac001830f01da0dd426a835b09d613b4061847906520e340f5800d05320cdc68a87e718c2134407e40af89aa15d41ad800308ca02ac1c08be507ba40fc2b840ab802202ac7d140a59906025c00884ed09d6151c2b280c7224e3114072907103d615b45f8854309aa011c306800309de17e42328673001a0e04052849d0e5d02965f083291ad50036006800319fa16dc66c4097818e13b4277809708ca411204bc09700060c3c180856d0aca029463f8c7706f6175c055c01109da13ac08f8afd07822c12052c00d012e000c04084bf0ada15942eb8003061e0d04180801109d613b468c8d07023e004400184eb09da0dec0528afd160a1c9c1e08713077633ea04bc011018e15b4275856509da449c04b40a586f60f52050c04f09d613c479f8076812f17742a3408186f6341a03bc003061e13ac27684d1070d00d63f188db024a208a008c081018e01dc09c80a50002183c05782bf051a3a5406c835b0c0215b42bb84eb0aca13c42fc80a10cd206642a28011012e4474438804d042e09340be80ab0069028605780c70c02183c27584ed0bf2028433440af85ea01de03b803b00ee02bc3078001016208cc31d40b180ee19c2057c1d50aa901de06380c3026a11a405784f301fe044c06180c7015e13cc14b807709da13bc0408469208a332c02e8003014a02cc19c829b05020c3c2ba85650722194c30084eb0be6025c20c85c7016207d4644815f17ad02ce63a815f17b502c600180370d421bf415c8cb719161b62057c0c30d3619fa055c56d0aea1c041de800101fe02ca052c08100060c3c2b28a130602058a050c28d041a428204cc20d0519023625484ab10c5021625f84b7002902063038477019501fe247849b115901f632488b50a4222e203cc06d00d61e3a03bc07718d6046c61440778232048c61940738b9e0782037c00105d204a2029c0d91d7900ee17680a0805f093c66e402980f201f461040279d960cc200bc64f089a044422780510556063a005c2d300e206f41a9802e8003002c17c80008017009c00b800b000202a4875862d19b6039a005c00b005211a40134029804e05ec0054027800200a46a28027207500a682880278076002c01480270002014c046864f03023f1c093403b80160004013802900763eec066805385e2) (ReplayFast.packedGroup 6 0x2442029c0450315010e11e827080670bd47f180430065012e000862f0251010e17c880c806f012c0598eac806b084c04c402982a6053c695401185e600dc134826d05f6004409a803500d20d5c1af8569008600a484f4043806e09b417d8269002204d4034803506ae403c1c5847502c500de01b8043010a0512021c03705f6137c0a24031800218d409d8055000218d42118409027601141538303083a014c02b800105ce010c7d4803080af058c1c5905d05ea00c2029c1391216036421682470079012e74283190b423ab41c8835d1f79000e08a8002808b18bc000404180820afc01b830500de18d4054806d033a19bc334828b0146115c23386370c9a3f4420a8097048208b40e3802b0936029c0b1848f156a011416c894080830afc0208e9b1eb602a401580a7006e0afc02086351eb600ac334864d05a202a424d80bd00a602b4025807d1569012e5438a2b154e038454d40458b76177c1df876f066a12f4380868d0f263a2402283a90a2a15e454340458a7a1c3404940418a6a3d6c168804501523d6c00a82d10096126c29a852d0b761474029837700822d9c45584a90e11014e2dd87531dd63a243ca88ab221e149a025c04b009f3d6c00a404b8936123c0548a5c808b02a4022805f14f5011628e80450ea60ddc02f8bc4808b3a24455805f1599010628e8535074900fe09780f2806f09bc1368037007b11ec23e801a806f0bec17b866f0baa11fc137826d007a00dc015403d80960204337403785ee2032014c59b0711009601282dd21fd009648682e514550086406902a8033128416c8056802f125448e400f86323ab42d0901d00c5001600780050061003e002816f0bd9001603380cb1b8a038c04e80211cae036400b8131000a003c81c835b0186006c00c81071c8a0aa47158201004e3f44000400f813a008472b80d9002e04c40658dc51cb200f40f680b91ca6135c1a79079074e014c1fa859b0119001636186fd001e396404e80211cae0364098835b003607ac0658dc50186005c81c86270ca633a400c8e45056e0ae415482811c5602843268004801f1af40078d73004a393c35380211cae054c6a6903f007e0dd40628e52804b008472b80af02a63532007c0cb1b8a038c04e80211cae03640988089006e016c05b80bb1a9a38e4027800f1c9e0d541c2825100363e0c014802501e20c6a007c0211cae0274098804f1cbe1b0c37e86bd019637140078e2b008a394c1a780411c8a0aa47b940458a120292007c09d0042395c06c813101963714022850504060d3c7298307014a003c2838086806f02240658dc5023a1b0435e80e3013a008472b80d90262011402c8e39009e397c6bf8e170412006c1aa834f1c9e394c01b8307014a018400785071c56021e0d381e480b3032c6e2811d0d6202740108e5701b204c402280591c56030472f834b03fa35fc2b080871c2e393c0e48d4c8043005c0668e5d0986005200bc09d002e008404d80c920ad026e00b8e4f004239641a180cb1b8a37840668e5d094a008472c80cd09823972033cde102de0272010c4170d0e11a40bd4017882a008406580cd089a044472e8e59013a1a1c260801705a6031c19681630632342407b401782221a1c06880170891008606580cd089a0d34184809d19d2027c6a680d109b60e141288f8308160c6c06380230042168c033809a813f027c0a98de0813f027409880cb019a113426d80d9098e07ac25f8e59084e371482b816d018e3c2c6b983d7016e04140e5834b1fa2027c72f40cd82fa027604e803b8d3600ea065c17503020272064c6351e61030e08d82f91c8902d613e828c81670d741ed801a815f0e1481f40a583da1b14218824a80fb1dbc2458a8c800f02bc25f80151316001c787900b1311001e05289850c723c3c4c480070f2e1e54351872b080a18b450b8cab1305001e00380a50c7243c44bf400792f6001c03e81bb150d01f6003897b014a261478789890a4602ac7f089790b0e25b403e877d200218bc4af407d8a4612d42d68ee70e720ec42e6831d077e43dc226817309b9001e4c2807d130202940038797071e25fa003cf0f131218b420280a50a46260421386a31dce1ce41d88feb0e3625e47eb8dcd1306001c761407d92f63c3c4c4867d150e1944202862d018601f2057c981091e25fa052c987014a02bc24d8980815f12fc00a851b130d029605489888013002405a40a38012029203cc00900f1027e0048136812b002404a40978012103a046c0090191020e004830c80ff0024133406f8012068a036c009033101a600482fc8073002401c40678012025a031c00907190146004837c809f002406d404d8012098a025c00906d1010600480d6806b00241b2402d80120d6200fc00906790076004802c80370024041401983ba002602580510082013c1da80350036006400e801f00c615f443f806700960144020804f076a0134004802b00d239c466d83ca8013012c0288041009e0ed402684bf0011019e026808c80c7013c0208062809f012c000804d010a00ac0208051097a08647b3807e809b019c0d0804b00ce12dc026804f0321019e10b806f1fc601fc020804b00a21aac324886901660e5a020c04f006a0104033806d09ae033c17a868880db019c020803500da027c000817d09ea3d9a033c0670252085c03f802a80cf))) (q (q (ReplayFast.packedGroup 5 0x640038045009e003400980630c2e447c3c18ea1092a0482006c00b017d001e2d68017001e027c0158025000e015c48f851911f1001e2c285ad001a001c514825f0c8a140c2094025813e009404390cd01190096007805a802f002c05f801300b201dc012812d05ca005a02cc0130146097c02b812d00b100660058019017e004c03385ad00be04b402b825f001a028a02fc00704be01d200cc2bf097e002c05f8f5b00be006c004817502f205f47ae83110031017e16880670b5a017c12f800721de0034044405f80ae191478287931d1201d410288ab00bd019e24d806380c6097c034400f8a360052001c003001d0106020800e80cb01c4007406180f2003a028c0b1001d0126024800e805f00bc007404d8122003a01fc5c7007d010e037800e807b01b400740398446003a01bc265001d00c62ce800e805b166c007401f813a042c03e401d897e017400a400f801e125400e400f9562296c00e8b9305ba435424e861d1702003c573401b80160c12007c0011d1e0714742820d0632168400786e5083a1824204801f06be00b4756839101aa023c01e801b092e11e4764859e801f3a3c0e28e85041a18c407f8101005a003c01b401d80ca007425b8067003a06e40528658803b018402a848f0125004631a8f5d026a01ca005c2f305f6010c14a80d30ba2004417b8001006218d47e88101001618a423d80388017002c042804a8017000417982f700220bec021829500620a3413d80b50ba2040400586cd011635d47d0903f003a014404183270099002e17d82f300860a5403f80d30016012a03fc4bf09be119400a404385e60bec2f682f3000a0bec34d82ec806308240214009834200c40138001033a0be409c82f500120a2a018cfb706ae009c018407b857e0002039c64d012a19a202ec4652229004e02e8097092a004a02ec05d04be272c04089750b5a08fc003405d80ba0bcc05f405d800a089c02e405184fa09ec028830900fd014e0aa81611ba1009e013807b0262014c0d2848280a7009c23b841501b203441c5809a804f0bec0d0802b000205d417c817d02f2009c05f81430936028404c8052803302fc00280190285009e75282f51fa20a3413d802700e50116022913a804b0114012405d808a0172052c04514e9019602280648147011407d40a1808a029a04fc0450d2d02760228690813701140b14099808a082a04bc04512ad024e0228ba8811b01145334089808a25da043c0451579020602289c880fb01144db4069808a2732033c0451791018e022895a80c301145c8405f808a23ea02dc045128d01660228924805300a46c681651a69015e0228915092a) (ReplayFast.packedGroup 3 0xbe401780168027000c02a80330ba1004601480038006004c004c03300120042009c1a10007000c04284df0156000e0098007002a40ac0258019032212f40018007002a00648158051032100660098fa10096001c0328000802b01ac0254013a0a2068401980270023001c025807b007a19ba003c007097e0054003805d0342001e003804a800b014c00240078022000400780068023004403d801a802301ec009802105f60004019819d02f205f4003802700220c44023866f1d8e00d401f80178e02051a009c001057e006c000822b1d2a0024784400f85ce0002006c03100160b9c01c801b006e018402484e4800f)) (q (ReplayFast.packedGroup 2 0x10400f4011800a0034266800a801b0624001400b800a0074000804b1eb600aa004c0050bda001401d8002800b05bc001c007000a00240008003001a06840044003800e0024021800280130024001400580060bd4002400380060b6a002c011000a004c0be90470046001c7c1802d1f4200cc0ba800b009a) (ReplayFast.packedGroup 1 0x200140068325001500060008005003a0052000c0110012003c00190990002001400e8007129a40ea003c01d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23246 : (runProg 6 (evenMask 217) (s23246,get4 s23246 0) p23246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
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
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h95 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4303,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R Z5391 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),Z6090,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4590 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1288,(R (R Z5524 u93 93) u109 109),Z1288,Z1288⟩,⟨Z2287,(R (R Z6345 u64 64) u128 128),Z2287,Z2287⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 Z482 106),Z5076,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1646 96),Z5696,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2609,Z6654,Z2609,Z2609⟩,Z3591⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R (R Z5228 u87 87) u93 93),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u46 Z1942 46),(R Z5824 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2753,Z7038,Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4362 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R Z5416 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2186 106),Z6162,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2955 57),Z7576,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4632 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1337,(R Z5552 u93 93),Z1337,Z1337⟩,⟨Z2402,Z6406,Z2402,Z2402⟩,Z3351⟩,⟨⟨(R u4 Z560 4),(R Z5109 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨Z2668,Z6732,Z2668,Z2668⟩,Z3683⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5282 u87 87),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1998,(R Z5842 u127 127),Z1998,Z1998⟩,⟨(R u117 Z2785 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3954⟩⟩,⟨⟨⟨Z88,(R Z4416 u93 93),Z88,Z88⟩,⟨Z1118,(R Z5457 u91 91),Z1118,Z1118⟩,⟨Z2224,Z6226,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4672 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),(R Z5574 u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 Z2455 46),Z6486,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3427⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5170 u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u4 Z1831 4),(R Z5751 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,(R (R Z6805 u64 64) u128 128),Z2707,Z2707⟩,Z3739⟩,⟨⟨Z895,(R Z5305 u87 87),Z895,Z895⟩,⟨Z2032,Z5866,Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4184⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4518,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1208 u32 32),(R Z5488 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2267,(R (R Z6290 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3092,(R (R Z7816 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z389 1),Z4714,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1518,Z5678,Z1518,Z1518⟩,⟨(R (R Z2504 u110 110) u128 128),Z6548,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3538⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z5200 u87 87) u109 109),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1871,(R Z5806 u127 127),Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z6934,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5333 u93 93),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2064,Z6018,Z2064,Z2064⟩,⟨(R Z2911 u128 128),(R (R Z7361 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4246 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4314 u91 91) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R (R Z5396 u109 109) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6106,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4598,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1305,(R Z5528 u93 93),Z1305,Z1305⟩,⟨Z2321,Z6354,Z2321,Z2321⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z515 u15 15),Z5086,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5701 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6672 u64 64) u128 128),Z2623,Z2623⟩,Z3596⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z5233 u87 87) u93 93),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R Z1971 u110 110),(R Z5828 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2757 53),Z7058,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4367 u91 91) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R (R Z5424 u91 91) u93 93),Z1087,Z1087⟩,⟨Z2191,Z6174,Z2191,Z2191⟩,⟨(R u121 Z2976 121),Z7594,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z281,(R Z4639 u109 109),Z281,Z281⟩,⟨Z1349,(R (R Z5558 u93 93) u127 127),Z1349,Z1349⟩,⟨Z2407,Z6426,Z2407,Z2407⟩,Z3359⟩,⟨⟨(R u68 Z574 68),(R Z5130 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1799,(R Z5727 u109 109),Z1799,Z1799⟩,⟨Z2677,Z6745,Z2677,Z2677⟩,Z3692⟩,⟨⟨(R u1 Z814 1),(R (R Z5288 u87 87) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2009,Z5848,Z2009,Z2009⟩,⟨(R u117 Z2789 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4478,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R (R Z5473 u91 91) u109 109),Z1124,Z1124⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R (R Z7722 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4682,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1470 u31 31),(R Z5582 u93 93),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2461,Z6494,Z2461,Z2461⟩,Z3471⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5177 u127 127),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u4 Z1837 4),(R Z5792 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2714,(R (R Z6838 u64 64) u128 128),Z2714,Z2714⟩,Z3775⟩,⟨⟨Z903,(R Z5310 u87 87),Z903,Z903⟩,⟨Z2040,(R Z5871 u127 127),Z2040,Z2040⟩,⟨Z2871,(R (R Z7291 u64 64) u128 128),Z2871,Z2871⟩,(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4528,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1223 96),(R (R Z5493 u91 91) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2271 106),Z6302,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3100 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4726 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1539 96),(R Z5684 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6568 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3563⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z5206 u87 87),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u53 Z1888 53),Z5811,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3829⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5339 u93 93) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2070,Z6030,Z2070,Z2070⟩,⟨(R u57 Z2920 57),Z7399,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4340 u91 91) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z5403,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2166 106),Z6126,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2944 121),Z7512,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4616,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1315,(R Z5533 u93 93),Z1315,Z1315⟩,⟨(R u46 Z2356 46),Z6374,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u79 Z532 79),(R (R Z5094 u91 91) u109 109),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1734 u42 42),(R Z5706 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,(R (R Z6688 u64 64) u128 128),Z2649,Z2649⟩,Z3633⟩,⟨⟨(R u79 Z753 79),(R Z5256 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1975 u110 110),(R Z5833 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2761 53),Z7071,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4394 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R (R Z5446 u91 91) u109 109),Z1098,Z1098⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7641,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4648 u109 109) u127 127),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1394,(R (R Z5562 u93 93) u109 109),Z1394,Z1394⟩,⟨Z2415,Z6442,Z2415,Z2415⟩,Z3386⟩,⟨⟨(R u68 Z583 68),Z5146,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1814,(R (R Z5731 u109 109) u127 127),Z1814,Z1814⟩,⟨Z2693,Z6769,Z2693,Z2693⟩,Z3725⟩,⟨⟨(R u65 Z851 65),(R Z5292 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2021,Z5855,Z2021,Z2021⟩,⟨(R u53 Z2810 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4492,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R Z5478 u91 91),Z1128,Z1128⟩,⟨Z2239,Z6254,Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z7751,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4690 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1500,Z5656,Z1500,Z1500⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,Z3491⟩,⟨⟨(R u14 Z660 14),(R Z5186 u127 127),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u68 Z1853 68),Z5796,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2718,(R (R Z6882 u64 64) u128 128),Z2718,Z2718⟩,Z3784⟩,⟨⟨Z913,(R Z5318 u91 91),Z913,Z913⟩,⟨Z2053,Z5966,Z2053,Z2053⟩,⟨Z2895,(R (R Z7306 u64 64) u128 128),Z2895,Z2895⟩,(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4540,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1231 u87 87),(R Z5500 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2275,Z6318,Z2275,Z2275⟩,⟨(R Z3104 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4732 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5688,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩,⟨⟨(R u79 Z735 79),(R (R Z5215 u87 87) u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u117 Z1909 117),(R Z5816 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z6998,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3841⟩,⟨⟨(R u4 Z978 4),(R Z5362 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2076,Z6044,Z2076,Z2076⟩,⟨(R u57 Z2928 57),Z7423,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4350 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R Z5411 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2182 106),Z6148,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2948 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4624 u109 109),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1328,(R Z5539 u93 93),Z1328,Z1328⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6394,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3331⟩,⟨⟨(R u4 Z551 4),(R Z5103 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u106 Z1755 106),Z5719,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,(R (R Z6710 u64 64) u128 128),Z2661,Z2661⟩,Z3641⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5267 u87 87) u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1984,(R (R Z5837 u109 109) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z7092,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4402 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R Z5452 u91 91),Z1108,Z1108⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4656,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),(R Z5566 u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2436 79),Z6454,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3420⟩,⟨⟨(R u68 Z590 68),(R Z5164 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1822 4),(R Z5737 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z6783,Z2700,Z2700⟩,Z3732⟩,⟨⟨Z885,(R (R Z5297 u87 87) u127 127),Z885,Z885⟩,⟨Z2027,Z5860,Z2027,Z2027⟩,⟨(R u53 Z2820 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4502,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R (R Z5482 u91 91) u109 109),Z1182,Z1182⟩,⟨Z2248,Z6274,Z2248,Z2248⟩,⟨(R Z3074 u64 64),(R (R Z7762 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4702,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u14 Z1508 14),(R Z5662 u127 127),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2498,(R (R Z6530 u64 64) u128 128),Z2498,Z2498⟩,Z3505⟩,⟨⟨(R u14 Z664 14),(R Z5191 u127 127),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u68 Z1860 68),(R Z5801 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6910,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3797⟩,⟨⟨Z917,(R (R Z5326 u91 91) u127 127),Z917,Z917⟩,⟨Z2059,Z5990,Z2059,Z2059⟩,⟨(R Z2907 u128 128),Z7325,(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4549 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R (R Z5507 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2281 106),Z6330,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z440,(R Z5066 u87 87),Z440,Z440⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5692 u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2582,Z6642,Z2582,Z2582⟩,Z3583⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R (R Z5223 u87 87) u93 93),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1931,(R Z5820 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩,⟨⟨(R u4 Z986 4),Z5383,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2080,Z6058,Z2080,Z2080⟩,⟨(R u121 Z2932 121),Z7450,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4306,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R Z5393 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2100 57),Z6094,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z7480,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4592 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1299,(R Z5525 u93 93),Z1299,Z1299⟩,⟨Z2293,(R (R Z6346 u64 64) u128 128),Z2293,Z2293⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z487 u78 78),(R Z5080 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1649 96),(R Z5697 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2610,Z6662,Z2610,Z2610⟩,Z3593⟩,⟨⟨(R u79 Z744 79),(R (R Z5229 u87 87) u93 93),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1954,(R Z5825 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z7042,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4364 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5417 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6166 u64 64) u128 128),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2973 121),Z7578,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4634 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1338,(R Z5553 u93 93),Z1338,Z1338⟩,⟨Z2403,Z6410,Z2403,Z2403⟩,Z3353⟩,⟨⟨(R u4 Z563 4),(R Z5112 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1787,(R Z5724 u127 127),Z1787,Z1787⟩,⟨Z2671,Z6733,Z2671,Z2671⟩,Z3684⟩,⟨⟨(R u96 Z803 96),(R Z5283 u87 87),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2003,Z5843,Z2003,Z2003⟩,⟨(R u117 Z2786 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3958⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4418 u93 93) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,(R Z5460 u91 91),Z1119,Z1119⟩,⟨Z2225,(R (R Z6230 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z7694,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4674,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R Z5575 u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2456 46),(R (R Z6489 u64 64) u128 128),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3428⟩,⟨⟨(R u14 Z653 14),(R (R Z5171 u109 109) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1833 4),(R Z5752 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,Z6806,Z2709,Z2709⟩,Z3741⟩,⟨⟨Z897,(R (R Z5306 u87 87) u127 127),Z897,Z897⟩,⟨Z2033,(R Z5867 u127 127),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z7254,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4520,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1219 96),(R Z5489 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2268 u42 42),Z6294,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3094,(R (R Z7817 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z398 1),(R Z4718 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u14 Z1519 14),(R Z5680 u109 109),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2505 u128 128),Z6552,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3540⟩,⟨⟨(R u14 Z669 14),(R Z5201 u87 87),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u53 Z1874 53),Z5807,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩,⟨⟨(R Z966 u87 87),(R Z5334 u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2065,Z6022,Z2065,Z2065⟩,⟨(R u57 Z2914 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4248 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4322 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z5399,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2123 121),Z6110,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z7494,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4608,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,(R Z5529 u93 93),Z1310,Z1310⟩,⟨(R u46 Z2350 46),Z6358,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3209 u110 110)⟩,⟨⟨Z517,(R Z5087 u127 127),Z517,Z517⟩,⟨(R u65 Z1698 65),Z5702,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6678,Z2634,Z2634⟩,Z3613⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R Z1972 u110 110),(R Z5830 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2758 53),Z7065,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4368 u91 91) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5429 u91 91) u93 93),Z1088,Z1088⟩,⟨Z2193,Z6176,Z2193,Z2193⟩,⟨(R u121 Z2977 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4642 u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1363 u31 31),(R (R Z5559 u93 93) u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2409,Z6428,Z2409,Z2409⟩,Z3375⟩,⟨⟨(R u68 Z577 68),Z5131,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1802,(R Z5728 u109 109),Z1802,Z1802⟩,⟨Z2681,(R (R Z6747 u64 64) u128 128),Z2681,Z2681⟩,Z3696⟩,⟨⟨(R u65 Z840 65),(R (R Z5289 u87 87) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2010,(R Z5849 u127 127),Z2010,Z2010⟩,⟨(R u53 Z2807 53),Z7160,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4482 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R Z5474 u91 91),Z1125,Z1125⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨(R u57 Z3015 57),(R (R Z7731 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4683,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1471 u31 31),(R Z5584 u93 93),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u46 Z2465 46),Z6502,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3472⟩,⟨⟨(R u14 Z657 14),Z5181,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1838 4),(R Z5793 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z6845,Z2715,Z2715⟩,Z3776⟩,⟨⟨Z905,(R (R Z5311 u87 87) u127 127),Z905,Z905⟩,⟨Z2044,Z5954,Z2044,Z2044⟩,⟨Z2878,(R (R Z7292 u64 64) u128 128),Z2878,Z2878⟩,(R (R Z4198 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4530,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,(R Z5494 u91 91),Z1224,Z1224⟩,⟨(R u106 Z2272 106),Z6306,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3101 u128 128),Z7834,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4727 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1541 96),(R Z5685 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6602,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3566⟩,⟨⟨(R u79 Z732 79),(R (R Z5207 u87 87) u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u117 Z1900 117),Z5812,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3830⟩,⟨⟨Z970,(R Z5355 u109 109),Z970,Z970⟩,⟨Z2071,Z6034,Z2071,Z2071⟩,⟨(R u57 Z2921 57),Z7400,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4342 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z5406,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2176 106),Z6130,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2945 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4618 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1317,(R (R Z5534 u93 93) u109 109),Z1317,Z1317⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6378,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z543 u91 91),(R Z5095 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1738 u42 42),(R Z5707 u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,Z6702,Z2658,Z2658⟩,Z3635⟩,⟨⟨Z758,(R (R Z5260 u87 87) u109 109),Z758,Z758⟩,⟨(R Z1976 u110 110),(R (R Z5834 u109 109) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2762 53),Z7072,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4396 u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,(R Z5447 u91 91),Z1100,Z1100⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z330 u87 87),Z4650,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1398,(R (R Z5563 u93 93) u109 109),Z1398,Z1398⟩,⟨Z2418,(R (R Z6446 u64 64) u128 128),Z2418,Z2418⟩,Z3390⟩,⟨⟨(R u68 Z586 68),(R Z5157 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1815,Z5733,Z1815,Z1815⟩,⟨Z2694,Z6776,Z2694,Z2694⟩,Z3726⟩,⟨⟨Z859,(R Z5293 u87 87),Z859,Z859⟩,⟨Z2024,(R Z5856 u127 127),Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4494,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,(R Z5479 u91 91),Z1135,Z1135⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨Z3052,(R (R Z7753 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z372 68),(R Z4692 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1505,Z5659,Z1505,Z1505⟩,⟨(R Z2479 u64 64),Z6514,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3495⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5187,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u68 Z1854 68),Z5797,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨Z914,(R (R Z5319 u91 91) u109 109),Z914,Z914⟩,⟨Z2055,Z5970,Z2055,Z2055⟩,⟨Z2901,(R (R Z7319 u64 64) u128 128),Z2901,Z2901⟩,(R (R Z4222 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4543,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,(R (R Z5502 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2278,Z6320,Z2278,Z2278⟩,⟨Z3105,(R (R Z7842 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5059 u87 87) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5689,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2560,(R (R Z6628 u64 64) u128 128),Z2560,Z2560⟩,Z3577⟩,⟨⟨(R u79 Z736 79),(R (R Z5218 u87 87) u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u117 Z1913 117),(R Z5817 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩,⟨⟨(R u4 Z980 4),(R Z5365 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2077,Z6046,Z2077,Z2077⟩,⟨(R u57 Z2929 57),Z7428,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4352 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z5412,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6150,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2950 57),(R (R Z7565 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z251,(R Z4626 u109 109),Z251,Z251⟩,⟨Z1331,(R Z5540 u93 93),Z1331,Z1331⟩,⟨(R u46 (R u14 Z2364 14) 46),(R (R Z6398 u64 64) u128 128),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,Z3335⟩,⟨⟨(R u4 Z554 4),(R Z5106 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨Z2665,Z6716,Z2665,Z2665⟩,Z3644⟩,⟨⟨(R u79 Z791 79),(R (R Z5277 u87 87) u109 109),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1986,Z5838,Z1986,Z1986⟩,⟨(R u117 Z2782 117),Z7093,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4406 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1110,(R (R Z5453 u91 91) u127 127),Z1110,Z1110⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨(R u57 Z3001 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4666,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),(R Z5568 u93 93),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u79 Z2445 79),Z6466,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3422⟩,⟨⟨(R u68 Z592 68),(R Z5165 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1825 4),(R Z5746 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z6790,Z2701,Z2701⟩,Z3735⟩,⟨⟨Z887,(R Z5299 u87 87),Z887,Z887⟩,⟨Z2028,(R Z5861 u127 127),Z2028,Z2028⟩,⟨(R u53 Z2821 53),Z7227,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4504,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1183,(R (R Z5484 u91 91) u109 109),Z1183,Z1183⟩,⟨Z2252,Z6282,Z2252,Z2252⟩,⟨(R Z3075 u64 64),Z7766,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4704,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1509,(R Z5672 u109 109),Z1509,Z1509⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6532 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3527⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z5192 u127 127),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u68 Z1862 68),Z5802,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨Z935,(R Z5328 u93 93),Z935,Z935⟩,⟨Z2060,Z6002,Z2060,Z2060⟩,⟨Z2908,Z7341,Z2908,Z2908⟩,(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4550 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R (R Z5508 u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2282 106),Z6338,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u14 Z452 14),(R Z5071 u87 87),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5693,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2585,Z6646,Z2585,Z2585⟩,Z3585⟩,⟨⟨(R u79 Z740 79),(R (R Z5224 u87 87) u93 93),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u46 Z1935 46),(R Z5821 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2750 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3861⟩,⟨⟨(R u4 Z987 4),Z5388,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2081,Z6074,Z2081,Z2081⟩,⟨(R u121 Z2933 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4308,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z5394 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z175,Z4594,Z175,Z175⟩,⟨Z1300,(R Z5526 u93 93),Z1300,Z1300⟩,⟨(R u46 Z2299 46),(R (R Z6348 u64 64) u128 128),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R Z3206 u128 128)⟩,⟨⟨Z493,Z5082,Z493,Z493⟩,⟨(R (R u96 Z1658 96) u128 128),Z5698,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2611,Z6666,Z2611,Z2611⟩,Z3594⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R (R Z5231 u87 87) u93 93),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1963,(R Z5826 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4365 u91 91) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5419 u91 91) u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6168 u64 64) u128 128),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2974 121),Z7586,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4637 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1339,(R Z5556 u93 93),Z1339,Z1339⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,Z3355⟩,⟨⟨(R u4 Z564 4),(R Z5113 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,(R Z5725 u109 109),Z1789,Z1789⟩,⟨Z2673,Z6736,Z2673,Z2673⟩,Z3689⟩,⟨⟨(R u96 Z804 96),(R (R Z5285 u87 87) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2004,Z5845,Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z7134,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3963⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4470,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R Z5462 u91 91),Z1122,Z1122⟩,⟨Z2230,(R (R Z6232 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z3012 57),(R (R Z7696 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4676,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1444 u91 91),(R Z5579 u93 93),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u46 Z2458 46),(R (R Z6490 u64 64) u128 128),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3430⟩,⟨⟨(R u14 Z654 14),Z5174,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u4 Z1834 4),(R Z5789 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,Z6808,Z2710,Z2710⟩,Z3756⟩,⟨⟨Z899,(R Z5308 u87 87),Z899,Z899⟩,⟨Z2036,(R Z5868 u127 127),Z2036,Z2036⟩,⟨(R (R Z2857 u87 87) u127 127),(R (R Z7256 u64 64) u128 128),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4522 u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1221,(R Z5490 u91 91),Z1221,Z1221⟩,⟨(R u106 Z2269 106),Z6298,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3098,(R (R Z7822 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u14 Z1520 14),(R Z5681 u109 109),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6558,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3548⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z5202 u87 87),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u53 Z1879 53),Z5808,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩,⟨⟨(R Z967 u91 91),(R Z5337 u93 93),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2066,(R (R Z6026 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u57 Z2917 57),(R (R Z7396 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4250 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4328 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z5401,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2125 121),Z6112,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4610,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,(R Z5530 u93 93),Z1311,Z1311⟩,⟨(R u46 Z2351 46),Z6362,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z518 u15 15),(R (R Z5088 u91 91) u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1706,(R Z5704 u127 127),Z1706,Z1706⟩,⟨Z2635,Z6682,Z2635,Z2635⟩,Z3620⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R Z5250 u87 87) u109 109),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z1973,(R (R Z5831 u109 109) u127 127),Z1973,Z1973⟩,⟨(R u53 Z2759 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4374 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1090,Z1090⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7622 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4644 u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1364 u31 31),(R (R Z5560 u93 93) u109 109),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2412,Z6430,Z2412,Z2412⟩,Z3382⟩,⟨⟨(R u68 Z580 68),Z5132,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1808,(R Z5729 u109 109),Z1808,Z1808⟩,⟨Z2684,(R (R Z6763 u64 64) u128 128),Z2684,Z2684⟩,Z3719⟩,⟨⟨(R u65 Z843 65),(R (R Z5290 u87 87) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2012,Z5850,Z2012,Z2012⟩,⟨(R u53 Z2808 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4486,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,(R Z5476 u91 91),Z1126,Z1126⟩,⟨Z2237,Z6246,Z2237,Z2237⟩,⟨(R u121 Z3027 121),(R (R Z7732 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4686,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1472,(R (R Z5586 u93 93) u127 127),Z1472,Z1472⟩,⟨(R u46 Z2467 46),Z6506,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3488⟩,⟨⟨(R u14 Z658 14),(R Z5182 u127 127),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u68 Z1848 68),(R Z5794 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,(R (R Z6847 u64 64) u128 128),Z2716,Z2716⟩,Z3778⟩,⟨⟨Z908,(R (R Z5312 u87 87) u127 127),Z908,Z908⟩,⟨Z2047,Z5958,Z2047,Z2047⟩,⟨(R Z2880 u64 64),Z7297,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4532,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),(R Z5495 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2273,Z6308,Z2273,Z2273⟩,⟨Z3102,(R (R Z7836 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z424 65),(R Z4729 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1544,(R (R Z5686 u109 109) u127 127),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6606,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩,⟨⟨(R u79 Z733 79),(R (R (R Z5208 u87 87) u91 91) u93 93),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u117 Z1903 117),Z5814,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z6976,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3835⟩,⟨⟨(R u4 Z973 4),Z5359,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2072,Z6038,Z2072,Z2072⟩,⟨(R u57 Z2922 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4344 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R Z5407 u127 127),Z1018,Z1018⟩,⟨(R u106 Z2177 106),Z6142,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2946,Z7528,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z219 65),(R Z4620 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1320,(R Z5535 u93 93),Z1320,Z1320⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6380,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,(R Z3237 u31 31)⟩,⟨⟨Z546,(R Z5100 u91 91),Z546,Z546⟩,⟨(R u106 Z1743 106),(R Z5717 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,(R (R Z6706 u64 64) u128 128),Z2659,Z2659⟩,Z3637⟩,⟨⟨(R u14 Z771 14),(R Z5261 u87 87),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1977,(R Z5835 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2763 53),Z7079,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4398 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R Z5449 u91 91),Z1101,Z1101⟩,⟨Z2210,Z6196,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7649,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z334,Z4652,Z334,Z334⟩,⟨(R Z1415 u32 32),(R (R Z5564 u93 93) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2432,(R (R Z6448 u64 64) u128 128),Z2432,Z2432⟩,Z3413⟩,⟨⟨(R u68 Z587 68),Z5158,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1816,Z5734,Z1816,Z1816⟩,⟨Z2697,(R (R Z6778 u64 64) u128 128),Z2697,Z2697⟩,Z3727⟩,⟨⟨Z864,(R Z5294 u87 87),Z864,Z864⟩,⟨Z2025,Z5857,Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z7175,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4162⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4496,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1151 u31 31),(R (R Z5480 u91 91) u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2241,Z6266,Z2241,Z2241⟩,⟨Z3072,Z7756,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z373 68),Z4694,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u14 Z1506 14),Z5660,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2485,Z6522,Z2485,Z2485⟩,Z3501⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z5189 u127 127),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u68 Z1857 68),Z5798,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩,⟨⟨Z915,(R Z5320 u91 91),Z915,Z915⟩,⟨Z2056,Z5978,Z2056,Z2056⟩,⟨Z2904,Z7320,Z2904,Z2904⟩,(R (R Z4224 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4546,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),(R Z5504 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2279 106),Z6322,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7847 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5061 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5690,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2576,Z6630,Z2576,Z2576⟩,Z3579⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R Z5219 u87 87) u91 91),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z1924,(R Z5818 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3858⟩,⟨⟨(R u4 Z982 4),Z5371,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2078,Z6050,Z2078,Z2078⟩,⟨(R u121 Z2930 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4354 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z5414 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6158,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2951 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z264,(R Z4628 u109 109),Z264,Z264⟩,⟨Z1335,(R (R Z5541 u93 93) u127 127),Z1335,Z1335⟩,⟨(R u46 (R u14 Z2368 14) 46),(R (R Z6400 u64 64) u128 128),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3337⟩,⟨⟨(R u4 Z555 4),(R (R Z5107 u93 93) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1765,Z5721,Z1765,Z1765⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,Z3647⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5278 u87 87),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1990,Z5839,Z1990,Z1990⟩,⟨(R u117 Z2783 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3930⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4410 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R Z5455 u91 91),Z1114,Z1114⟩,⟨Z2221,Z6214,Z2221,Z2221⟩,⟨(R u57 Z3002 57),(R (R Z7677 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4668,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),(R Z5570 u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6470,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3424⟩,⟨⟨Z599,(R Z5166 u109 109),Z599,Z599⟩,⟨(R u4 Z1827 4),Z5748,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2703,(R (R Z6792 u64 64) u128 128),Z2703,Z2703⟩,Z3737⟩,⟨⟨Z888,(R Z5301 u87 87),Z888,Z888⟩,⟨Z2029,(R Z5862 u127 127),Z2029,Z2029⟩,⟨(R u53 Z2822 53),Z7242,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4178⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4506,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1185,(R (R Z5486 u91 91) u109 109),Z1185,Z1185⟩,⟨(R Z2264 u42 42),Z6284,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3086,(R (R Z7767 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z384,(R Z4706 u127 127),Z384,Z384⟩,⟨(R u14 Z1510 14),Z5675,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2502 u110 110),Z6542,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3530⟩,⟨⟨(R u14 Z666 14),(R (R Z5193 u87 87) u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1863 68),Z5804,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z6919,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩,⟨⟨Z938,(R Z5331 u93 93),Z938,Z938⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨(R Z2909 u128 128),(R (R Z7342 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4238 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4551 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R Z5521 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2284 106),Z6340,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z464 u42 42),(R (R Z5072 u87 87) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1643 96),Z5694,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2607,(R (R Z6650 u64 64) u128 128),Z2607,Z2607⟩,Z3586⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z5226 u87 87) u93 93),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1937,(R (R Z5822 u109 109) u127 127),Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3862⟩,⟨⟨(R u4 Z989 4),(R Z5389 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2082,Z6078,Z2082,Z2082⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4310 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5395 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),(R (R Z7487 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4596,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,(R Z5527 u93 93),Z1302,Z1302⟩,⟨Z2306,Z6350,Z2306,Z2306⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z514 u15 15),Z5084,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u1 Z1663 1),Z5699,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6670 u64 64) u128 128),Z2613,Z2613⟩,Z3595⟩,⟨⟨(R u79 Z746 79),(R (R Z5232 u87 87) u93 93),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1966,(R (R Z5827 u109 109) u127 127),Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z7053,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4366 u91 91) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1076,Z1076⟩,⟨Z2189,Z6170,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7587 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4638 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1340,(R Z5557 u93 93),Z1340,Z1340⟩,⟨Z2406,Z6422,Z2406,Z2406⟩,Z3357⟩,⟨⟨(R u4 Z566 4),(R (R Z5114 u93 93) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1792,(R Z5726 u109 109),Z1792,Z1792⟩,⟨Z2675,Z6738,Z2675,Z2675⟩,Z3691⟩,⟨⟨Z811,(R (R Z5286 u87 87) u109 109),Z811,Z811⟩,⟨Z2008,(R Z5846 u127 127),Z2008,Z2008⟩,⟨(R u117 Z2788 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4472,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R (R Z5463 u91 91) u127 127),Z1123,Z1123⟩,⟨Z2233,Z6234,Z2233,Z2233⟩,⟨(R u57 Z3013 57),(R (R Z7711 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4678,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1469 u31 31),(R Z5581 u93 93),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2459,(R (R Z6492 u64 64) u128 128),Z2459,Z2459⟩,Z3469⟩,⟨⟨(R u14 Z655 14),Z5176,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u4 Z1836 4),(R Z5790 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2713,(R (R Z6828 u64 64) u128 128),Z2713,Z2713⟩,Z3758⟩,⟨⟨Z901,(R (R Z5309 u87 87) u127 127),Z901,Z901⟩,⟨Z2038,Z5869,Z2038,Z2038⟩,⟨Z2859,(R (R Z7282 u64 64) u128 128),Z2859,Z2859⟩,(R (R Z4194 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4524 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1222 96),(R Z5492 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2270 106),Z6300,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3099 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1537 96),(R Z5683 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6566 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3550⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5204 u87 87),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u53 Z1885 53),Z5809,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z6946,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3828⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5338 u93 93),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2067,(R (R Z6028 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u57 Z2918 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4252 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4336 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5402 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2164 106),Z6114,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2943 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4614,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,(R (R Z5531 u93 93) u127 127),Z1313,Z1313⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6364,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u79 Z526 79),(R Z5093 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨Z2639,(R (R Z6686 u64 64) u128 128),Z2639,Z2639⟩,Z3632⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z5255 u87 87),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R Z1974 u110 110),(R Z5832 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2760 53),Z7070,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R (R Z4392 u93 93) u109 109),Z35,Z35⟩,⟨Z1093,(R Z5443 u91 91),Z1093,Z1093⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨(R u121 Z2979 121),(R (R Z7631 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4646 u109 109) u127 127),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1367 u31 31),(R (R Z5561 u93 93) u109 109),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2413,Z6438,Z2413,Z2413⟩,Z3385⟩,⟨⟨(R u68 Z581 68),Z5136,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1813,(R Z5730 u109 109),Z1813,Z1813⟩,⟨Z2690,Z6764,Z2690,Z2690⟩,Z3721⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5291 u87 87) u109 109) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2013,(R Z5852 u127 127),Z2013,Z2013⟩,⟨(R u53 Z2809 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4134 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4490,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R Z5477 u91 91),Z1127,Z1127⟩,⟨Z2238,Z6250,Z2238,Z2238⟩,⟨(R u121 Z3028 121),(R (R Z7747 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4688,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1473 u31 31),(R Z5655 u109 109),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u46 Z2469 46),Z6510,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3489⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5185,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u68 Z1851 68),(R (R Z5795 u109 109) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,(R (R Z6873 u64 64) u128 128),Z2717,Z2717⟩,Z3780⟩,⟨⟨Z911,(R Z5315 u91 91),Z911,Z911⟩,⟨Z2052,Z5962,Z2052,Z2052⟩,⟨(R Z2881 u64 64),Z7304,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4210 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4538,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),(R (R Z5498 u91 91) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2274,Z6310,Z2274,Z2274⟩,⟨(R Z3103 u128 128),Z7840,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4730 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1551 u78 78) u93 93),Z5687,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3574⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R (R Z5210 u87 87) u91 91),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u117 Z1907 117),(R Z5815 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3837⟩,⟨⟨(R u4 Z976 4),Z5360,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2073,Z6042,Z2073,Z2073⟩,⟨(R u57 Z2927 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4346 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R u106 Z2178 106),Z6146,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2947 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z225,(R Z4622 u109 109),Z225,Z225⟩,⟨Z1326,(R Z5536 u93 93),Z1326,Z1326⟩,⟨(R u46 Z2362 46),Z6390,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3319⟩,⟨⟨(R u4 Z548 4),(R (R Z5101 u91 91) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1749 106),Z5718,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2660,(R (R Z6708 u64 64) u128 128),Z2660,Z2660⟩,Z3639⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5266 u87 87),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1982,(R (R Z5836 u109 109) u127 127),Z1982,Z1982⟩,⟨(R u117 Z2780 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4400 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5450 u91 91),Z1105,Z1105⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨Z2999,Z7650,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z335 4),Z4654,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u79 Z2434 79),Z6450,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3417⟩,⟨⟨(R u68 Z589 68),Z5163,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2699,Z6781,Z2699,Z2699⟩,Z3729⟩,⟨⟨Z882,(R Z5296 u87 87),Z882,Z882⟩,⟨Z2026,(R Z5859 u127 127),Z2026,Z2026⟩,⟨(R u53 Z2819 53),Z7191,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4498,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1155 u31 31),(R (R Z5481 u91 91) u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4698,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1507,Z5661,Z1507,Z1507⟩,⟨Z2489,Z6526,Z2489,Z2489⟩,Z3503⟩,⟨⟨(R u14 Z663 14),Z5190,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u68 Z1859 68),Z5800,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6902,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩,⟨⟨Z916,(R Z5325 u91 91),Z916,Z916⟩,⟨Z2058,Z5986,Z2058,Z2058⟩,⟨(R Z2906 u128 128),Z7321,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4228 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4548,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R (R Z5505 u91 91) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2280 106),Z6326,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7852 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z436,(R (R Z5065 u87 87) u109 109),Z436,Z436⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5691,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2581,Z6634,Z2581,Z2581⟩,Z3582⟩,⟨⟨(R u79 Z738 79),(R (R Z5220 u87 87) u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u46 Z1929 46),(R Z5819 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2748 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩,⟨⟨(R u4 Z984 4),(R Z5382 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2079,Z6054,Z2079,Z2079⟩,⟨(R u121 Z2931 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4358 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1043 53),Z5415,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6160,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2953 57),Z7567,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z270,(R Z4630 u109 109),Z270,Z270⟩,⟨Z1336,(R (R Z5551 u93 93) u109 109),Z1336,Z1336⟩,⟨Z2401,Z6402,Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u4 Z557 4),(R Z5108 u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1773,Z5722,Z1773,Z1773⟩,⟨Z2667,Z6731,Z2667,Z2667⟩,Z3651⟩,⟨⟨(R u79 Z793 79),(R Z5281 u87 87),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1995,Z5841,Z1995,Z1995⟩,⟨(R u117 Z2784 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3950⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4414 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R (R Z5456 u91 91) u109 109),Z1116,Z1116⟩,⟨Z2223,Z6222,Z2223,Z2223⟩,⟨(R u57 Z3003 57),(R (R Z7686 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4670 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1433 96),(R (R Z5571 u93 93) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2454,Z6482,Z2454,Z2454⟩,Z3425⟩,⟨⟨(R u14 Z609 14),(R Z5169 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u4 Z1828 4),(R Z5749 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,Z6803,Z2706,Z2706⟩,Z3738⟩,⟨⟨Z891,(R (R Z5302 u87 87) u127 127),Z891,Z891⟩,⟨Z2030,(R Z5865 u127 127),Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z7246,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4510 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1186,Z1186⟩,⟨(R Z2266 u42 42),Z6286,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3088,(R (R Z7768 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z387,(R Z4708 u127 127),Z387,Z387⟩,⟨(R u14 Z1517 14),Z5677,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6546,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3531⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5194 u87 87) u93 93),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u68 Z1864 68),Z5805,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩,⟨⟨Z940,(R (R Z5332 u93 93) u109 109),Z940,Z940⟩,⟨Z2062,Z6010,Z2062,Z2062⟩,⟨(R Z2910 u128 128),Z7359,(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4242 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4552 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5523 u93 93),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2285,Z6342,Z2285,Z2285⟩,Z3158⟩,⟨⟨(R u106 Z476 106),(R Z5074 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1644 96),Z5695,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2608,(R (R Z6652 u64 64) u128 128),Z2608,Z2608⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5227 u87 87) u93 93) u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u46 Z1939 46),(R Z5823 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2752 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3866⟩,⟨⟨(R u4 Z990 4),(R Z5390 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7476,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23246 ok23246)
