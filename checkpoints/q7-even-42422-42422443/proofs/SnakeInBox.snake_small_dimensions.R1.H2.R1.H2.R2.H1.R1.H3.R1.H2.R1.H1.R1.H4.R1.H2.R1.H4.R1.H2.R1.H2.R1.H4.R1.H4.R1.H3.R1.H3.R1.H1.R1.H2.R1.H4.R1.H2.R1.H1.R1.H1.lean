import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36285 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17114718431) (lf 1022431475360464928) (lf 90117)) (node (lf 7046766629) (lf 125353251864630) (lf 828752495148040212) (lf 7046766629)) (node (lf 5973286983) (lf 8264952087519248678956) (lf 5973286983) (lf 5973286983)) (node (lf 6510288977) (lf 8412724206189379584058) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3375413) (lf 7969633027961332547596) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1117009264746889300) (lf 7674638250666331865110) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 981880382318624814) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500755017) (lf 8412670173988967317582) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546404981246148614) (lf 3228009) (lf 7674674273965792755724) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 136348502556792) (lf 7305649331493499338784) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 8855274923874838855732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735143) (lf 9371954913417183887446) (lf 8523735143) (lf 8523735143))) (node (node (lf 34636831121423) (lf 8321744903) (lf 8191093037137563779086) (lf 34636831121423)) (node (lf 69823216672815) (lf 125351037075486) (lf 6936768496512700645414) (lf 69823216672815)) (node (lf 9224371956382669815962) (lf 1026937269984591926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7852564533) (lf 1044959917515800588) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1022431475763118118) (lf 1335435)) (node (lf 3959791659) (lf 954865384510095418) (lf 882806686598234132) (lf 3959791659)) (node (lf 15638077641) (lf 954857684640301100) (lf 15638077641) (lf 15638077641)) (node (lf 1859683) (lf 1026933971449659468) (lf 1859683) (lf 1859683))) (node (node (lf 81604190059559036492267526) (lf 3473723) (lf 1044912086343385100) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 117656670666838) (lf 8191210135125922136086) (lf 62125695688721)) (node (lf 8855446076609906933904) (lf 1026916379263598638) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9150666052579048063144) (lf 9371954909019137376334) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5973155865) (lf 3252619) (lf 720654007852498958) (lf 5973155865)) (node (lf 12416622745) (lf 95661135872030) (lf 7305739403486046912544) (lf 12416622745)) (node (lf 135804653068439) (lf 8855392017465150701620) (lf 135804653068439) (lf 135804653068439)) (node (lf 1974385) (lf 9372026973210245202010) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572064459407374) (lf 1116987274514333740) (lf 7674692289463813898254) (lf 86441664369572064459407374)) (node (lf 1548473) (lf 1008922871206674462) (lf 7674692308155511570480) (lf 1548473)) (node (lf 1024097) (lf 1026943867054456886) (lf 1024097) (lf 1024097)) (node (lf 8523800631) (lf 1022439170734014478) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 319495) (lf 3162391) (lf 1022431476971077688) (lf 319495)) (node (lf 26941055082509) (lf 119855693643852) (lf 999913472794427412) (lf 26941055082509)) (node (lf 1695823) (lf 954857687324721196) (lf 1695823) (lf 1695823)) (node (lf 134705812644037) (lf 1008923970718318668) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2214731789) (lf 3457357) (lf 7674539165976971395084) (lf 2214731789)) (node (lf 3959857203) (lf 1080987064797626464) (lf 7674566195271317061658) (lf 3959857203)) (node (lf 14430134419) (lf 9150539919346505515054) (lf 14430134419) (lf 14430134419)) (node (lf 1941707) (lf 8265123246295321624660) (lf 1941707) (lf 1941707))) (node (node (lf 119857170497674) (lf 3408255) (lf 6936651389728249266190) (lf 119857170497674)) (node (lf 105015911276699) (lf 1035926877187244062) (lf 8560145022098342395936) (lf 105015911276699)) (node (lf 103972048137830297584074776) (lf 8855473082258443518004) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974965) (lf 1035953266943115364) (lf 974965) (lf 974965))) (node (node (lf 88255274414891845003001860) (lf 1026916381478387758) (lf 720658405899026452) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 119855089664030) (lf 7969876246530466807864) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 139646433460278) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466033208) (lf 127558583386132) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1253509) (lf 3227943) (lf 1022439174492110918) (lf 1253509)) (node (lf 130304812884109) (lf 1008919575154917454) (lf 7010483406417541988374) (lf 130304812884109)) (node (lf 122609573945487) (lf 9372026947921477763116) (lf 122609573945487) (lf 122609573945487)) (node (lf 135805726957799) (lf 1144037459110920268) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1204243) (lf 3359067) (lf 6936714439023520940044) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 1144039658134208519) (lf 7010609509406131847194) (lf 93091568007182266614972436)) (node (lf 134704738771141) (lf 1026916380874407982) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194605) (lf 8855473099850629562452) (lf 7584194605) (lf 7584194605))) (node (node (lf 4093911061) (lf 117656670355486) (lf 8559982882616152113166) (lf 4093911061)) (node (lf 68723570810925) (lf 102259682131998) (lf 6789194542823244169252) (lf 68723570810925)) (node (lf 9150593986187843240136) (lf 116553870311478) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2023603) (lf 124803965157388) (lf 2023603) (lf 2023603))) (node (node (lf 88859811120682653817520134) (lf 1035926879268028468) (lf 972862187813158932) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1144050653250650142) (lf 8191246189211708604484) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 927843786141843514) (lf 122610245099727) (lf 122610245099727)) (node (lf 1007707) (lf 1130507970409906202) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 286731) (lf 2089209) (lf 1022408385884373028) (lf 286731)) (node (lf 11342766245) (lf 8321941509) (lf 936838887815544852) (lf 11342766245)) (node (lf 7047028805) (lf 9371756731943835041836) (lf 7047028805) (lf 7047028805)) (node (lf 12986944728738332016672) (lf 1026922977944174650) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476885643) (lf 3408183) (lf 720652908340871180) (lf 11476885643)) (node (lf 105015240155279) (lf 116556554731527) (lf 7010591492808599076886) (lf 105015240155279)) (node (lf 101553901350691461164236816) (lf 1144009971319881774) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 108807751488355205487820840) (lf 8265105228598277226574) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 117657945956486) (lf 3457387) (lf 8191201122429109239820) (lf 117657945956486)) (node (lf 93696104703966975552176150) (lf 1144050653854679160) (lf 7010510433512864399392) (lf 93696104703966975552176150)) (node (lf 122610110882003) (lf 954862082686812212) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523735087) (lf 1080981566635507798) (lf 8523735087) (lf 8523735087))) (node (node (lf 34636696870935) (lf 94566925910060) (lf 8191102044336818536462) (lf 34636696870935)) (node (lf 12819325103) (lf 139646433067038) (lf 7010591501604692099110) (lf 12819325103)) (node (lf 794715) (lf 981902372551442486) (lf 794715) (lf 794715)) (node (lf 16712114357) (lf 1130488178395004942) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597603) (lf 3227913) (lf 1022420481317765168) (lf 1597603)) (node (lf 11745468587) (lf 1026922978548154426) (lf 855787287454646292) (lf 11745468587)) (node (lf 6107553867) (lf 1026915279751970860) (lf 6107553867) (lf 6107553867)) (node (lf 1892579) (lf 113258019799116) (lf 1892579) (lf 1892579))) (node (node (lf 113811198713999) (lf 3350935) (lf 6493929530858903093260) (lf 113811198713999)) (node (lf 11216124826914660876304) (lf 1008926172224684122) (lf 8191246163922941165590) (lf 11216124826914660876304)) (node (lf 6107603027) (lf 1144009971320061998) (lf 6107603027) (lf 6107603027)) (node (lf 9150666052578913616040) (lf 1035941172315209806) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12416458905) (lf 3449251) (lf 828740400520003598) (lf 12416458905)) (node (lf 1116994424494424216) (lf 954858784151683102) (lf 8560118000500578123808) (lf 1116994424494424216)) (node (lf 9076798002144061571222) (lf 963869284625989684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129454063665) (lf 8486529217773582450784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15100813457) (lf 1144008872278605868) (lf 7674701296663068655630) (lf 15100813457)) (node (lf 12416589985) (lf 1117009263874179102) (lf 7969849220534656024624) (lf 12416589985)) (node (lf 1024077) (lf 1144037459110920246) (lf 1024077) (lf 1024077)) (node (lf 17114800375) (lf 124805307432980) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1368199) (lf 3326231) (lf 1022424880169648188) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 125353251864652) (lf 6493947550754970746902) (lf 90673421184014633310388236)) (node (lf 52232104501263) (lf 8855419034664868462636) (lf 52232104501263) (lf 52232104501263)) (node (lf 134705543946405) (lf 117656066375756) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5436088337) (lf 3244369) (lf 6125039685380314759180) (lf 5436088337)) (node (lf 12148170899) (lf 123154228805728) (lf 6789140494130157486106) (lf 12148170899)) (node (lf 1744981) (lf 9150548926545760272430) (lf 1744981) (lf 1744981)) (node (lf 1958091) (lf 981901275321548884) (lf 1958091) (lf 1958091))) (node (node (lf 981886983751221386) (lf 3539327) (lf 7969669057857863204878) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 102258474139678) (lf 8560172043696106668064) (lf 9224227824150620029082)) (node (lf 136903762043093) (lf 9372026952319524274228) (lf 136903762043093) (lf 136903762043093)) (node (lf 974931) (lf 1117018060235931748) (lf 974931) (lf 974931))) (node (node (lf 99517413531813) (lf 95666438111278) (lf 846759197344448532) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 123153624596510) (lf 8191210156016643063868) (lf 97926681115941660810297348)) (node (lf 69825364451359) (lf 981886979388571706) (lf 69825364451359) (lf 69825364451359)) (node (lf 16712130745) (lf 1022413882503069718) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1384593) (lf 3391789) (lf 1044959922079203408) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1080977167783411719) (lf 8191075027137100775446) (lf 8707709976289488486540)) (node (lf 131406606491791) (lf 810743594062610478) (lf 131406606491791) (lf 131406606491791)) (node (lf 135805324288167) (lf 1080990361923141708) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403111059) (lf 3277151) (lf 6494001588452941152268) (lf 10403111059)) (node (lf 846777897163571364) (lf 1117019160351539302) (lf 8560136011600552755226) (lf 846777897163571364)) (node (lf 1098997070630109380) (lf 9372026949020989390894) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389501005) (lf 9372026969911710318676) (lf 8389501005) (lf 8389501005))) (node (node (lf 499745) (lf 123151745007621) (lf 6789122473134578204686) (lf 499745)) (node (lf 12685107373) (lf 981886979388424222) (lf 8560081973902582349860) (lf 12685107373)) (node (lf 9150593986187843141784) (lf 131948912148534) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1859795) (lf 1022407284762116108) (lf 1859795) (lf 1859795))) (node (node (lf 783718705347707014) (lf 98965107212340) (lf 747685501624123412) (lf 783718705347707014)) (node (lf 118211393151171) (lf 783720898263105580) (lf 8191291226307494019142) (lf 118211393151171)) (node (lf 1008928926708973774) (lf 8855392020763685584954) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2056379) (lf 1022439171539320858) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138821) (lf 16712081633) (lf 1022421580024102948) (lf 1138821)) (node (lf 11879653541) (lf 139646432886789) (lf 846767993437601812) (lf 11879653541)) (node (lf 13490512069) (lf 1144008871808253996) (lf 13490512069) (lf 13490512069)) (node (lf 15101321425) (lf 9372026955618059157562) (lf 15101321425) (lf 15101321425))) (node (node (lf 5167521805) (lf 3178809) (lf 828739301008375820) (lf 5167521805)) (node (lf 8781505959783715651750) (lf 981902375571374166) (lf 8560117995003019984918) (lf 8781505959783715651750)) (node (lf 123709085573265) (lf 9150422825756193669166) (lf 123709085573265) (lf 123709085573265)) (node (lf 128108608659657) (lf 963883578277150798) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214797335) (lf 3441009) (lf 8191210129628363997196) (lf 2214797335)) (node (lf 66524279136309) (lf 94561624227870) (lf 6789194540624220913696) (lf 66524279136309)) (node (lf 122610110881943) (lf 1116991671688069172) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194319) (lf 8855446081551400173658) (lf 16175194319) (lf 16175194319))) (node (node (lf 52231030431771) (lf 927836090298646572) (lf 7674638246268285353998) (lf 52231030431771)) (node (lf 139650796044462) (lf 1026933971449659422) (lf 7674701309857208188966) (lf 139650796044462)) (node (lf 8389353549) (lf 117656066375734) (lf 8389353549) (lf 8389353549)) (node (lf 1117027413064843444) (lf 1022413881966198798) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 172037) (lf 3162383) (lf 936845486160740400) (lf 172037)) (node (lf 11745452195) (lf 102263642095674) (lf 1044938474622779412) (lf 11745452195)) (node (lf 14698504387) (lf 7822347323339725979692) (lf 14698504387) (lf 14698504387)) (node (lf 64328477483077) (lf 1008922871206674508) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 7674521151578461880332) (lf 7600842263877932630150)) (node (lf 11879702673) (lf 1080983766396960858) (lf 8191327228716233981974) (lf 11879702673)) (node (lf 6107586579) (lf 8486430111093989425198) (lf 6107586579) (lf 6107586579)) (node (lf 909387) (lf 1144027563506499662) (lf 909387) (lf 909387))) (node (node (lf 1269787) (lf 3375485) (lf 936826793187508238) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1116988373152940062) (lf 7969840204539308245024) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 8486511179185817124916) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 8855473106447699329120) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476967587) (lf 837765197128482862) (lf 7305793436785970806798) (lf 11476967587)) (node (lf 855787295642878112) (lf 1008923970718318622) (lf 8560181059691454447664) (lf 855787295642878112)) (node (lf 69825498701915) (lf 1144039658134208566) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783959) (lf 124806918242324) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598033) (lf 3522847) (lf 1022431477373730878) (lf 598033)) (node (lf 103915460059277) (lf 8322121733) (lf 7969687076654419230742) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 8855446056262632734764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9003056068993060733092) (lf 1117012562409111628) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879456911) (lf 3408215) (lf 7010483400919983849484) (lf 11879456911)) (node (lf 1482805) (lf 1035953267547095140) (lf 6936723453919357091866) (lf 1482805)) (node (lf 5704933397) (lf 9150566940944269787182) (lf 5704933397) (lf 5704933397)) (node (lf 2056395) (lf 9150593983432754987092) (lf 2056395) (lf 2056395))) (node (node (lf 270363) (lf 98964972404766) (lf 6125012664882062114830) (lf 270363)) (node (lf 1548349) (lf 117653515976734) (lf 8560181050895361425440) (lf 1548349)) (node (lf 123709622509721) (lf 102259682132022) (lf 123709622509721) (lf 123709622509721)) (node (lf 111830139851395718072385586) (lf 9372026979807314968678) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8412490009117514285188) (lf 1144009971319816199) (lf 999881586956746772) (lf 8412490009117514285188)) (node (lf 954873085387358340) (lf 125352647884830) (lf 7674728344649111994430) (lf 954873085387358340)) (node (lf 69825364353055) (lf 1080966172667117626) (lf 69825364353055) (lf 69825364353055)) (node (lf 16712114361) (lf 1022431474689376278) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1646761) (lf 3359023) (lf 639588114242846732) (lf 1646761)) (node (lf 26941189349415) (lf 1144027564110495822) (lf 6936723451720333836310) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 8412526041208705155118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8781695141208057757862) (lf 131949717749836) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 3375461) (lf 8191102043237306908684) (lf 14161240211)) (node (lf 1098981675319574692) (lf 1144040758115811430) (lf 8191210137324945391642) (lf 1098981675319574692)) (node (lf 48934106587207) (lf 954862082686631988) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175177901) (lf 8265123247394833252438) (lf 16175177901) (lf 16175177901))) (node (node (lf 499725) (lf 126452763508766) (lf 7674566188674247294990) (lf 499725)) (node (lf 1564735) (lf 1116994970222805022) (lf 7969822192339821985828) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 954876376337989686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007157) (lf 1022418279878557708) (lf 2007157) (lf 2007157))) (node (node (lf 1035923583015338118) (lf 1144013270459334708) (lf 855771894291628052) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 9150368781461153497132) (lf 8191327260602071187536) (lf 7896134315035445444742)) (node (lf 1144036915530088654) (lf 8265105217603160948794) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 14093884496544902529118) (lf 1022408385615937568) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 139654621692128) (lf 1022418281623388198) (lf 1138823)) (node (lf 15637815465) (lf 102259682131973) (lf 936845484885409812) (lf 15637815465)) (node (lf 14027399365) (lf 8855274919476792344620) (lf 14027399365) (lf 14027399365)) (node (lf 123709622460577) (lf 954876376337989708) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 94567463469188) (lf 3309881) (lf 891789696731086860) (lf 94567463469188)) (node (lf 8781505959233624260750) (lf 1035945570965700694) (lf 8191201127926667378710) (lf 8781505959233624260750)) (node (lf 1080987069898670280) (lf 954858784151928878) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789404841) (lf 981897976786665550) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3825410069) (lf 3359091) (lf 8191327223218675843084) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 1008900880973791262) (lf 7969786161343779700768) (lf 11511025036863824265240)) (node (lf 122609976631495) (lf 8855364995867386429492) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040911023) (lf 1026940570130219098) (lf 16040911023) (lf 16040911023))) (node (node (lf 52231030431759) (lf 981879285692973100) (lf 7305739393590442262542) (lf 52231030431759)) (node (lf 1564857) (lf 113258019799070) (lf 7674674293757002055728) (lf 1564857)) (node (lf 8389402709) (lf 1035947767908483126) (lf 8389402709) (lf 8389402709)) (node (lf 8121147479) (lf 1022425976594284558) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1351813) (lf 3195157) (lf 1044959919931719728) (lf 1351813)) (node (lf 12550758539) (lf 113258757996620) (lf 1044939574134423572) (lf 12550758539)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076771388835266596) (lf 1117009263874179148) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1140973581) (lf 3211591) (lf 6493947545257412608012) (lf 1140973581)) (node (lf 16174686381) (lf 119855089664007) (lf 6789122479731647971354) (lf 16174686381)) (node (lf 14295916739) (lf 8043735274921919152174) (lf 14295916739) (lf 14295916739)) (node (lf 109412288176133264657432618) (lf 8486466160781729382484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 50031738740763) (lf 3473789) (lf 5903633721598635327502) (lf 50031738740763)) (node (lf 105016045559963) (lf 837768490630152222) (lf 7305766425083811184672) (lf 105016045559963)) (node (lf 66526426882121) (lf 8486529193584326639668) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175145169) (lf 1117015861212676192) (lf 16175145169) (lf 16175145169))) (node (node (lf 1351717) (lf 954858787440328750) (lf 7969930266636251168782) (lf 1351717)) (node (lf 13624713411) (lf 1008926169741606942) (lf 7674692312553558081592) (lf 13624713411)) (node (lf 53332690001951) (lf 131949717749814) (lf 53332690001951) (lf 53332690001951)) (node (lf 66528440295481) (lf 124807857881108) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1187975) (lf 3227941) (lf 1022431477776384068) (lf 1187975)) (node (lf 130304007577741) (lf 139646903238732) (lf 6125039690877872898070) (lf 130304007577741)) (node (lf 122609573945543) (lf 9371972904725949218860) (lf 122609573945543) (lf 122609573945543)) (node (lf 108203214782563847118798918) (lf 1035951066443415628) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940557) (lf 3178841) (lf 8191075021639542636556) (lf 14026940557)) (node (lf 33538661720085) (lf 125353252061284) (lf 7969786158045244817434) (lf 33538661720085)) (node (lf 5973385237) (lf 8855446057362144362542) (lf 5973385237) (lf 5973385237)) (node (lf 1941613) (lf 8855464092651374805076) (lf 1941613) (lf 1941613))) (node (node (lf 4093861901) (lf 8926101534) (lf 7010456380421731205134) (lf 4093861901)) (node (lf 4094124077) (lf 126450682740766) (lf 8191327234213792120864) (lf 4094124077)) (node (lf 136904298930389) (lf 1116994970222805046) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007219) (lf 1117024657305698416) (lf 2007219) (lf 2007219))) (node (node (lf 1368103) (lf 954862085975212084) (lf 846761396367736852) (lf 1368103)) (node (lf 1026937276696404100) (lf 1144040757645852702) (lf 8560226103384309628990) (lf 1026937276696404100)) (node (lf 140202833862875) (lf 8043708259921224646714) (lf 140202833862875) (lf 140202833862875)) (node (lf 136904835801273) (lf 1022405086678351898) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1812062219) (lf 3178801) (lf 6936615359831718608908) (lf 1812062219)) (node (lf 34637904994319) (lf 1008922873689800788) (lf 8191102048734865047574) (lf 34637904994319)) (node (lf 53331750412365) (lf 837765192095285294) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454243941) (lf 139646433460300) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3359079) (lf 7969786150348663422988) (lf 1237015)) (node (lf 34638441930791) (lf 1144046255673950320) (lf 8191291202118238208026) (lf 34638441930791)) (node (lf 48934106488855) (lf 837768491838160948) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211047) (lf 8412724221582542372950) (lf 7584211047) (lf 7584211047))) (node (node (lf 52229017165851) (lf 136348368306206) (lf 6493992582353198022670) (lf 52229017165851)) (node (lf 34638576082975) (lf 116553870311454) (lf 8560136017098110894116) (lf 34638576082975)) (node (lf 1126021967331868874) (lf 113258019799094) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8121131061) (lf 1022425976460066828) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825541159) (lf 116557158711350) (lf 972865486348091412) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 7600869300864496861228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338081) (lf 8855419042361449857082) (lf 6510338081) (lf 6510338081)) (node (lf 115457101795695841518534718) (lf 1022421579755667488) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155653) (lf 17114587327) (lf 1022435873407041568) (lf 155653)) (node (lf 3825606697) (lf 126452763508790) (lf 846766893925957652) (lf 3825606697)) (node (lf 7047028807) (lf 8855247897879028072492) (lf 7047028807) (lf 7047028807)) (node (lf 6510288929) (lf 8855446063959214129210) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403045515) (lf 3391797) (lf 8190993956846249820172) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1117009264881107028) (lf 7969786155846221561878) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 1008901980485500974) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528037642341) (lf 8855392031758801862734) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83573018345606) (lf 3309929) (lf 7010609501709550452748) (lf 83573018345606)) (node (lf 34638307581975) (lf 1144050653250650117) (lf 8191093047033168429088) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 837768495059386420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449927759) (lf 8486529212276024311894) (lf 7449927759) (lf 7449927759))) (node (node (lf 52229017165839) (lf 9060712478) (lf 6936723447322287325198) (lf 52229017165839)) (node (lf 69823216672799) (lf 131948912148510) (lf 8191147093527231856678) (lf 69823216672799)) (node (lf 6510305365) (lf 1080980466318344246) (lf 6510305365) (lf 6510305365)) (node (lf 7852433461) (lf 124804099375118) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1022435873809694758) (lf 1597579)) (node (lf 3959808043) (lf 963872583764852794) (lf 936849882931986452) (lf 3959808043)) (node (lf 15638143177) (lf 963864884029259820) (lf 15638143177) (lf 15638143177)) (node (lf 827491) (lf 1035941170838618188) (lf 827491) (lf 827491))) (node (node (lf 81605370651179753903570950) (lf 3506491) (lf 5682272791614206427148) (lf 81605370651179753903570950)) (node (lf 62125695672337) (lf 117656804884566) (lf 8560145016600784257046) (lf 62125695672337)) (node (lf 1080987069898621072) (lf 1080959575597350958) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8855486620552901755048) (lf 8486529207877977800782) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805780631) (lf 3375481) (lf 738668406630416398) (lf 10805780631)) (node (lf 16711622837) (lf 837765192095219742) (lf 7674674284960909033504) (lf 16711622837)) (node (lf 135804116066455) (lf 954862085371232308) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856716849) (lf 1117012562677792858) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509830175) (lf 94566321848325) (lf 8191201123528620867598) (lf 6509830175)) (node (lf 12685025441) (lf 1026937269984591902) (lf 8191201142220318539824) (lf 12685025441)) (node (lf 8389304397) (lf 1035951066443415606) (lf 8389304397) (lf 8389304397)) (node (lf 7986798679) (lf 1044959917650018318) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 581639) (lf 3227927) (lf 1022439173552586808) (lf 581639)) (node (lf 33538393350157) (lf 123154228576332) (lf 1044949469739221012) (lf 33538393350157)) (node (lf 52232238784583) (lf 8265105209906579554348) (lf 52232238784583) (lf 52232238784583)) (node (lf 134705812644005) (lf 1026938369496236108) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473613) (lf 3440975) (lf 7969687071156861091852) (lf 3288473613)) (node (lf 3959873587) (lf 1080987063388209159) (lf 7969714100451206758426) (lf 3959873587)) (node (lf 14698569923) (lf 954858786836348974) (lf 14698569923) (lf 14698569923)) (node (lf 1941675) (lf 8412697198885266473044) (lf 1941675) (lf 1941675))) (node (node (lf 119859250946194) (lf 3441023) (lf 7010438366023221690382) (lf 119859250946194)) (node (lf 105015911211163) (lf 1116991671687872542) (lf 7305793446681575456800) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 1035926878664048692) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 958547) (lf 9371981942711529554020) (lf 958547) (lf 958547))) (node (node (lf 88255274414894044227608580) (lf 1035923580733145134) (lf 747680004065902612) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1144034160575987742) (lf 7231979464182001549372) (lf 1613893)) (node (lf 52232909938719) (lf 927843783054819386) (lf 52232909938719) (lf 52232909938719)) (node (lf 113643491687329514818043960) (lf 1130488178931875862) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1384581) (lf 3260711) (lf 1044959921408114758) (lf 1384581)) (node (lf 6936768500368374268044) (lf 1008919575289135182) (lf 7305631311597431685142) (lf 6936768500368374268044)) (node (lf 122609439694991) (lf 1116987273910353964) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407277777095) (lf 1035953265466703948) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1543675923) (lf 3391835) (lf 7010501415318493364236) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1144039658738401380) (lf 7674692296060883664922) (lf 93091568025196665124454420)) (node (lf 1098997070630109380) (lf 9371972905825460846638) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389501029) (lf 9150621005030519259220) (lf 8389501029) (lf 8389501029))) (node (node (lf 270357) (lf 117656804573214) (lf 6051252710184853962766) (lf 270357)) (node (lf 8389107765) (lf 927843783054671902) (lf 6936768495413189017636) (lf 8389107765)) (node (lf 8265118743802991411352) (lf 117653516156982) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2056419) (lf 1022399588180606988) (lf 2056419) (lf 2056419))) (node (node (lf 96218610196643) (lf 1080962875541815348) (lf 999883785980035092) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 139646433460254) (lf 8560181070686570725444) (lf 98531217785703672605851654)) (node (lf 140202699612375) (lf 8043735281518988918842) (lf 140202699612375) (lf 140202699612375)) (node (lf 1007675) (lf 1022424877887946778) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548875) (lf 17114734817) (lf 1022413883442593828) (lf 548875)) (node (lf 11879653543) (lf 8926494774) (lf 999889283538255892) (lf 11879653543)) (node (lf 5973352521) (lf 837764092583657516) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179345) (lf 9371972912422530613306) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624369291) (lf 3424567) (lf 738667307118788620) (lf 13624369291)) (node (lf 96218744414351) (lf 1144030862511161428) (lf 7674674279463350894614) (lf 96218744414351)) (node (lf 123709085573321) (lf 837765193303277614) (lf 123709085573321) (lf 123709085573321)) (node (lf 108807751456828358694338600) (lf 8412679181188222074958) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117657878806662) (lf 3285391) (lf 8560136003903971360780) (lf 117657878806662)) (node (lf 93696104730989123407757334) (lf 139646433460229) (lf 7674593220167616217120) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 963869282075770932) (lf 119311441748167) (lf 119311441748167)) (node (lf 7449731119) (lf 9372026971011221946454) (lf 7449731119) (lf 7449731119))) (node (node (lf 52228882915351) (lf 837764097616855084) (lf 6789194530728616263694) (lf 52228882915351)) (node (lf 17114325179) (lf 954876376337989662) (lf 7674674288259443916838) (lf 17114325179)) (node (lf 6107603021) (lf 1008923970718318646) (lf 6107603021) (lf 6107603021)) (node (lf 16443547861) (lf 1022405085873045518) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 1022421580829409328) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1080966174076698682) (lf 936852081955274772) (lf 11611234467)) (node (lf 13893198019) (lf 1080958476085723180) (lf 13893198019) (lf 13893198019)) (node (lf 1859779) (lf 1144027563506122828) (lf 1859779) (lf 1859779))) (node (node (lf 113811198697611) (lf 3547567) (lf 6789077436038792790028) (lf 113811198697611)) (node (lf 11879702701) (lf 1026940570734198874) (lf 7969930271034297679894) (lf 11879702701)) (node (lf 6107619411) (lf 7896134300734210031662) (lf 6107619411) (lf 6107619411)) (node (lf 909421) (lf 9371981930616901648462) (lf 909421) (lf 909421))) (node (node (lf 14563942553) (lf 3473785) (lf 846754799297921038) (lf 14563942553)) (node (lf 1531963) (lf 981880382318559262) (lf 7010609512704666730528) (lf 1531963)) (node (lf 9076770979996205891734) (lf 8265123228703135580212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488510992464) (lf 8855464099248444571744) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 123156108083344) (lf 95661135872005) (lf 7969849201842958352398) (lf 123156108083344)) (node (lf 1515697) (lf 116556554731550) (lf 8191210149419573297200) (lf 1515697)) (node (lf 1826911) (lf 1035953265466703926) (lf 1826911) (lf 1826911)) (node (lf 16712130791) (lf 124805575901204) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1630343) (lf 3408159) (lf 1022425979681292348) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 131950321729612) (lf 6936669408524805292054) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 9150566939844758159404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9003074085041039229124) (lf 1144031961552699468) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436219409) (lf 3342673) (lf 6493974566855176880140) (lf 5436219409)) (node (lf 12550824099) (lf 123153624596487) (lf 6936714446720102334490) (lf 12550824099)) (node (lf 5973385299) (lf 963865986091106350) (lf 5973385299) (lf 5973385299)) (node (lf 1958059) (lf 8412724220483030745172) (lf 1958059) (lf 1958059))) (node (node (lf 2214813717) (lf 8925921287) (lf 8191029986742780477454) (lf 2214813717)) (node (lf 9224227824150619963546) (lf 5100716062) (lf 7674737335355692335136) (lf 9224227824150619963546)) (node (lf 119311441764505) (lf 1116991671956865076) (lf 119311441764505) (lf 119311441764505)) (node (lf 974899) (lf 9372063007504822370404) (lf 974899) (lf 974899))) (node (node (lf 125905692598437) (lf 95666572329006) (lf 855766396733407252) (lf 125905692598437)) (node (lf 125907571876035) (lf 1144037459110920222) (lf 8560145037491505184828) (lf 125907571876035)) (node (lf 69825364418639) (lf 1008908577555447866) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775456473) (lf 1022418280549646358) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1646737) (lf 3440941) (lf 1022439175700070488) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1117005966212005966) (lf 8560009908611962896406) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 6862999539014284247086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 128108608413863) (lf 1117019159478976588) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3318163) (lf 6936723446222775697420) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 126452763689062) (lf 7305766421785276301338) (lf 9002857885867424759972)) (node (lf 134154714497220) (lf 1116988373421981742) (lf 134154714497220) (lf 134154714497220)) (node (lf 8389500973) (lf 1117009264142909524) (lf 8389500973) (lf 8389500973))) (node (node (lf 4093812749) (lf 123154228576286) (lf 6936696425724523053070) (lf 4093812749)) (node (lf 103916399665325) (lf 1008908577555300382) (lf 6936804524210208047140) (lf 103916399665325)) (node (lf 9150593986187708924056) (lf 136347495530550) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1859763) (lf 1022408384273760268) (lf 1859763) (lf 1859763))) (node (node (lf 8486285992611741450374) (lf 1144013269854748677) (lf 792721498568917012) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 7822203208151649861676) (lf 8560226107782356140102) (lf 127007486173379)) (node (lf 1144037465621479638) (lf 9150539925943575281722) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675347516) (lf 1130525562596212762) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204357) (lf 2040049) (lf 1022431475628900388) (lf 1204357)) (node (lf 12416524453) (lf 139646903238710) (lf 855775192826560532) (lf 12416524453)) (node (lf 14027399367) (lf 837764093791649836) (lf 14027399367) (lf 14027399367)) (node (lf 123710025113761) (lf 1116994970491748410) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5167751181) (lf 3211577) (lf 846753699786293260) (lf 5167751181)) (node (lf 8781442908838841073806) (lf 1008923973201428566) (lf 7010609507207108591638) (lf 8781442908838841073806)) (node (lf 132505178595473) (lf 837765196524503086) (lf 132505178595473) (lf 132505178595473)) (node (lf 128108608659625) (lf 8265123242996786741326) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3825410071) (lf 3457393) (lf 8560172032700990390284) (lf 3825410071)) (node (lf 66524279136297) (lf 837764092583575582) (lf 6936768493214165762080) (lf 66524279136297)) (node (lf 135804250415303) (lf 98964368621620) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194287) (lf 1008926171620704346) (lf 16175194287) (lf 16175194287))) (node (node (lf 34636696838159) (lf 954857687928700972) (lf 8191147080333092323342) (lf 34636696838159)) (node (lf 1564861) (lf 1035941170838618142) (lf 8191210143922015158310) (lf 1564861)) (node (lf 745549) (lf 1144031961552699446) (lf 745549) (lf 745549)) (node (lf 2023543) (lf 1022418280012775438) (lf 2023543) (lf 2023543)))) (node (node (node (lf 303109) (lf 3244303) (lf 1022431476434206768) (lf 303109)) (node (lf 12550791339) (lf 1144016568389681157) (lf 936853181466918932) (lf 12550791339)) (node (lf 14698504331) (lf 9150512896649229615148) (lf 14698504331) (lf 14698504331)) (node (lf 57731139018789) (lf 1026937269984591948) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927837190414786694) (lf 3293509) (lf 8191029985643268849676) (lf 927837190414786694)) (node (lf 16174686383) (lf 1117012563281772634) (lf 8560262110191096102934) (lf 16174686383)) (node (lf 102157552558725185994768402) (lf 927837189072076846) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 909355) (lf 8043744303011894837332) (lf 909355) (lf 909355))) (node (node (lf 3959676955) (lf 3391869) (lf 972855590743343118) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 95665833492510) (lf 8191201133424225517600) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 8855446060660679245876) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194321) (lf 1035951067919859808) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013838499) (lf 95666437718062) (lf 7674728318260832927758) (lf 12013838499)) (node (lf 4765294659) (lf 1080981565829988382) (lf 7969930285327948841008) (lf 4765294659)) (node (lf 53332690034719) (lf 1117019159478976566) (lf 53332690034719) (lf 53332690034719)) (node (lf 16577781975) (lf 124807186710548) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598041) (lf 3244321) (lf 999903577525436478) (lf 598041)) (node (lf 103915728511141) (lf 8926494796) (lf 8191048005539336503318) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 1008900882853265452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9003074083391570215076) (lf 119855089664076) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940559) (lf 3424599) (lf 7305631306099873546252) (lf 14026940559)) (node (lf 33538930286629) (lf 1035953267681312868) (lf 7010510430214329516058) (lf 33538930286629)) (node (lf 46734814781461) (lf 981880384600621102) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056363) (lf 1008922873085821012) (lf 2056363) (lf 2056363))) (node (node (lf 1812111373) (lf 98959536406535) (lf 6493947546356924235790) (lf 1812111373)) (node (lf 33539064504365) (lf 119852807667742) (lf 7969930276531855818784) (lf 33539064504365)) (node (lf 136903762043081) (lf 927843783054671926) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023669) (lf 1117019159747559526) (lf 2023669) (lf 2023669))) (node (node (lf 8412526037914533249156) (lf 1144009971924451374) (lf 720660604922314772) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1144039658134208542) (lf 8191246185913173721150) (lf 1026930679425286276)) (node (lf 105785658228184424664121374) (lf 1116994970222952506) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712016089) (lf 1022435872735952918) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 7379454317793767374980) (lf 3440943) (lf 5903597691702104670220) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 963886877416013908) (lf 7010510428015306260502) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 9150395804158429397038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9076843046387410583718) (lf 1144046255204073548) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 945853788618670227) (lf 3391845) (lf 6936768482219049484300) (lf 945853788618670227)) (node (lf 1098981675520925860) (lf 1144040757645852679) (lf 8560145018799807512602) (lf 1098981675520925860)) (node (lf 48934106587159) (lf 1008905279020384308) (lf 48934106587159) (lf 48934106587159)) (node (lf 15906676909) (lf 8855419057754612645974) (lf 15906676909) (lf 15906676909))) (node (node (lf 18144022454295) (lf 126452897726494) (lf 7969714093854136991758) (lf 18144022454295)) (node (lf 34638576148527) (lf 102262903357470) (lf 8560118002699601379364) (lf 34638576148527)) (node (lf 122610245066955) (lf 981897974504865846) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389599349) (lf 1022420478901846028) (lf 8389599349) (lf 8389599349))) (node (node (lf 1384489) (lf 102263507337270) (lf 882793492458504212) (lf 1384489)) (node (lf 8486430125394151096454) (lf 783720901484331052) (lf 8560262142076933308496) (lf 8486430125394151096454)) (node (lf 1843297) (lf 8855401027962940342330) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 1022413883174158368) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1022420480646676518) (lf 1204359)) (node (lf 15637881001) (lf 102263507484730) (lf 972874282441244692) (lf 15637881001)) (node (lf 14564270277) (lf 9150422824656682041388) (lf 14564270277) (lf 14564270277)) (node (lf 15101272225) (lf 963883575726948428) (lf 15101272225) (lf 15101272225))) (node (node (lf 94567664820356) (lf 3359035) (lf 936825693675880460) (lf 94567664820356)) (node (lf 1450033) (lf 1080981567239487574) (lf 8560136009401529499670) (lf 1450033)) (node (lf 1008921229322158224) (lf 963865983540887598) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136904835915945) (lf 8486511193479468286030) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5972893717) (lf 3391859) (lf 8560262104693537964044) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 94566321848350) (lf 8191147090228696973344) (lf 11511308765289750265880)) (node (lf 118211661586583) (lf 927840487606960180) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718415) (lf 1035947769384976474) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572614550798358) (lf 1026915281966759980) (lf 7674674275065304383502) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 1144027563506122782) (lf 8560118009296671146032) (lf 1564849)) (node (lf 794709) (lf 1080983764853276726) (lf 794709) (lf 794709)) (node (lf 8121147447) (lf 936826794463068174) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1613957) (lf 3227925) (lf 1022420481854636088) (lf 1613957)) (node (lf 6862972516324592599178) (lf 116557158711372) (lf 936856480001851412) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 8412670155297269645356) (lf 5436448781) (lf 5436448781)) (node (lf 134706081112293) (lf 116556554731596) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 2214731791) (lf 3260743) (lf 6789095450437302304780) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 1144034161180262490) (lf 6936696432321592819738) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 8265096203806836424750) (lf 14295916691) (lf 14295916691)) (node (lf 1958125) (lf 8855401042256591503444) (lf 1958125) (lf 1958125))) (node (node (lf 120409073868947) (lf 3539325) (lf 6124994650483552600078) (lf 120409073868947)) (node (lf 103916399648939) (lf 98961147199518) (lf 7674701306558673305632) (lf 103916399648939)) (node (lf 66526963769429) (lf 8855464075059188760628) (lf 66526963769429) (lf 66526963769429)) (node (lf 132506789224625) (lf 9372063005305799114848) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 55528894341157) (lf 963865986695086126) (lf 8191291195521168441358) (lf 55528894341157)) (node (lf 14161584323) (lf 1026940568519524382) (lf 8560136028093227171896) (lf 14161584323)) (node (lf 69825498701903) (lf 1144046255204073526) (lf 69825498701903) (lf 69825498701903)) (node (lf 66527500640313) (lf 124808529051668) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253511) (lf 3260709) (lf 1044959921273897028) (lf 1253511)) (node (lf 103915460010125) (lf 139647037456460) (lf 6493974572352735019030) (lf 103915460010125)) (node (lf 131405666967751) (lf 1035922480617537580) (lf 131405666967751) (lf 131405666967751)) (node (lf 108203214782563847118798886) (lf 1080987063388209228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879587985) (lf 3227993) (lf 8560009903114404757516) (lf 11879587985)) (node (lf 64324987297813) (lf 125353386279012) (lf 8191147086930162090010) (lf 64324987297813)) (node (lf 48933972254741) (lf 9150593962542034059310) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194661) (lf 9150611997831264501844) (lf 7584194661) (lf 7584194661))) (node (node (lf 221197) (lf 9060319262) (lf 7674539167076483022862) (lf 221197)) (node (lf 68723570860077) (lf 136347495350302) (lf 8560262115688654241824) (lf 68723570860077)) (node (lf 123709622493337) (lf 102262903357494) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056439) (lf 1144046255204171888) (lf 2056439) (lf 2056439))) (node (node (lf 56628540203047) (lf 981883683739484212) (lf 855768595756695572) (lf 56628540203047)) (node (lf 1630279) (lf 131949717749790) (lf 8191327250706466537534) (lf 1630279)) (node (lf 123710025162959) (lf 8265069188806141919290) (lf 123710025162959) (lf 123710025162959)) (node (lf 9187586568371679461560) (lf 1022413882771505178) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9597722763) (lf 3244337) (lf 7010402336126691033100) (lf 9597722763)) (node (lf 25841409253391) (lf 1026937272199315540) (lf 6789194535126662774806) (lf 25841409253391)) (node (lf 62127843434573) (lf 95662612332590) (lf 62127843434573) (lf 62127843434573)) (node (lf 66527500755045) (lf 7896161339924160348238) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47832447049751) (lf 3408231) (lf 6936804511016068513804) (lf 47832447049751)) (node (lf 34638441930775) (lf 136347764326405) (lf 6493992592248802672672) (lf 34638441930775)) (node (lf 47834326425623) (lf 7600896326860307644468) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523751535) (lf 8486511197877514797142) (lf 8523751535) (lf 8523751535))) (node (node (lf 18144022421519) (lf 136347495153671) (lf 7010501416418004992014) (lf 18144022421519)) (node (lf 69823216705583) (lf 117653516156958) (lf 7674701308757696561188) (lf 69823216705583)) (node (lf 1126021967331868826) (lf 1144027563506122806) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389566565) (lf 1022431474018287628) (lf 8389566565) (lf 8389566565))) (node (node (lf 7046766631) (lf 117656670355510) (lf 999887084514967572) (lf 7046766631)) (node (lf 1646665) (lf 7822230229749414133804) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 9150566947541339553850) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114783983) (lf 1130507970812559392) (lf 17114783983) (lf 17114783983)))))) (node (node (node (node (node (lf 286727) (lf 9408965512754617893054) (lf 1022439171941974048) (lf 286727)) (node (lf 7046832169) (lf 131950321729590) (lf 855774093314916372) (lf 7046832169)) (node (lf 5436416069) (lf 9150395803058917769260) (lf 5436416069) (lf 5436416069)) (node (lf 6510223393) (lf 1008908579434659898) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476787339) (lf 3424565) (lf 675616911396077580) (lf 11476787339)) (node (lf 105015240155303) (lf 116556554731525) (lf 8191147084731138834454) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1116988373153005614) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66527500738633) (lf 9150539936938691559502) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 963853893275631750) (lf 3359083) (lf 7674692288364302270476) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 1144050653720461432) (lf 6789149504627947126816) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 9371783757939645825076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7449927727) (lf 1026938371106963542) (lf 7449927727) (lf 7449927727))) (node (node (lf 52231030448159) (lf 783720902088310828) (lf 7305658328797149446158) (lf 52231030448159)) (node (lf 69823216607263) (lf 136347495530526) (lf 8560081975002093977638) (lf 69823216607263)) (node (lf 6510305357) (lf 1117009263874179126) (lf 6510305357) (lf 6510305357)) (node (lf 16712114405) (lf 1022399588314824718) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1044959919260631078) (lf 1335443)) (node (lf 3959775267) (lf 981886982274367546) (lf 972878680487821332) (lf 3959775267)) (node (lf 1663051) (lf 981879282807177260) (lf 1663051) (lf 1663051)) (node (lf 843875) (lf 1080977167783411788) (lf 843875) (lf 843875))) (node (node (lf 81605370723237347941498886) (lf 3522875) (lf 5903633720499123699724) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 1144031962022789206) (lf 8191237156723686408214) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1116988373153185838) (lf 1728595) (lf 1728595)) (node (lf 9150634525732254580904) (lf 9150611994532729618510) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416393367) (lf 3408249) (lf 747675606019375118) (lf 12416393367)) (node (lf 16711622825) (lf 95662612267038) (lf 7969822190140798730272) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 8265105214304626065460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129722695761) (lf 9372063002007264231514) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509830161) (lf 94566926483500) (lf 8560136005003482988558) (lf 6509830161)) (node (lf 1548465) (lf 1035944469373550622) (lf 8560136023695180660784) (lf 1548465)) (node (lf 696397) (lf 1080987063388209206) (lf 696397) (lf 696397)) (node (lf 7986798647) (lf 124804636262420) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1171591) (lf 3277079) (lf 1044959920468590648) (lf 1171591)) (node (lf 33538124849165) (lf 123151745384455) (lf 1044953867785797652) (lf 33538124849165)) (node (lf 44535523106831) (lf 963864886579478572) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108474179749) (lf 1035945568885194828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957261) (lf 3457359) (lf 8191048000041778364428) (lf 5435957261)) (node (lf 12550840499) (lf 1117015861816655968) (lf 8191075029336124031002) (lf 12550840499)) (node (lf 14698569875) (lf 9371900848231422787630) (lf 14698569875) (lf 14698569875)) (node (lf 1958115) (lf 8486484175180238897236) (lf 1958115) (lf 1958115))) (node (node (lf 119859250946186) (lf 3473791) (lf 7305586271203111387150) (lf 119859250946186)) (node (lf 102816351084699) (lf 98964368424990) (lf 7674728328156437577760) (lf 102816351084699)) (node (lf 123709622509781) (lf 9371981916323250487348) (lf 123709622509781) (lf 123709622509781)) (node (lf 958515) (lf 1080989263216902244) (lf 958515) (lf 958515))) (node (node (lf 99517413499043) (lf 1080959577006932014) (lf 792716001010696212) (lf 99517413499043)) (node (lf 55531042086981) (lf 1026943867054456862) (lf 7674701321951836094524) (lf 55531042086981)) (node (lf 69825364451407) (lf 954865381221695546) (lf 69825364451407) (lf 69825364451407)) (node (lf 16712130793) (lf 1022405086409916438) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1646725) (lf 3309863) (lf 1022435876628267088) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1026933973664432206) (lf 7674566193072293806102) (lf 8707709976289488486564)) (node (lf 131406606491847) (lf 9372062976718496792620) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407277777063) (lf 1117018059967332428) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3490139) (lf 7674584201973245181964) (lf 1812127763)) (node (lf 101716973740197) (lf 1080990363332509798) (lf 7969840201240773361690) (lf 101716973740197)) (node (lf 118761551708356) (lf 9371981913024715604014) (lf 118761551708356) (lf 118761551708356)) (node (lf 7315693645) (lf 9150666041026793046100) (lf 7315693645) (lf 7315693645))) (node (node (lf 4093911053) (lf 119855693643806) (lf 6125039686479826386958) (lf 4093911053)) (node (lf 8389107757) (lf 954865381221548062) (lf 7010555471708161441828) (lf 8389107757)) (node (lf 9150593986187843240088) (lf 123151745384502) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2056403) (lf 1022401787203895308) (lf 2056403) (lf 2056403))) (node (node (lf 127005338443943) (lf 1116991672560844852) (lf 1044919782924828692) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 783720896786710572) (lf 8191291225207982391364) (lf 98531217821732469624815622)) (node (lf 140202699612367) (lf 8265096210403906191418) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089211) (lf 1022431474957811738) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286739) (lf 2089201) (lf 1022418281489170468) (lf 286739)) (node (lf 12416524455) (lf 8321941511) (lf 792724797103849492) (lf 12416524455)) (node (lf 7047094345) (lf 94563100704812) (lf 7047094345) (lf 7047094345)) (node (lf 15101321433) (lf 1035930177198932026) (lf 15101321433) (lf 15101321433))) (node (node (lf 7453250302387237781643) (lf 3473719) (lf 747674506507747340) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1144030862645379156) (lf 7969822184643240591382) (lf 105015105872015)) (node (lf 132505178595529) (lf 8264979110216524578862) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789404901) (lf 8855401038958056620110) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1253401) (lf 3375473) (lf 7674701295563557027852) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 139646903238780) (lf 7969741125347505913888) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 1008905279020564532) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194343) (lf 1117010363654537302) (lf 16175194343) (lf 16175194343))) (node (node (lf 34636696870927) (lf 94566926090284) (lf 6936768483318561112078) (lf 34636696870927)) (node (lf 17114325167) (lf 963883575726948382) (lf 8560118003799113007142) (lf 17114325167)) (node (lf 8389353557) (lf 1035945568885194806) (lf 8389353557) (lf 8389353557)) (node (lf 16443547829) (lf 1022407284896333838) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1022424879364341808) (lf 1089541)) (node (lf 12550774955) (lf 1116994971095728186) (lf 972880879511109652) (lf 12550774955)) (node (lf 14698537163) (lf 1116987273641558060) (lf 14698537163) (lf 14698537163)) (node (lf 1859747) (lf 963886874261880908) (lf 1859747) (lf 1859747))) (node (node (lf 783705509597364358) (lf 3178821) (lf 6936651388628737638412) (lf 783705509597364358)) (node (lf 132503030849709) (lf 1035947769988956250) (lf 8191291199919214952470) (lf 132503030849709)) (node (lf 5839151123) (lf 8043708253324154880046) (lf 5839151123) (lf 5839151123)) (node (lf 892971) (lf 1080977168588996686) (lf 892971) (lf 892971))) (node (node (lf 14564139161) (lf 3187075) (lf 855761998686879758) (lf 14564139161)) (node (lf 34638710399003) (lf 1008901980485435422) (lf 7305757417884556427296) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 981883683135504436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488510992432) (lf 1026943868665102432) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2617548835) (lf 95666437537838) (lf 8191210130727875624974) (lf 2617548835)) (node (lf 1515681) (lf 1144030862041055262) (lf 7305793455477668479024) (lf 1515681)) (node (lf 53332690034775) (lf 1117018059967332406) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712130775) (lf 124805710135316) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 204817) (lf 3440927) (lf 1022431477239513148) (lf 204817)) (node (lf 103915460059301) (lf 131948912148487) (lf 7010456384819777716246) (lf 103915460059301)) (node (lf 100949364581849158054887438) (lf 981879285088993324) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9003074085041039229092) (lf 1008926169741606988) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9731956877) (lf 3342675) (lf 6789122472035066576908) (lf 9731956877)) (node (lf 12550824083) (lf 123154363023456) (lf 7010501423015074758682) (lf 12550824083)) (node (lf 48933972369477) (lf 9371909855430677545006) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859787) (lf 8486511196778003169364) (lf 1859787) (lf 1859787))) (node (node (lf 2214813709) (lf 94566925828126) (lf 8559964868217642598414) (lf 2214813709)) (node (lf 9224218816401005428890) (lf 113254932594718) (lf 7969885240535582031904) (lf 9224218816401005428890)) (node (lf 123709622509769) (lf 9372062981116543303732) (lf 123709622509769) (lf 123709622509769)) (node (lf 811059) (lf 1144039658134405220) (lf 811059) (lf 811059))) (node (node (lf 125906229502117) (lf 1144009971319816197) (lf 936831191234035732) (lf 125906229502117)) (node (lf 125908377182403) (lf 1035953265466703902) (lf 7969930291925018607676) (lf 125908377182403)) (node (lf 52232641437727) (lf 1026922976333365306) (lf 52232641437727) (lf 52232641437727)) (node (lf 16712114409) (lf 1022420479572934678) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1384601) (lf 3457325) (lf 1044959922616074328) (lf 1384601)) (node (lf 8707709976289488437388) (lf 113258624155726) (lf 7010501420816051503126) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 810743595539005486) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9076870068535266394310) (lf 126452159529036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3473761) (lf 7010510422517748121612) (lf 14161207443)) (node (lf 1098981675520925874) (lf 126452897906790) (lf 7674701303260138422298) (lf 1098981675520925874)) (node (lf 134154915848388) (lf 9372062977818008420398) (lf 134154915848388) (lf 134154915848388)) (node (lf 7315497005) (lf 9372062998708729348180) (lf 7315497005) (lf 7315497005))) (node (node (lf 172045) (lf 123151745007623) (lf 7010483402019495477262) (lf 172045)) (node (lf 12685058221) (lf 1026922976333217822) (lf 7010591500505180471332) (lf 12685058221)) (node (lf 1794139) (lf 8322121782) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 1022413881831981068) (lf 1728691) (lf 1728691))) (node (node (lf 1035920284480454790) (lf 1144013270325116980) (lf 828750296124751892) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 8043564137036567134252) (lf 8191327255104513048646) (lf 127008023044291)) (node (lf 1144037465621479630) (lf 954865383906115642) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2089087) (lf 1044959918455324698) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 2040033) (lf 1044959919126413348) (lf 1335429)) (node (lf 15637749925) (lf 139646432886791) (lf 846773490995822612) (lf 15637749925)) (node (lf 14564270279) (lf 7600896322462261133356) (lf 14564270279) (lf 14564270279)) (node (lf 15101321377) (lf 9372062984415078187066) (lf 15101321377) (lf 15101321377))) (node (node (lf 774698310208405636) (lf 3227961) (lf 855760899175251980) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 1008923973335646294) (lf 7674692293861860409366) (lf 8781505959783715651726)) (node (lf 132506252353737) (lf 9371783754641110941742) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905372803303) (lf 8412697195586731589710) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5972893719) (lf 3482023) (lf 8191291194421656813580) (lf 5972893719)) (node (lf 66524279136281) (lf 94563100622878) (lf 7010555469509138186272) (lf 66524279136281)) (node (lf 119311441649815) (lf 8265069185507607035956) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718439) (lf 9371954915616207143002) (lf 17114718439) (lf 17114718439))) (node (node (lf 52228882882575) (lf 954857688062918700) (lf 6936804512115580141582) (lf 52228882882575)) (node (lf 12819308721) (lf 1080977167783411742) (lf 7969930279830390702118) (lf 12819308721)) (node (lf 1024091) (lf 1008926169741606966) (lf 1024091) (lf 1024091)) (node (lf 8523817079) (lf 1022420479036063758) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 565253) (lf 3260687) (lf 936845487771353136) (lf 565253)) (node (lf 11745452171) (lf 1144016568860000314) (lf 972881979022753812) (lf 11745452171)) (node (lf 42336231399437) (lf 927836089560449068) (lf 42336231399437) (lf 42336231399437)) (node (lf 107598678076773038304280644) (lf 1035944469373550668) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 927837190347636870) (lf 3342661) (lf 5903651734897633214476) (lf 927837190347636870)) (node (lf 11879686313) (lf 119855089664005) (lf 8560289131788860375062) (lf 11879686313)) (node (lf 14430150867) (lf 9371873826633658515502) (lf 14430150867) (lf 14430150867)) (node (lf 811051) (lf 8265105231896812109908) (lf 811051) (lf 811051))) (node (node (lf 6107160603) (lf 3416479) (lf 999877188910219278) (lf 6107160603)) (node (lf 94905178115550791936065562) (lf 1144009971319816222) (lf 8560136014899087638560) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 1008905280899776564) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175177961) (lf 9371981940512506298464) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476983971) (lf 927837185984806917) (lf 8191237152325639897102) (lf 11476983971)) (node (lf 5570601027) (lf 117656066375710) (lf 8191291214212866113584) (lf 5570601027)) (node (lf 53332690001999) (lf 126452159529014) (lf 53332690001999) (lf 53332690001999)) (node (lf 1144050661371723990) (lf 124807320944660) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 598057) (lf 3178789) (lf 1130525565012131902) (lf 598057)) (node (lf 97318390243469) (lf 8322121735) (lf 8559982887014198624278) (lf 97318390243469)) (node (lf 114912858300615) (lf 9371954890327439704108) (lf 114912858300615) (lf 114912858300615)) (node (lf 1892455) (lf 1144034160575987788) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3473751) (lf 7674566187574735667212) (lf 10805715085)) (node (lf 33538930286613) (lf 1080989263820882020) (lf 6936768489915630878746) (lf 33538930286613)) (node (lf 5973385285) (lf 9371927869829187059758) (lf 5973385285) (lf 5973385285)) (node (lf 1663147) (lf 9371954912317672259668) (lf 1663147) (lf 1663147))) (node (node (lf 4093861909) (lf 8925921310) (lf 6789095451536813932558) (lf 4093861909)) (node (lf 4094124085) (lf 123151745204254) (lf 8191291205416773091360) (lf 4094124085)) (node (lf 136903762043033) (lf 981886979388424246) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007267) (lf 9372063008604333998182) (lf 2007267) (lf 2007267))) (node (node (lf 8412526040113556504708) (lf 98964972421172) (lf 792718200033984532) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1117019159478976542) (lf 7969930293024530235454) (lf 8412670170696942895236)) (node (lf 123710025195735) (lf 102262903504954) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712016057) (lf 1022439171270885398) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1138699) (lf 3457327) (lf 6124958620587021942796) (lf 1138699)) (node (lf 34637904994343) (lf 963886877550231636) (lf 7305658333195195957270) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 810743598760230958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9076870067985174806694) (lf 136347764326476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5704687637) (lf 3424613) (lf 7010555458514021908492) (lf 5704687637)) (node (lf 31339772796967) (lf 1144040758250029158) (lf 8191246166121964421146) (lf 31339772796967)) (node (lf 52232775721031) (lf 98964368441396) (lf 52232775721031) (lf 52232775721031)) (node (lf 131957302001836) (lf 981902374833176662) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 18144022454287) (lf 131948911771653) (lf 8191075022739054264334) (lf 18144022454287)) (node (lf 34638576148511) (lf 1144016568389681182) (lf 7010609514903689986084) (lf 34638576148511)) (node (lf 122610245066907) (lf 1008919572671742006) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131109) (lf 1022421578413490188) (lf 8121131109) (lf 8121131109))) (node (node (lf 2751782949) (lf 8926101558) (lf 891800691847462932) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9371729710346070769708) (lf 8560289163674697580624) (lf 8486466154191170060422)) (node (lf 6510338137) (lf 963872583160873018) (lf 6510338137) (lf 6510338137)) (node (lf 14093884496544902398014) (lf 1022418281220735008) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1022421580158320678) (lf 1335431)) (node (lf 1400875) (lf 102259682131975) (lf 846777889042399252) (lf 1400875)) (node (lf 15638012101) (lf 837764097012875308) (lf 15638012101) (lf 15638012101)) (node (lf 15101206689) (lf 981897974504865868) (lf 15101206689) (lf 15101206689))) (node (node (lf 1171471) (lf 3391803) (lf 972854491231715340) (lf 1171471)) (node (lf 62125695688749) (lf 1080981567373705302) (lf 7674701301061115166742) (lf 62125695688749)) (node (lf 1080978823360086160) (lf 981880382318805038) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905372803301) (lf 8855446074954330406990) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3825475609) (lf 3424627) (lf 675618010907705358) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1144008871808172062) (lf 6936804522011184791584) (lf 11511308765289616048152)) (node (lf 135804653068487) (lf 8265096207105371308084) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114718383) (lf 9371981937213971415130) (lf 17114718383) (lf 17114718383))) (node (node (lf 86441664369572614550798350) (lf 1035922481221517356) (lf 8191183109130111352846) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 963886874261880862) (lf 7010609521500759752752) (lf 1564833)) (node (lf 8389402701) (lf 1117012562409111606) (lf 8389402701) (lf 8389402701)) (node (lf 8523800679) (lf 1022431474152505358) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 122887) (lf 3277077) (lf 1022421581366280248) (lf 122887)) (node (lf 1417261) (lf 117656670355532) (lf 1044942872669356052) (lf 1417261)) (node (lf 5167947789) (lf 8855392013067104190508) (lf 5167947789) (lf 5167947789)) (node (lf 130307766132933) (lf 1144030862041055308) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473615) (lf 3293511) (lf 6936669403027247153164) (lf 3288473615)) (node (lf 1466419) (lf 1026943869269082208) (lf 7010483408616565243930) (lf 1466419)) (node (lf 14698602707) (lf 8412670156396781273134) (lf 14698602707) (lf 14698602707)) (node (lf 1941731) (lf 9150548947436481200212) (lf 1941731) (lf 1941731))) (node (node (lf 120409073868939) (lf 3359103) (lf 6493929531958414721038) (lf 120409073868939)) (node (lf 103916399648923) (lf 954862082686615582) (lf 7969849211738563002400) (lf 103916399648923)) (node (lf 66526426865737) (lf 1026919679409291316) (lf 66526426865737) (lf 66526426865737)) (node (lf 16174948529) (lf 1144037459111149664) (lf 16174948529) (lf 16174948529))) (node (node (lf 88253503491431971867082756) (lf 963865986829303854) (lf 8191327224318187470862) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1080983764853276702) (lf 7674701319752812838968) (lf 13624729795)) (node (lf 53332689936415) (lf 136347764326454) (lf 53332689936415) (lf 53332689936415)) (node (lf 13872496543863466164312) (lf 124809065988116) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1646727) (lf 3309861) (lf 1022431477910601798) (lf 1646727)) (node (lf 130304812884133) (lf 963883578881130574) (lf 6789122477532624715798) (lf 130304812884133)) (node (lf 114912858267791) (lf 9371981911925203976236) (lf 114912858267791) (lf 114912858267791)) (node (lf 108203214755541699262988326) (lf 1117015860944044108) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14027071633) (lf 3277145) (lf 6493992581253686394892) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 1144039658134208517) (lf 6936804518712649908250) (lf 93091568025198314593337380)) (node (lf 5704818709) (lf 1008901982364893230) (lf 5704818709) (lf 5704818709)) (node (lf 8389533805) (lf 1026937271595335764) (lf 8389533805) (lf 8389533805))) (node (node (lf 499739) (lf 113258757996574) (lf 7969687072256372719630) (lf 499739)) (node (lf 8389107771) (lf 8321941534) (lf 8560289137286418513952) (lf 8389107771)) (node (lf 136903762026697) (lf 1144016568389681206) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023651) (lf 1144050653250683000) (lf 2023651) (lf 2023651))) (node (node (lf 88858040197222780681601030) (lf 1008905281503756340) (lf 891797393312530452) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1144046255204073502) (lf 7674737355146901635140) (lf 47834058006599)) (node (lf 140202833862871) (lf 8855364999165921312826) (lf 140202833862871) (lf 140202833862871)) (node (lf 1024123) (lf 1022420479841370138) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10403029131) (lf 3309873) (lf 7305550241306580729868) (lf 10403029131)) (node (lf 34637770711055) (lf 1035944471454072916) (lf 6936768487716607623190) (lf 34637770711055)) (node (lf 53331750412361) (lf 954858784151748654) (lf 53331750412361) (lf 53331750412361)) (node (lf 57731273498697) (lf 8043735292514105196622) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84022336846697872777953286) (lf 3424615) (lf 7010591487311040937996) (lf 84022336846697872777953286)) (node (lf 65425170178103) (lf 136348368339064) (lf 6789140497428692369440) (lf 65425170178103)) (node (lf 52232641372183) (lf 8043618184630142189620) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584211023) (lf 8855446079352376918102) (lf 7584211023) (lf 7584211023))) (node (node (lf 34636831121431) (lf 8321744901) (lf 7305649321597894688782) (lf 34636831121431)) (node (lf 69823216705567) (lf 119852807847966) (lf 7674728330355460833316) (lf 69823216705567)) (node (lf 1126021967331803290) (lf 981901273039798326) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389566549) (lf 1022435872064864268) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288670245) (lf 119855693643830) (lf 1044923081459761172) (lf 3288670245)) (node (lf 4899528773) (lf 7896017206044386557996) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018337) (lf 981886981670387770) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114783967) (lf 1022424878290599968) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 155659) (lf 17114800369) (lf 1044959918857977888) (lf 155659)) (node (lf 7046897705) (lf 136348368306230) (lf 882795691481792532) (lf 7046897705)) (node (lf 5973286981) (lf 810742499248603180) (lf 5973286981) (lf 5973286981)) (node (lf 53332287299617) (lf 9371954898024021098554) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624270987) (lf 3522869) (lf 693631310173995020) (lf 13624270987)) (node (lf 97318524477583) (lf 116557159039060) (lf 6936804516513626652694) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 95665833558062) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66528037642281) (lf 954876379022393422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 963853893275631750) (lf 3391851) (lf 7969840193544191967244) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 1144050653250650119) (lf 6936723457217891975200) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 927840484519936052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523735119) (lf 1035945570361720918) (lf 8523735119) (lf 8523735119))) (node (node (lf 17044242358287) (lf 810742499852582956) (lf 7674593210272011567118) (lf 17044242358287)) (node (lf 11732412989545260630046) (lf 8322121758) (lf 6936804525309719674918) (lf 11732412989545260630046)) (node (lf 8389402715) (lf 116556554731574) (lf 8389402715) (lf 8389402715)) (node (lf 16712114389) (lf 1022401787338113038) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1022418282294476848) (lf 1597587)) (node (lf 3959775243) (lf 1008908580038639674) (lf 1044936275599491092) (lf 3959775243)) (node (lf 5302231115) (lf 1008900880974053420) (lf 5302231115) (lf 5302231115)) (node (lf 1876195) (lf 1117005965339246668) (lf 1876195) (lf 1876195))) (node (node (lf 96216999387275) (lf 3162431) (lf 6124994649384040972300) (lf 96216999387275)) (node (lf 11216124826914795094032) (lf 1144031962157006934) (lf 7674737329858134196246) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 95665833738286) (lf 5839167571) (lf 5839167571)) (node (lf 9150666052579047833768) (lf 1026933973060452430) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14563877015) (lf 3424633) (lf 792711602964168718) (lf 14563877015)) (node (lf 16711622809) (lf 927837185984806942) (lf 8191183119025716002848) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 8855401024664405458996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129722499121) (lf 1144034160576266330) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10625756950164884619280) (lf 94567060701228) (lf 7231979438893234110478) (lf 10625756950164884619280)) (node (lf 1548449) (lf 1080980466318344222) (lf 7674701315354766327856) (lf 1548449)) (node (lf 1024085) (lf 123153624596534) (lf 1024085) (lf 1024085)) (node (lf 7986667575) (lf 124804904730644) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1237127) (lf 3293463) (lf 1022421581634715708) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 123154362794060) (lf 5903651740395191353366) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 8265123224305089069100) (lf 52232238784527) (lf 52232238784527)) (node (lf 130307497435301) (lf 1080981565829988428) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604689) (lf 3490127) (lf 8559982881516640485388) (lf 3288604689)) (node (lf 12148170915) (lf 123153624596485) (lf 8560009910810986151962) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 8265105211006091182126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056431) (lf 9150566961834990714964) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 3506559) (lf 7674521152677973508110) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 1144013269854748702) (lf 7969876233336327274528) (lf 9224227824150620029098)) (node (lf 119311441764553) (lf 1080962874937835572) (lf 119311441764553) (lf 119311441764553)) (node (lf 974947) (lf 9372026978707803340900) (lf 974947) (lf 974947))) (node (node (lf 125905692565667) (lf 1116988374025961518) (lf 828744798566531092) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 1080987063388209182) (lf 7969849227131725791292) (lf 97926090784102505085681668)) (node (lf 52232909873183) (lf 963872580610654266) (lf 52232909873183) (lf 52232909873183)) (node (lf 16712130777) (lf 1022407285433204758) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1253521) (lf 3375405) (lf 1022439175163199568) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1080977169192976462) (lf 7969714098252183502870) (lf 8707655931444491223180)) (node (lf 122609439662223) (lf 1144008871808827436) (lf 122609439662223) (lf 122609439662223)) (node (lf 135805324288199) (lf 125352647884876) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5570224147) (lf 3539291) (lf 8191093036038052151308) (lf 5570224147)) (node (lf 134702591025317) (lf 1080990363466727526) (lf 8191201130125690634266) (lf 134702591025317)) (node (lf 134154915848402) (lf 1080959576402952238) (lf 134154915848402) (lf 134154915848402)) (node (lf 7315693613) (lf 1080980467123880020) (lf 7315693613) (lf 7315693613))) (node (node (lf 270349) (lf 119855827861534) (lf 6493974567954688507918) (lf 270349)) (node (lf 12685107381) (lf 963872580610506782) (lf 7674638258362913259556) (lf 12685107381)) (node (lf 9150562459341049888920) (lf 125351037075510) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2056371) (lf 1022405085738827788) (lf 2056371) (lf 2056371))) (node (node (lf 127005338427555) (lf 98964972994612) (lf 738678302235164692) (lf 127005338427555)) (node (lf 118210990497987) (lf 6862972516317008347180) (lf 7969930297422576746566) (lf 118210990497987)) (node (lf 140202699579599) (lf 8412670162993851039802) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056411) (lf 1022435873004388378) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089185) (lf 1022420480512458788) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 9060712502) (lf 828753594659684372) (lf 15637749927)) (node (lf 7047159881) (lf 94566321930284) (lf 7047159881) (lf 7047159881)) (node (lf 123710025179297) (lf 1080966173472718906) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155085) (lf 3522871) (lf 792710503452540940) (lf 1155085)) (node (lf 7010555477762724118670) (lf 981902375437156438) (lf 8191183113528157863958) (lf 7010555477762724118670)) (node (lf 132506252353743) (lf 8855274920576303972398) (lf 132506252353743) (lf 132506252353743)) (node (lf 136904835916005) (lf 9150548944137946316878) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1677910037) (lf 3408241) (lf 7969849200743446724620) (lf 1677910037)) (node (lf 1515577) (lf 139647037456508) (lf 8560036935707285307424) (lf 1515577)) (node (lf 135804653084887) (lf 1080962874132234292) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114734831) (lf 1144031961553010774) (lf 17114734831) (lf 17114734831))) (node (node (lf 52228882915343) (lf 927836090164428844) (lf 7010555459613533536270) (lf 52228882915343)) (node (lf 140200551866543) (lf 1008919572671741982) (lf 7010609516003201613862) (lf 140200551866543)) (node (lf 745557) (lf 1117010363385823286) (lf 745557) (lf 745557)) (node (lf 16443416757) (lf 1022408384407977998) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 106501) (lf 3326217) (lf 1022425978875985968) (lf 106501)) (node (lf 11611234443) (lf 102263507877946) (lf 999902477677985812) (lf 11611234443)) (node (lf 13893197963) (lf 94566322110508) (lf 13893197963) (lf 13893197963)) (node (lf 1876069) (lf 981901273039798348) (lf 1876069) (lf 1876069))) (node (node (lf 927820697673220230) (lf 3195205) (lf 7010438364923710062604) (lf 927820697673220230)) (node (lf 11879702697) (lf 1080983766262743130) (lf 8560226081394077073430) (lf 11879702697)) (node (lf 6107586627) (lf 8265069182209072152622) (lf 6107586627) (lf 6107586627)) (node (lf 909411) (lf 1117005965608026190) (lf 909411) (lf 909411))) (node (node (lf 972878685320454294) (lf 3219847) (lf 891790796242714638) (lf 972878685320454294)) (node (lf 94905178124558541550665770) (lf 1080959575597105182) (lf 7674692299359418548256) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 9371927873127721943092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312605488510795824) (lf 9371972933313251541088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11208532131) (lf 95666571755566) (lf 8560145012202737745934) (lf 11208532131)) (node (lf 1450145) (lf 981902372551442462) (lf 8560172052492199690288) (lf 1450145)) (node (lf 53332690034767) (lf 125352647884854) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114783975) (lf 124806381305876) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335889) (lf 3490079) (lf 1044959920737026108) (lf 335889)) (node (lf 95119232770189) (lf 136348368306252) (lf 7674539171474529533974) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 8486511174787770613804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8707908163813707907236) (lf 1080983764853276748) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10805715087) (lf 3359063) (lf 6936696424625011425292) (lf 10805715087)) (node (lf 837768498751226002) (lf 1144037459580928096) (lf 6494001596149522546714) (lf 837768498751226002)) (node (lf 48933972369429) (lf 8265123225404600696878) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859755) (lf 8855446078252865290324) (lf 1859755) (lf 1859755))) (node (node (lf 4093911067) (lf 95666437472286) (lf 5903651735997144842254) (lf 4093911067)) (node (lf 9224227823600260169882) (lf 116553870131230) (lf 8191246169420499304480) (lf 9224227823600260169882)) (node (lf 136904298930391) (lf 1144013269855338548) (lf 136904298930391) (lf 136904298930391)) (node (lf 679987) (lf 1080990362728530022) (lf 679987) (lf 679987))) (node (node (lf 6641602578041397330052) (lf 1144009971790233646) (lf 972859988789870612) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 1117018059967332382) (lf 8191327249606954909756) (lf 125908377215173)) (node (lf 69825364418591) (lf 1035930175722324026) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114393) (lf 1022425977131155478) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1646745) (lf 3522861) (lf 1044959923018727518) (lf 1646745)) (node (lf 1433647) (lf 113258758373454) (lf 8191093041535610290198) (lf 1433647)) (node (lf 8781587041621250719886) (lf 8043591159733843034158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9076870068535266394278) (lf 1117024657037197388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 3514795) (lf 7674593209172499939340) (lf 12013756563)) (node (lf 1098979476296319140) (lf 1144040757645852677) (lf 7969849208440028119066) (lf 1098979476296319140)) (node (lf 1761367) (lf 1144009971320455214) (lf 1761367) (lf 1761367)) (node (lf 16175177957) (lf 1144030862041382996) (lf 16175177957) (lf 16175177957))) (node (node (lf 499733) (lf 125353251864606) (lf 7305631307199385174030) (lf 499733)) (node (lf 103916332548268) (lf 1080966172666970142) (lf 7674674287159932289060) (lf 103916332548268)) (node (lf 6376087579) (lf 139646433067062) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 828739303894351884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1035923583082487942) (lf 1144013269854748679) (lf 846764694902669332) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 8264925065921484406828) (lf 8560262136579375169606) (lf 127008023109831)) (node (lf 1144037465621446862) (lf 8043744288718243676218) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 69826438225983) (lf 1022407286104293408) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1597573) (lf 1974497) (lf 1022413883576811558) (lf 1597573)) (node (lf 12416589993) (lf 139647037456438) (lf 855780690384781332) (lf 12416589993)) (node (lf 15638012103) (lf 8264979109117012951084) (lf 15638012103) (lf 15638012103)) (node (lf 15101272273) (lf 1144016568390221882) (lf 15101272273) (lf 15101272273))) (node (node (lf 79174300680324) (lf 3277113) (lf 882782497342128140) (lf 79174300680324)) (node (lf 8781505959783715618958) (lf 1026938371710943318) (lf 7969840199041750106134) (lf 8781505959783715618958)) (node (lf 132506252353681) (lf 927837185985052718) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789404873) (lf 8855419053356566134862) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214797333) (lf 3539313) (lf 8560226075896518934540) (lf 2214797333)) (node (lf 66524279119897) (lf 954857684640038942) (lf 7674638256163890004000) (lf 66524279119897)) (node (lf 135804250415255) (lf 8412643138097551884340) (lf 135804250415255) (lf 135804250415255)) (node (lf 16040911055) (lf 8486529214475047567450) (lf 16040911055) (lf 16040911055))) (node (node (lf 52231030431767) (lf 963864887183458348) (lf 7010591488410552565774) (lf 52231030431767)) (node (lf 12819308705) (lf 1117005965339246622) (lf 7010591507102250238000) (lf 12819308705)) (node (lf 6510256205) (lf 1026940568519524406) (lf 6510256205) (lf 6510256205)) (node (lf 8121147495) (lf 1022421578547707918) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1155205) (lf 3178773) (lf 1022435874480783408) (lf 1155205)) (node (lf 12550758563) (lf 113258623778892) (lf 999903577189629972) (lf 12550758563)) (node (lf 5436448837) (lf 8043735273822407524396) (lf 5436448837) (lf 5436448837)) (node (lf 107598678076773038304280612) (lf 1080980466318344268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1187857) (lf 3162439) (lf 6125012663782550487052) (lf 1187857)) (node (lf 11879686289) (lf 119855693922394) (lf 6493974574551758274586) (lf 11879686289)) (node (lf 14698586323) (lf 7896161322331974303790) (lf 14698586323) (lf 14698586323)) (node (lf 614443) (lf 8412679184486756958292) (lf 614443) (lf 614443))) (node (node (lf 6107389979) (lf 3441021) (lf 5682272792713718054926) (lf 6107389979)) (node (lf 94905178124557991190806554) (lf 98959670804510) (lf 7231979448788838760480) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 9371954894725486215220) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175177937) (lf 1080987064193646688) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013854883) (lf 927837189810274350) (lf 8191246159524894654478) (lf 12013854883)) (node (lf 13356277955) (lf 1144031961552699422) (lf 7010609525898806263864) (lf 13356277955)) (node (lf 69825498701911) (lf 1144040757645852726) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 124807723646996) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605869320014184452) (lf 3195173) (lf 1044959920871243838) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 9060712524) (lf 6051252714582900473878) (lf 103915728511117)) (node (lf 114912858300559) (lf 1026915281362780204) (lf 114912858300559) (lf 114912858300559)) (node (lf 57731273252903) (lf 1026943867054456908) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 3539287) (lf 7969714092754625363980) (lf 11879456909)) (node (lf 31339638464533) (lf 1117018060839911524) (lf 7010555466210603302938) (lf 31339638464533)) (node (lf 7852466261) (lf 8486511175887282241582) (lf 7852466261) (lf 7852466261)) (node (lf 9224444023323630321834) (lf 8486529211176512684116) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 221205) (lf 102263507337246) (lf 6936669404126758780942) (lf 221205)) (node (lf 68723570860085) (lf 125351036895262) (lf 8560226086891635212320) (lf 68723570860085)) (node (lf 123709622493385) (lf 1008908577555300406) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007251) (lf 1144040757646032998) (lf 2007251) (lf 2007251))) (node (node (lf 8412526040113757855876) (lf 98964972601396) (lf 828746997589819412) (lf 8412526040113757855876)) (node (lf 1026937276495052932) (lf 126452159528990) (lf 8191291221909447508030) (lf 1026937276495052932)) (node (lf 123710025195727) (lf 1144016568389828666) (lf 123710025195727) (lf 123710025195727)) (node (lf 16711884985) (lf 1044959918186889238) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1006739467) (lf 3506479) (lf 6493893502061884063756) (lf 1006739467)) (node (lf 26941189316623) (lf 981901275925528660) (lf 7674593214670058078230) (lf 26941189316623)) (node (lf 1712209) (lf 9371756733043346669614) (lf 1712209) (lf 1712209)) (node (lf 1908841) (lf 1144050653250650188) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 3457381) (lf 7674638245168773726220) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 131950321827952) (lf 7969930273233320935450) (lf 31339772796951)) (node (lf 52232775720983) (lf 1144013269854765108) (lf 52232775720983) (lf 52232775720983)) (node (lf 1957999) (lf 9371927891819419615318) (lf 1957999) (lf 1957999))) (node (node (lf 34636831121435) (lf 131950321729566) (lf 8560009904213916385294) (lf 34636831121435)) (node (lf 69823216705591) (lf 113254932774942) (lf 7674692301558441803812) (lf 69823216705591)) (node (lf 122610245001371) (lf 1117005965339246646) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131093) (lf 1022424876948422668) (lf 8121131093) (lf 8121131093))) (node (node (lf 3288670247) (lf 113258757996598) (lf 936836688792256532) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 6862999537914772619308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338129) (lf 8265123232001670463546) (lf 6510338129) (lf 6510338129)) (node (lf 14093884496544365527102) (lf 1022420480244023328) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 936839988602601510) (lf 1204363)) (node (lf 3154485291) (lf 927843786745823290) (lf 855785088431357972) (lf 3154485291)) (node (lf 14564335817) (lf 9371783753541599313964) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976446263456) (lf 1008919572671742028) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 43433863667727) (lf 3440955) (lf 999876089398591500) (lf 43433863667727)) (node (lf 62125695688745) (lf 1117010364258517078) (lf 7969849206241004863510) (lf 62125695688745)) (node (lf 1080987069898670224) (lf 1008901980485681198) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9150666052579048063176) (lf 1008919574550937678) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5972959257) (lf 3539315) (lf 693632409685622798) (lf 5972959257)) (node (lf 12416622761) (lf 810743593928343582) (lf 7010591498306157215776) (lf 12416622761)) (node (lf 122609976533143) (lf 8412670159695316156468) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040714415) (lf 1080983765658763354) (lf 16040714415) (lf 16040714415))) (node (node (lf 86441664369572614550765582) (lf 1080958477495304236) (lf 7010609502809062080526) (lf 86441664369572614550765582)) (node (lf 12685090977) (lf 981901273039798302) (lf 7305757426680649449520) (lf 12685090977)) (node (lf 794701) (lf 119855089664054) (lf 794701) (lf 794701)) (node (lf 8523800663) (lf 1022435872199081998) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 188423) (lf 3293461) (lf 882806688678707256) (lf 188423)) (node (lf 33538393350181) (lf 117656804573260) (lf 972891874627551252) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 9150539918246993887276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307766132901) (lf 981902372551442508) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957263) (lf 3342663) (lf 7010456379322219577356) (lf 5435957263)) (node (lf 3691421747) (lf 1080987063388209157) (lf 7305631313796454940698) (lf 3691421747)) (node (lf 14430134467) (lf 8855392014166615818286) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 963886876812034132) (lf 2056429) (lf 2056429))) (node (node (lf 102264984453258) (lf 3383707) (lf 6789077437138304417806) (lf 102264984453258)) (node (lf 103916399583387) (lf 1008905279020367902) (lf 8191210140623480274976) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 9371972909123995729972) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8892402629997261095088) (lf 9150621013826612281444) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 1008901982968873006) (lf 8560289127390813863950) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1117012562409111582) (lf 8560145035292481929272) (lf 14161600707)) (node (lf 69825498701855) (lf 1144050653250650166) (lf 69825498701855) (lf 69825498701855)) (node (lf 13872496543863466164280) (lf 124809468690452) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1187973) (lf 3162407) (lf 1022435875957178438) (lf 1187973)) (node (lf 130303739076749) (lf 963883579015348302) (lf 6936696430122569564182) (lf 130303739076749)) (node (lf 131406606508239) (lf 1080958476891324460) (lf 131406606508239) (lf 131406606508239)) (node (lf 108203214782563297027211302) (lf 123153624596556) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14027202705) (lf 3293529) (lf 6789140486433576091660) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 1144039658604183652) (lf 7010591495007622332442) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 9371954891426951331886) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194637) (lf 9371972926716181774420) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214764557) (lf 116557158711326) (lf 8191048001141289992206) (lf 2214764557)) (node (lf 4094074925) (lf 139646432886814) (lf 7010510435711887654948) (lf 4094074925)) (node (lf 136903762026649) (lf 113254932774966) (lf 136903762026649) (lf 136903762026649)) (node (lf 2023635) (lf 1022395190134030348) (lf 2023635) (lf 2023635))) (node (node (lf 88859811084653856798556166) (lf 1026919680013271092) (lf 936833390257324052) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 136347764326430) (lf 7969885260326791331908) (lf 56630687948871)) (node (lf 140202833862863) (lf 9150512904345811009594) (lf 140202833862863) (lf 140202833862863)) (node (lf 1040507) (lf 855768598240018458) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11476770955) (lf 3326257) (lf 7674485122781442850828) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1080980467727859796) (lf 7010555464011580047382) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 963865983540707374) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528037642343) (lf 8265096221399022469198) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517438318590189256710) (lf 3457383) (lf 7231952416195958210572) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 136347764326407) (lf 7010501426313609642016) (lf 31339772698647)) (node (lf 65427317907479) (lf 8264979113515059462196) (lf 65427317907479) (lf 65427317907479)) (node (lf 7584210991) (lf 1008923972597448790) (lf 7584210991) (lf 7584210991))) (node (node (lf 52229017165847) (lf 8926494750) (lf 7674584203072756809742) (lf 52229017165847)) (node (lf 34638307647519) (lf 123151745384478) (lf 6789194543922755797030) (lf 34638307647519)) (node (lf 1126020317460381850) (lf 1008922871206674486) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8389566517) (lf 1022439170599796748) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825541157) (lf 123154228576310) (lf 792723697592205332) (lf 3825541157)) (node (lf 5436416071) (lf 8043591158634331406380) (lf 5436416071) (lf 5436416071)) (node (lf 53332689952801) (lf 9371927876426256826426) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114783935) (lf 1022425977802244128) (lf 17114783935) (lf 17114783935)))))))
set_option maxRecDepth 524288 in
private def p36285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99aa9ac65b2a160cbaa99c875114154c68b482d72241247649484a5123921c649f8870aa5f06ec807552d806e00ec8508633212d23f6386866e918700ec275464b8c4e192a34ec8fd1252230a325c7850d3a192aa95c32305dd54a62a4852491ef245447b55278ab213a2a92c7010cb120a6490882900ad23264648056904f015c41381bcaa471dec371862305de0bb40dc83510c6e1faca90c8f5125224da420c92d1081246e49a891b0ea1547e27c8a5e907324bc41c551d86ae305aa8cc5872a31546e76085a31c9954662c8858d1c61545e07180fe8b17545ca8c8e5f0b163b4aa8cc5830b0a38eaa8bcf131ca6165c7645515824e040aa89c89510f5125e24b8072aa2324a4445550f8f025436494891d923a1d42441c94105ba24d444148db9242236a418c92d1061542e47f88a0aa130ddc1bd8c86aa0f0d6c1ab898695c70374039482790ae209a2a1c5431057015c41588dc919320a449088c890b3248442c4adf95be2b8c039550581a601ca0a2c12d00e5050e0a2801f0285540e15688a58e260a52276c333114a15c2272c4e50eae13b2a80c7e70e3610b4402875f0af153fea73857f0dae1314261822f045600aa473c3bf076e138a452c8a51156239aa7ec7e306ee52f2a72c7a729c9234e49488d2a9f723bc46354f991562292a7bc2ab052153d6155829491ff245447f54798fc60ddca3c54f38fc60b0c1ba832e927b24f444d87f38fbe1fcc3a5832ea9e350bc49854ef8e5a0a6c14854eda9321b5aa41c625290553ae3ce87010fe153a606880aea9cf1b343b4857ea9cb03ec18654e387be1962a70c15102c6476aa6fc41d00e54fee3f493f9069a4fec16582cd294553764158056a7f31fa436a823704724fe244ac921112922664758898a9b712ac28148239046219a484c6fb0fe11ae648486b8a9b31bc4a59c42d2965535e3898290a9ab1c4c36b549f8fd21db416582cd293e1602a69c4c3005553463f4857b0eda0d3a499c4b70af1207e40f8932a99f11ec39754cd904624c43f554cb8fd208cc1c4834aa99308cc36b54c78fd208cc1c7871d100a1d841a754b1a962234aa62c7590eda139a470c93f11c150b63f4813d086650b4a6247f78fbe1fdaa62c7e9047204f41a654c380d601bc0d554c18e0e1fdaa27c711289d52fe04f91aca97b1e843fa546580ae519418e54bb81d20502a5cc0e90215159629985028ac315840378564897312e425d802aa4e703ec1bf81db24e552de3f494b69a2316a468854b787162012296c09d08e1149e296875f0a4d52d638487df0f420e043f954b38e221b5aa58c929128552be217842b005551ce2169472a95b1f7c3ce87010fe5197e312865ea95718a438b83ef0f6619d2a54c20f04121932a53c6290c5a07aa482c823120a1ae2472c6270eb2500ca1f820f0c99208641088e4a94b24d447154a38866527aa50c08b0276527e218802aa93b009c0a0549ba90e250aa4cc62b0c5a00aaa4bc79f0b961fc2460c91511815256103820126d9524e9ff890ca9231b84a42872d10e224fc486548f8df652363ef87f2a917189c379944ea91351b449e487390e6521e49488fca90b087c14e827e920f241c35c548387be197aa40c8ff122a2352a3fc4770e5d51f63fc947ba8d609faa3cc2c3065d51de11182c3066d51d62538500a8e712f42bc47f18fbe1fc2a38c4bd0a5d51be05a80b30106033c068931524fe05cc96b546d927e24c243ac91510e951ae43a89151289041605a80b3003e019c082546983d21c640f65467809207a438c943e86370c6c02b9465912e20ae485882aa8c70edc1f942f3807208240d781d285d30ba43ac82f2812b00dc12b8094a8c312f42bd545f858a0d1aa2ec7610eda1492284c5090a1e1dba9a6d45d269a0ffc9a9545d8802102c9a5545b835e0742a2cc35b2815515e313862b07a5515699c840326815146a2786d70fce05229a4d451269210149ab5343a6860ffc1fe9344a6874d2c2029342a8a706d411d5451881a10249a2544f8fd208b436b544d84060c62a25c13f02820d0c28ec5770dad146628e85190edd512639c84a2a88f012c20b8072a88b12dc0a0544384b6510601b809490af24bc42b543d809250f2a1fc209009206bc0f64285850a50eaa1ec1ed002a01caa1dc049041607ba45bc92d116d50e619b81a1113b227449a884aa86f0de404f819ca86b1f7c3d083830ff150ce25b941d8fce175ca0e543180ce158aa17c93f1135127e3ef82c30f420cdca0b87f289331264035849ea85b1db42c053f7a7ee1602a15c7e9045a0da41a554298fbe0dec38482230fee505c199540d8c461e04373940ca84f0b1417854258c4e192aa11c1b90536091aa10c32305d9507e07d819aa8231f9ca08541d885a15e2a0dc7e7097a17842168580a8331dfc37583610fd5504e3ef9418a8171f7ca0988231262502c44e881f128250663fa87f70e821aac3f5540b86621d14a0554179282505649a889ca8271f7c44d893d06621d2c3fa5411897a10b42f08578a81f0b04197540d837618e2734c59f1cd1502e19986ad0fd5502620e86a6a80f09941ca82ea920f24d448354058ee61ba43f55403859607b2a00c3b708221e143c383d4a7ff24fc49e53fd9042251a9fdc57f0eda0d329fcc57f27ef130c262802a8d4316d421383df08951a7e34f80710d41) (ReplayFast.packedGroup 6 0x22d402b55b991de248aadbc91b128156d618782eaab67020c05655b181d256be0928102ab5b1dd433d87beab57086c35355a98d960d2aad3c295052e08c40f6487d90fa2092ad2c233068d568e1608330ab430b3c010813eab3f020c05a559d818e566e412887d054d5666420881ca9d3020ca745597810602baac3c0e9027d1a8623c86a0aafb03740d555778a1a15a2aabc2030635553e10c86a2aa830adc15a8072aa6b03a408155258eee14ec3de5523904a21f415455178a4e14942608102a9ff1754a71c4bd0af152f61118336a9230864353446d8d9211b2a42c3b707e951f629a87bca8ef5574a9a54398fba548aa07c7e729fd13b63f184eca7fb1f7ca3e53f78fc650e2043c045010d24fe313957c926b0a74a48492f8fce4fda496c37f2b0d24a63d194e2893f0ddc24f46a18e061a82493c62527f924863f39576923f0584aa049198fc6503a48ac03f2a2d244e312952492171bc4aab49038de2553a472c04911c9240637f9484820b011c08248f986e651da47ac7df29791976312865c86671f8c19946358c4618d232cc6250cb106fe01981be838300cc0e041bd806606f21e3c035078d0f2601a83c8820300fc08040ff807e03fa07ec03f01f903de01880f6814300f405040a5807a0292051c03d0145077e02081de83c301040f041dd808207720e1c03303850f8e02183e287cb010c1f243e180860f823fac7df0fe9196e312865a90d324d443448f3926a23ca416c93f105923be49f88f8919f24fc46748b1921622c2431c90b10c5216e485885a906b242c41a48bb921622ea455c92112012186490886090872484421483b924220ea447c8ab111d221e455888690df22ac437485191562142427c8ef109d1ae648a86b891d7245448948cd9252249a442c929110922a649488f4896722a425948b5915222d2465c8a9119522fe45488be915f23ac481487d91d621f2432c8eb10c92176475885c914f24bc457481b925a206a42fc92d114d20be496885e8ea3247c3a8482d92321d42259c8cd0965015e4178056904b20b402b481d904a015a007c81d001d53062e4837d02720cc43a787df06661adc3a586b30fc22504471c93511c615c2a02c7df29810cbe3f1832e866f1f8c19b43318fc60cc219ac7e306691fe63ee94048fc31f7c3fc45718fc215c231bc6230c6d18e63118638ab170114ac555798c5655e2a8ac0472a2954ae3c4952aa9d30114a7454738fce51caa81c2292a0554062f29500a8cf0824a335469809251a204ac0d7012952a631394a8a8c7012ca3154b9808e52e2a4bc707292d51863f39460a8bf1fa4a2f545b8412516aa21c07d288507a602481e883d701240f541ed809207b20f8c04903e10fd602583f487f3012c1fc43f380960fca1f8c04b07e10fde02583f6900b1f9440241ef809207ba0e8c03903a1500e02494028afb1f9c2be457b8fce15ea1a7c7e9069d16063f385808af31f9c2bc457f8fce15fa499c7e71265026601b8098812f00dc04b43c18c560f02058c045016102d602280b48ceb18a433a4107808e041a085c0470215042602381088167011405940ad808a02b2057c045015d026e01b809a8207011c081464d8c4e1932328c6270ca119ce31486728ce318a4338466f8c5219ba336c6290cd9073e01c81ce83af00e40eb41d38072074a0eac03903a90f4e01d83d287a300ec1e843d780760f5a1eac03b07a90f6601d83d8868f1fa41a343498fd20d221a5c7e906950d363f4834ca8331f74a0c464f8c4e193a329c6270ca5115e0228456ab131f74ac4464b8dde192aa9bc6f12a6d539e3f394e6a94f0124a5354578076515aa00c03b2801206e40d800eab2b032c18d559384ee2c82043c0ad010a021c36b559187ea18ac1df876eab1f42948e08153248d56363678239046e1dbc25fc4bf098200aa9fec7010cb5231e3ef8707089e1fe49fe88c688af034c22b958b810e02baac4c7e10fc637f2ac3c7090ba2027ca1a946b05055616ac285cb0ba22ed2ac2cb992b07173c74842478dce06ec1235581aafe16fc2d88bc0aaff3c4c2e48bc8aafb18b436781d304cd55ee2138479089d549e3c39526aaf3105420d83c0aacb559471d858f1ca555de3c384b70edd55d60b18167213d55ce98191fb05ae4c9aab8d1f7224211148fa556fa1a255b60b691f0aad746b49eb844527a555a68a7907302a64482ab3c01900360502ab2c5a50b263b22ab1c32305d153363ee94ccaac300ec2d384eb151523c69ff88f0aabf0dec1b98a12aabb26244c283731315556631287050f4a5562aadc5a713f154d64ce8989130a262c31287050f4a076c1119534aaab1dec111837b2aa955660ed865aaaaf0ae413655558e1224f63ee893caaa7046418d554b9436168c510489b8076552a411c823113521ce439827eaaa31dec37187eb8fba1faa47ec62911f9553e15c822d04cd5536aa191d8911703ec494888b060d21b648a886caa971564272554982a63f62aa3d2b723d6054c86555398b4227faa07c223281d23f634a87ab11f951b601b80392a7124f63f5946d12794f0e9e193ca918b245446253c38c664f0aaa2c5c10fe1550eaa090cf02a64aeaaa0c14b02be42f2a66d4cd113554fe285876eaa7b0764148552b807254aaa9dc7e304460dcc1975539a40a4bfc0af90e2aa6f00dc01c82ad0452)) (q (ReplayFast.packedGroup 6 0x4ce4203933707f614e4a42851b076e14c466dc3d107a623a63c584e68d1320d4474453987f6102c99d84012672101c99b83b70096103c9a0807500aa195433593090a721ce43448cdb01a6036406f83d322da434498a862f0c8a09dc97f81ad2d8709040ef96c5037d336e1fd840b093a4cea344c49107a61a4ca6f453988024ce4207934107f6102c99d8407266e0edcb61933f0bea5b24344840b2676100499c845d22da0fbc20793410cd64c243318407266e0edc1fd80df262a0a5c1e982770d1e331c29c8cdaad93100499c840f2682199c33183fb08164cec2039337076e5b0c402866b26124cfc02580752d92034c06f916d052e4c5413b8caf19be174459656c9a9be1a6425056c388b2147c1f846898d12128a320d56f0ab701f404b407580ea4cf4203933708024ce41db840b2676103c9a083fb1ff23fec2ad86412d86116c22a83d30c7a1b5cb56956ead870edcb0383f08c830edc32083d2ad7b02240a0483f87e61a3424e455b80ea4cf4203933708024ce41db83fb07a101d602a83fb024e04b4930931f23e25af4b61807526760ffc202840d26724cdc9a0948507d619ac32a930905fe20fc2ad83d50c5e191497f82d7035a07040f096c5905e215241fc075267610349a08405266e0ffc99c96bd07f65b1441f94490ac120feb5e80752676101499b83ff2672521420693410cd64c24093926123e2038c096931f00da014c02a83fb0992157c354862f0c8a4bfc16b81ad01ee070442e883ead8b5af403a933b080a4cdc1ff9339290a10349a096c307f60fac344c68d07a501d630b80750d125af4b6256c785fe06b40f056c58fa61582a24c3b7290a1a3c1ea468987f64d04a2a84092d7d01d6b6184412d7a049c93091f1025a4c7c033805107f63fe47fd84c90ab651249a094550812116422e845b08aa4cdc99f916d09c20edca4281950caa128c1e987210c5e1a2441980a300ea01dc868944111571bcc36b824f0c991a26071805300aa20ec42188ab01ee03f41888688a893156c03383fb28915b0eb5e96c12676019c1fd861709355b061fd83ff080a4ce4ae39336ad7b019c1fd854b0aa25af424d933b07fe101499c96bfa66e0edc1e856bd87f65afcb5e944926755af61fd83ff080a5af499c56bf87f64d04a2a84092d7b0fa41e89336ad7701dc05256b9a676101499b56b78fa615a2b5ac64109c20f52b59c07b019a02ba3f9d3ff285e1fca3a6c7e30e8e1ae445089450fe51d1e3a3874d2d635234b57d417065d5ab603f96ab81b2025ab54c21103a55a26a579688a9bf00eca6f56a7897a14a2b52d2152406090484956a3919a1efaa90d5210c691d2e3a5832ead4302f405d9316ad3f032405f9166ad3b210c07e5207806200d40199206a047417c811865720d93cee79d867b1e5d1df6375877d0fd55a6e3ce94ad2936244aa42c41129095a664668942ad2f06b40de569584aa0742496c1db12595a4e116834aad2304ac2b1806b03555a3e06a809aad1b048c084568b819e02cab44c7170dad5a1e03e8140ad0b020c0a05683819a026ab40c18722d959fe23c8e46ac97129cb25567d84660d3ab3dc7950fe9131e07884c700460502b3cc0e9020d59de15f8306aceb087cb1856739bba11e46e856718f1e1dba9fec70927f959be38b87b307de19b2b36c4230d5159ae0dd87810c6d59a61c188f4accf1adc19b5665870a1fd2b31c3852cc524661ab8918acc71c243fb566186d257aab2fc7972a1959761148294acb71c741c788049a33343c23c8d18ab1b0b14ac6945eacb310a43858452acaf0cf43b754bfab3e52fab2ac1db29c9594ea5786d6aca31ecc3b7564f8f1a5092aeac7852ba957de38e95f6ac7f1c04b1f8943286958ce1c49632ac9b1c1ca1a564b81f6592629a8502ac4b0b0cb12564786fe58c2b22c2c50699590e0e6864cac83526caac563f8c4a1e94a86563d858a0d22b1dc3751c2158e611c834aac6f19dc3375635874e4b82b19c2332bb558c604f870b050158be0b98177253d58b607d8537253d58ae08594b901d60d22b14c2c329c9589e04f870b2af5159607d87a7094e1592b12c2bf1a0150863c49420ac471b54134562181f61e9ca6d561f8852027c385844eac3b0b0c198561b824e0422b0cd6191a8e0d54707561986c60d746805617841a07bab0ac06900da06aab09d61306c60d7c62f56139a8e0d946015611825206ac0348328a9db04f409d834329d9583e03583d2ac1b1e2c20883d2ac17139c27296098f160f4ab03c4b509cd581603384a2ac0704cc1985601858a0bb2affc339028556a6ad48804abfb0e9414855fb84ba1b5aafcc123020557de1c68804abeb0734af9c6f30ca557c6033856aabdf0e2caf14d699b7216a46b455ed8e3e1b5aaf5c22d068d57a63568336abcf0b143b744879192121aaf2c0850169578e11695daabc308dc11c84b8abbf01fca2055dd838a0992aeac7ab2ba9576e1b3945e87770eec1e855d987125692a58d4b10a05575e33b83db0cd9575634795c98cda19cc35d8719295257240f455d38cee14c43de55d1896e138aae7d4890fd5573638c866cab971bd436b55c9835e1932ae3c3b707e157163f594f10661570e38a87af082a108c33655c18e2a1ebc33a866d041e1aa2adfc4b509c5029e11a80a7052956f6081852aab77083c0f448b5878e) (q (ReplayFast.packedGroup 6 0x18a43d984b52ce15c5e49187c0ae2b573c3f849298c4a24a2b89c19322d55c463b6857527f20d3ab87c6590f7a0f6c2988524ae1b0fbcb3796ff0a5e19d4a8a820f004a07a2b85c5e310095c2607d9268ae0f04940845705869a0e4c1a7570380ce040aa5bc71b296d527e2c08433293d5c0625e8524adff0fbc3d98524aa8b1e7caa256fd8aea4feab7dc6f304d15be634187bcadef0b4c31b56f580fa0d2ab79c943119a1ef2b78d4f912925232b77c5d528c15bb648b87bcadd75234359832e899f2214466950d05be133c3e056e98f7e5b9e4668910adcb1ecc33656e3ad325232b70c2bf10595b7e20e83d2adbb1a3c3ed56db87be525c2e58945118a112ab6cc5e509315ade110832e994b19dc14d872c99171bec3ca86831cd25232637c1cd18db099413582b7012d2fb621883d297d316845f4955106a20d941b1835d0b4e16542d48c99191632943bd86dd0df61a0c636879518de2fb4162878f2cc256d41b8948c98db5adc636541f8706507ab5bc4b70f2a0b143c795b5291a1fc41b885ab28be1b542bc55b5928a250c47b88cd0c6e1efc0dc95b497d32fa4b5b96d786ba5ae62d48c8aad6f168436e87eb0b521dcc652cc9f102a3292a03d6b9128932862ea852497d31b745f483510fd616a43bf836718d92fa62d086dd0b4e16542d48be90fd61dc43b98c99193e327465284b70ab2139a5f4c5a906ca0d8c6368be91941066e427819a97d31e341628be92d6e598411686f3280d5b560e686f304c95b4e479890ead475a8c4a156d1896a15a2b60c6830c69245e479892490df21bc48b56bf8cf218d2b5cc8eb0e595ade65081cd17d15ad63bf83570fd55ab6a4987f0ac871bccb21558d8fd25632734d4930e55311e7348f308b07311c2c18c370b0e31022c1c5830b323132623cc39188e1634629556d85ae06f2a2ac10701db03b4075876ea89301ec066809683cf08c40f393378e320a427fdc2cb046e0d3268fc6f30c9920be41781dd04de02b2455c78d0ca5216e45f884888e70b5c26d84e905de347a236c46d08e520fe38a8804906f1a9c3ecc06d0ad11f2e06f84a28ccf019c2b4466381b21282320c0fd001a077229cc7530ebe139a285c12b0ad1116e074951488ab1b0436a826487ab07fc019803f0226537202ac4df09c21dba029c053262a015406b956e80eb185c251405380a64ce41ff933b2ada434406c8055a3e219040ab92bc80a755b486883fb00a6015406c933b080a5afa02ac539267a0f5428a92610a16143402a83fb00ea55b486888ab00a61f2c01b829b1ff23feca23820f04364c2498f82ff08aa4cec2029337076e5ad4a31876f28e6198c22d83b08cc7498499f92bd0ade062c5a9445b81de01f419e814688ab01d429c933d07f6014c41f956d21a222ac29c87d326790f56029956d21a222ac29c933d00ea0fec3e9856680ab014cab690d1115600dc29c933d00ea0fec02a856728921a6c99b9447080a036499d4055aada43440298055115619ac33183fb00ea14e499e80370a1a14541f783ed08aa511c34983d5266e101430b933a88ab498499f930905360364066933b22da0a5c13b8447032a2c9a02ac8ab006e14e499e807507f615ac2b1868f0d360fb4a2383d501b25ae2029d56d21a222ac29c933d07f6115499d8405266e014cb6094630a8a143428a86630cd64cfc2fb96b32612498499f829b22da0a5c13b81951659014e29c933d08aa4cec202933709c2137c1db804b2ada4344455807507f63fe47fd80530a8a1564a4286670ede015410d845b106e1f6431e83d2906f0b2419447d9806e5a2403f802a88b70b1c19440558a724cf422a933b080a4cdcab690d11156014c2a294850cd64c2432a91f1076e00dc03a805507f64c7c1e9862f0c8a1a4c97f944705ae06b406681c122da215413b882f03bd014e29c933d2ada4344455807507f6014c28696b680a714e499e8455267655b486888ab006e01d41fd933f0bee014c10d87d9288e15a4066851528e645b4930819503872ee42c98b7e80a7115499d956d21a222ac29c933d263e1f4c29c933d080a4cdc8f883b7099222ac03a805300aa0fec2b4851524c2038c1e9862f0c8a4bfc16b80f7106e20f4420885b2da2070c8b6823d2d05115603a956d21a200dc45580d9288e14e499e83fb08aa127424d86990a8a0fda22ad56d21a2116c22a91f101b23fe47fd96ad012e026c36b807d04c24af40aa932a915714e499e83fb1ff23fec9a09455081a102499d933701b20edc1e983d10f165b4c22d84551156026ab69c3b707a2571c2a2849aada314e499e805309de143428a933f24c2038c0ca80fead9f065493056cd8c8a0f4ab65c0ef0edd5b260d981d2ad8b190c0e947cb8f96144c2b356c3841207a2ac9c6450d5120fe30b856a8a73014c028805507f6103c2058401080e4d0499d9339266e0edc29c9261107e034c06c80df22da434498a807707a65b0c31786450882116497f933f048213dc0ca80a31066210c42c80ff001a06fa41fc539080e4cdc20093390096102c99d840f268201d41fd94df041e4c24930821b263e0bfc10c9315076e0f4c41f845908ba116c99f916d052e0654ac956c3881e4d04203933708024ce41db83fb07a6191497f862f08164cec02a83f3107e195433580d901be4c248689315035a09dcb6145398802) (ReplayFast.packedGroup 6 0x51acb18561f8b8e587a355c6ab0d5a5ac2c39ced30dd238c2c38c4230ad5051610b8144b0df1c64338586d8422073ac35c2190d5161a620580cb1039619e06c809ab0cb1e2c328586380f65acc38f80acb0c31c7cad9585f804a041ab27c1cf2c9e0742052c00b0149617606984612b2d616e38f846eb0b31bc439f585781ae603a068c0d12b65615692f81672159614eae0869eb0a31aec3658264b09f0364c26d7bb012d612e04580890dad5ffe3c597feb0930374251560d896a5832b55c07d2d55611ea5481ecb08b0b1c015584380520742b61c1af2d85610623080d30935583629c84e709ca5834295583f925e04ec0154ae382462b8a429c853078d579e3f495e6b07b104c1f9466790622104051800701f90a5e0358666851f0a5c365828eb0771bfc1405803b00660bec179839b0123b4ac1bc57d0afe12f42f758358e3a0e3411983af052960ce8de84f9236d60c61ce9518b05f600cc03582bb056507ac16c2c506ce5082c15c851129250d2c10c5cf304160a62628578b04f1edc40c5401a93250041db876f059600aac03c5a7300d607ec0f819cad7f1b6cb5f5825819e565ac11c4bd0bc615e2c10d669283e607e4278946b03b0acc452581b8ea61d8417658198046009c261813f0afd605e2cf8e3ab02b0d541985813875e1cfac08c0d5301f01f4a20580d8dba5ad2c05c7732e2960262d485a71c61601e2d28e5eb00b088c24f53eda37a4fc422293ecb007167c2d094dd8b3638ea46ed4dd11ba1502c00c3d10d120ee423557ff8dde1932b65c0f12d955ff612786d6aff706b40ee57f98c3606aabfbc0cf05cd5fd63908498afe7118406980aeafe31f3c3e380ecafcb0b5c18e426da42a5f9490a97f102da43ca131c2630d8609b2bf8c01f2fb15fbe08097ed90b60f92bf5c12b2f655fa63c384e6afcf1e3c27357e582c64c4abf1d4492cb95f862bc956490a7214c29f57df8cd607b2beec41707e95f6e0e788b103a55f6606a8096afaf0354a204689876e10441e845d3817e111c2fb856f01461a242e957d58f62179ca8c57d3896e15fabe8c8090bdd5f3e44c8846af9b10541f857cba626058c90a57c9a626059c87957c7896e15ea173c013003601ca172c2e705ca1dbabe2c06700d615a425a856aaf870ee41e957c180860ecc45a57bf85ca074abdec21b0d495eee03f80810dad5ed628897b4ae5f107c09385110ac50826104972eaf7301b408457b78766195c1f157b5824e59e2bd9c03701aa01ca03ac41f00e9546e1fe83b307c20f1c45388b8aa331c6c4024e2f8ee61faa2c5d5190b16546c2cc859d1c5d5466a8c858aaacb55942d385952f6316a471757af81b20204a20505b83f2416aac9c41d2b25190e32182f2af5b049c2888106af57209444c8318af5321940f057a788c6562abd2c1ff05f60c62bd1c46707e150c60359430838307d40d681c0af43119cacb579f896a15243c384e8834f031c0d3579d8822119cae3491f923e421c0a79092af371b3c313862d2f1e025c03480d703a60992bccc5e102115e5e31b88f391e623eabcac08329315e4e7f386071fc95e3e367978e9f63403c806903b05b23ec2bc8c0bb1f395e3e13596a904d15e363949000af1719fc76b5789821e038c07e505b85f20c62735c6791cd5416682c905b080a41a2bc3c00d03795a5e16c9696af0b033403d80acaf0700e401b826aaeff1b3c3b586270c5a1d54bbf8264af0353743dd889706395aa6313862d2d515dfe17681d299e30bfc678500fa01e3ecc1698faaa01f0b5416b900ea0b310342049058aefb06b4413577baef605840a78fa6aef73ecc0a58fdcaef303040648f7aaee75dcc7b9815f1f655dce0b09772aeef006402c8096aeeb01ec058577382ca3d82bb8d6e70e595dbebb7903903ee4092bb7c20503f6405ababc4152ead3fa60a58fe8aedb1ae4450833499171b6c645493f80be24fa771cedb0cf23b8abb5ce391c6a19ec7194d419a7619ec6a0573f90620282798c6270c5a5cfa795cf2b1e521a0c7984f2b8cf619fc7955769803e025abb3c6331ff95d9608880feaec7010c01f8fceaec3189c3148eb90cf63adabafc75d0ed218a4315852b0a5211641f9575d8c5218b40f65751aeb65d44801575b8c0a180c83257598c4e18b410a81d2aeaf18a4315850d07e95d5620c83d2aea70bfc7e257518c0240027e0d0151f820b5c822574f88320364251574d92825054198574bae76401aba4d7491ece058c7b0574982ce05b47d441a79052069aba3c87d05495d161798290ae87036424d57418b962e3a744c5d11d115cfe10981d2ae7b3fd47f782d71f5141ae830906b09f23f52b9dc1631f8124fe03480db01aa24fa06fc0df09415ce637d87952919590e3c69642905720ac29f5737904a2264a2657358d761b0c14a573385e65cbc458c6f32849214e45888dc8a4710b4238451b8a36148c3b741a790a6069ab98c20d03d95cbe0d781cea70309f49c0572da1d60c0c856572b8ec21d64a1283b72b915ca61658237068d5c9e33a95bb0cd95c9632982152849325e240847f192d4b2e96590e102a6480ab91c13d2c715b063ba96c0ae4345d49348193267d5c7e06795b2965b5c7c2e885bb16595c7e59385bf195d534e36a823729a615e2a4fc76d293d5c7636a8237047224bab8dc7a129195c6601281d2ace3)))) (q (q (ReplayFast.packedGroup 6 0x3cec79a4e899d12173cba04e899d122ec2cbac70932e965fe37d86dd092d65f634196c109aa1ef2cbdc89f32f51d463a387512a1a53e4cbdc9432dd51d1e35a8746b2f302741415977ab023cf2cbac707195d532638994c8b11b1c4cc465973827a04eca4c59718cfe368acb7c33f0dad65b6346873e8463130c26282310dad395e3748e56b2d718149d95599ab3203fac90d84b324165a60b590b4b2cf0fb4b93438f871e5692b70c79b2dc119b638a866cb2cb00ec01c8652b2c71ec4292565f819e021ab24c4a72c91508e312965e910f1bbc39f94230c99146e443893a81e7012c25f851b01e56586bdd8098b2bf1cfc03486a4a947528ccaec6cd0edd528e16394a2b2b761143b75959885a15f2cabc54f32ab1eb4b5359538f0a62daca8c40d1051653e38f8470b29b0f0cbed594b98b219e462e594987d6651e3d5866cb28b1ef426696c0b28701240258674b2831b5413341dd83ba218c42249b5936a20a2c77c6f931dd64fe3cd82bf099d64f63c695e69203076c480593b8df219fc3cb865ab2731bcc327593782620682c9ac67f0f2e1efac8dd91b1b9964ce21685d70af908c611a8231005564c6b65813eb25f1c34c2c592d838e193ac95c4bd0edd51f63bb947cb1b31ddcc6c59298dfa647ac93c71f085a1b5ac92c3c52d81648e03e8146a8fb1e64a3e486f90de1cbac90d6cb028d647e23d872ab23b1bf434186db078a11ecb69d6c12da61caac65c1371785632611498cb319206bc13257718db61a0cbb89888ac6f21d4475827f0e5a0764b1b591b8cee590a9e0c7150f5e19ba267c777099d4c9e9e093268bbf177ca8c5919a6ba45dc0ca926ab22f00e401b8262b22b20fc34f59138046009c09f59118306463ab24c7992c91643eae39643083a0f42c86c6df0db6399a0a4c0270291642e04986ed0495642690b92d702a643d2c83d31b256e062c92d46b98dda1ae2c82c8ff311d640e8b5925f032a4cca9e0c4d909ba4f02c80d28f253263fe0c19140a51f05fc0bd91a2a33b46749475327a4421354912528fa64e49740ca9168a33b46749478183227d63f6c7c816b31f747048fd8195224163e686c9073032a4292c7bc22d058a0dac1a658f5885215c2a67c6fd299d63ce0c1913cb1e3076cc5e58ef8cfe1cb2b8ec2330695527eb8e949f069915ee2bd857d0eda1b541a658eda74605e496a58eb8d063d4ab3ec38f2cf963a6636807d04d56376b69872cb1b7636c0b198dcb1cf1bfc39658e58d1e638e3d5866ea93b008ca4e43b987720f42c70c40b090b015c4658484b1bf1e1434795d50d121942c6ed8db02ae4adaab7d56f02c6059c84a58dba3aa05448f558d98f3214d43e058d78cee06e432643ed80960fb401558d581b2603ac69c6150af1634633c8f5691df23bc48658cf85220a3c38f9596b19b19fc7a158cb84d2512414758c9afc609a2c63c689284a105cb9254d1a9a21b542be58c58eda0cf42bf58c3a8ba6306a8a852eb17f008c05758878596621c1a75725ae4a1a9ca1254a9a95207aac5ec7970df219fc32d95b90f7d502632694090ca562ee37982530c9a194c20e9490b1735c74a4f834eb16f194cb9281ce8cbf23fc32f58b580fa0262c59c223058662c60ed830504fe62be43a888cabbb08acaee58ad86ee0df45a74ca58e320a44652866eb15719dc39658a9ab3e02d4042834cae0f5c1c17658a78f2a1e846c258a58dc61dec31b54a38eda0b24a518580b14710cc01558a1898610c42bc589f8db61a0c47b88eb2d8210dc395589d8fd653c4a79589ba82a0cdac4cc7110bae11c2c4bc6f1045a0992c4ad8871ff5624e341987fad465ce2439c1db10e661fabb6c7e32ed9624610d86a8a80f1bec36d97390d06501ac47c67b2ab1623611486f10dad13b62e481390fee1fd435986b10e9213b2c45c41707e152263f594892cd162263c0868330f5513e378842d289d607e38485d1013e607c3f05887804200940a058858dca1b6c71b56e9add21cb2b7ac021045631b203fc09900fe5bd2c41c6832b9d5e5e36d86792f2e61faae7c38130f65a64b9c4497ab9e523224ac495092d6206b5a94f1123161fe33c9558b0fb0b041aa9602ad6f0b041a996b6af171a0cbc5587b86221e6c3df56898c525a22a76c7e929d958c636e963090a7101c42957c187fa5f02a69c23929a55dfe35e977eac7f1f7cb1f559180965642a37c04528dd5bc63d096f0af4b0444bd245d380f2174ac05c795301560ae2e7982aaf371af4bcd541f8b9e507ab6dc7072db520de21188368e8f1abc3a3564b8f4e592a49ac6ff126961de1619876b0eb1c54c3a571b8df65c6a571c04715c55ede20497b6b0f31684c04581988626062b4bc1f52d2d55b60ff956cb0c716fcb3455ad8f2e56b2b13c5bd2c4d5b1610a96c4af7f084cbdf572f8c165cbaac9c2152b255b3620e96ccafbf083cbef493f8d7a24fab60c6db2d815e3e35e978e92531c0c49456bb81725aeab4ac2112d295a8605f96a0ad3f032cb4f564d8ba25932493c79d124d2456087891492271e7448948f98fc623e2b9fc0bd054e5cfc43c5775819a618aafac0cd2ee920fe3d7883eab8f1e34afa54678822571a0d7c1af28cd518e2089462a8b700e4a2d56f186ee5bc4a3c587784420ddc19758758f5e5c9a8cec17b02fe4672c22c2c9308958c6ae7971aa8d7) (ReplayFast.packedGroup 6 0x12a61a8877733f60ddc3cd82c30d56205c3a3836d095267c66268f1f044267c23a3c6ab06a21ddc1bb879b058612a43bb99fb0e8e34b2d01c3772c3a61dc09b8c4cb3f71e6ccfc574d968a5d3468d593f96365d3461a45038e12140a355c77706a20ddc3cd82c3102e1d443a384a733f21aac7848d290df60db4b78874d84423112355c79b06a21ddccfc82c306ee1aac40b993f06da67ec7388c5f04421d34d0559fb86ee5ce44a094152c3a04c4b77593f8f360d443bb99f90e8e64facfcc2c306ee1aac3f59a03340967c637d96f0b34b0d5463a590fa8920a4ac6cd91307e5349e03480670651140e3838cb289a31c3433842e185c21324ab242e18fda140c1bb9807102e0b842688d272e72250c46685a7321e6364188993f8b4a344ac87d93f1a51349e1bb82c30fbe1e6c3bb8d271a8e3c2418884a731b22494491891b27fe1abca464d2786ee0b0c3cd877733e2349c253835d0ea11346c0387ed0a060b841bb82c30fbe1e6c3bb84c90b4e682437d99452e72250c4a0941533c2134425387512a1a1ad4cfd44d19e0a3114c0c990e85c30ddc40b84bd0baa1344cd285a733f25ce44a182e11689682ea088eacb413205cd055053a8222e52268c377058666942d39a0f341212f42ea97391286685c36f894511d6231437d87ed0fbe1e6c3bb85d108f6109c395844b0cee19fc1ed84d107225b941708d4289a3175482984d12a19685e1708d1289a317542689236b41f205ccfcd93f1a8d66962d39a0f06ee0b0cca285d50992685c3c698a1321e0ddcb9c89430df60b0c3ef99a52dde53fc09886c10d92127ccfc822118b5685e2d28e66b41350442d28e28b00b1c24c025889a3e205a491445038a06169c2c78dfcaceb0a74b3a55798da60a52281d8070f6e1324d049a0f31120dc4b94972333ce685cb1585030b4e2c3c5868be31e1e00ac1bf80fb0a6a130c2188cef2c66353c18880f5238e473c09695790acd140e1b899e72e465ca41c185a7176a25fc4c18503005616acc505a17b1120dc4cf39729300e12f42ea9a170b4e2c3c58698a2b42f601c2ea84bd06e2679cb9483830b4e25fc4c198a2b113601cd079889326b169c2d28e78adf708b4b7d58898b4e6224c9a85a7332a64f62d28e48b26b169c2ea84bd2e72250c170993d311316945c342e1919a5444442879b0eee132418882bf01ea6224c3d99350f820c1c17086770a6203e40dc85290a4e1d4c3d986890ca23d02c9ec5a70baa1694c9e5a159e826724753593da85a12f4b9c8947109e251447f879b0eee294c52b8d13293e58cc098813b194e5264ce38e6d33921ecc714993d0ba2027c73381a1328a0bdcc495a138f6614a2d08c5a31705683e40b9a0d8b4e682e2d28e70b413169c2d28dd4b40f027c2e891acacb3027cb2c5677862259dad02c6ab092d680e49886b3285e51e249ac67f03b624d2d00c57729d967fe09995c48493087c14e8248aca318a4b2859fd8e12088cb5899fb82ba127ab72c7192dc9609e3f69826b3f31f9c314965130960b2409f59f785860cdacbec77732f967d6075810ab3b31ddc1e296ecb32b67642e788d333295b4e34196d2ac631becb1859f3910a0b72cf8c3570e8d67be60b941919fd36964068da4b3db203479b54f58e3a53d2cf5d44904c5591e10f829d2c8d67a603382ba87d30fa41e059e7859a04ec1a459e5825206aacc0c3813301678e15599ccab93509434495c8aca312f4b28593f86aa1d1e188837705861e543f1997b0e8e64facf0c35930ed632615598c8b3970ddc16185790afe16ac09899cb0fe96516ca29738b3bf0884b7859dd83b6227ca888304b3b7009409f4503894e67144a188d3119a140acecc5cf2c95575e213872b2bae112ace4c4bd0bc26724a0d45038f3614d4c6c82fb0a0564ee49c893711fe2334c9d48d581da042a32fc65f11a964eec9a82f93275675e38999ceaa1719fc47c950b2ab16756a1f8264ae2f5b84b8b59d386c2125a496c21f1259132e265950cb3a3088ccdb59cfa87e0a42ce6c2292da91df6110835b0efa53c419756ed8d065bb4b6046b9884e1ae2ce5d417066d67263d983ef2dfe116c29759c783b664eace2c7951211670e37d9544828f612c0a357d980fa5f62ce0c38529195d36383813306fa1744ba687e0ad630dec38482232d6166fec25813eb37b04cc1be974d2919651634186230f2a1f7c3bb8945128623dc46699452a1966eeb8586c9304566e60c1919eb36f1c2c2138904b36b1b2c13459b38e0e1bacc0558a3b142628c2bc59b18e0e17443f859af8cf6249aae9d66f2ba65bfacd6c6f104d166ae15582692d665972cd4c67b2cd5669e2e08bb09e531a0c794573784065cdacd2c8cd0eee1e5c33f942309961ef2cd1c379013e46aa3bec35b0ef966861bc9880b33f033c057599d8eaa189ca2d82eab337397c74f847b1e6d345668a8d0cb33308a4c93599785e60a4accac94311e93456699847b1a29664e04c98b5010215facc8c7b10edd663e3f387b10bc6608ca3086cd086664c2cc6c2213139662e25e85e30b010bc601c82f08e9b1c1c213874cb3131c74b8559878bca5462b85c7b12e1566161f787b30e2e5c9acc1d31524fe05ec8c759258ec22012478d73911e26492778c5cf1de112a625487518fbe1d42cc0c709291908c6a7382310afd5d069ff97389e77)) (q (ReplayFast.packedGroup 6 0x687419b86ad0d6e2c6c2e8863908f630ba31cc72b089619dc33f83db18b661bcb7281d929ca31120e5c133163506fe1bb973912825054cf081cb0ef20ddcb9c89432a220b0c3cd8311060a0c1c466987b0d0e06fa279c4b711d106fe4a188cd0f822504a0a888506aa61f4b5882dd0ea20b7c0df84f3108e24520e5c63906ee5ce44a09415128a23ac46086fb09520b0cd1d8827300a0cdc63a821d0d5a1adc15588831a7a1e2c379826504d2071c0e5808f1a2611ec395843f0cee6532441cc8b08f6344a413c133168918e61bb973912825054cf08c0730fa2c6a258c13730290b862588377001e12a419582e10aae12a431c8d23104e1dd4d1b99e3198660140998baa904f18e46918a85151208f41bb9739128250544a188cd128a23dc254879b0586220c661822905565b545d58edd0266501c36d98930d06322cb6096f9066e0c5418986370196101c112882691071e6c16199fc8c730ddcb9c8941282a61f45d544b1801e12a419582e106ee5ce44a094150962155e3b984ed86ba58c2258d9e11881003ed0d800e895f139c275855707a5039eb338570801f68e40078f3701ce0f1e78f85931ce1039e5ed82c306ee1e6ca1999fb12825054099832b1d5a1c1ccde961933c2317c4a288f70952680c2ea8f0902d26082007c4c9001e205c2b684a9058604dcc028cdd05660f1c79686ef01ce314cce682292afe34d413294fd06221de41aa8882878f04dcc028cdd05662b2c563856d09520ddc3cd82c30fc6188c3ba80e718a61bc41148265037255fca7e89451286250447b950d282a12c425783370d5a089c1128593078d039e1bb835909da2f22007c79b06ee530440b8f1318a61bc4cc08943110a251447f82b909520b0c0078f2d01ce337411499cd04ca34d40dc83110ef212ce1aa82dc81cf0b0cb5883551a6a590c33b868d2ab23cca007c79b2982205c62984c909521dd43f182c306ee3c4c37899811286188ca868941282a54444a288f705722b2c5638e5f0dca666466e8713045209a4132944903722f241498639026607641da8337061a5394113822501ce12cc0075999b00a04cc5e459818fce5234a5699810e0e3ccc66e99991d3d68f61e984eaa9831e6c40b8f1306b25302d1dcd2d2866346ad1cc4a906560b84d1c59998c526662d1cda3934363b4ad1cc81734363b9ad1bcedd34370d74d0d5a35902e3d1248ec8cd0c461dd448e9a30b4671de4c3d5a2b92825054cf08943119a544444283770f360b0c188877906aa68ac16f987d060a0c1cb5882dd0a6e24540df884689070ddcb9c894511ee250c3cd82c30fc6188c3ba94073126322cb60950d01960c541898483076a22d2d18d6c12df20f0c29884e2b45f05c40b490d0b45b3b2c2cf8e32adf31dd4b7c5a2b86ee1e6c16183110ef20d543e088cd32f568a6767859f1c6d388623f84811c41341e2408d06b44f62341c85a23883613aad0ec2c3066e23e41108bf2b42f03ec6225a0f885e11c21e3c81b0c6e18e44568685078d680e3c784b70af25f1c36086d5086604c46368337037207343568f450eea18e4cf8c3c309d5672e3ba86e50c6d300e2c98c2e910706e444146b186b20d5460144a98952680c1a886b13436672c1b699f0b4070d441bb82c30f361ac4cbd88cd2a222214b5883110ef261ec16f82dd060e0c143e081fb0a6e06fc423891530fa16fcd0759f186ee0b0c5a281330b7e683c19859cb86ee2c6c2df94fd12825054099961cb2ef1c7cb2e41bf835a06fac9fc59f1a2556b62cf8ca69293167c61744a986a21ac4d0d85f330ee53e44a494fd2b0212a435883510f36686c11096f10e0e61dca7c894929fa59c42df95ad175559c62cf8e288d630d443cd9a1d342e686c3588d3506a21fb41b68c5330ee53e44a494fd32ee530611096f10e0e56b474f44eda982505c27648218b9e3bd2358da1d104250cc1a89a1b342e59c4ce58137342e0d44d0d9a1d104250ccb3899cb0f360b0c1bb833129f21ac44a4973929fa52b42d5993f096a1514b7f8d4306da316ace5cd2d06da3132b38c35130ee53e44a494fd0b560884b7887010df668744109433343659c42e0993f096a1514b7f88171e9d64fe40b8f08ace30d4411e9a1b102e67c2410c3510f36686cd0b8821327e0d441bb96710e0e52344a094152c3a680cd11593f86a2686c11096f10df61c1c40b8eacace3346c1b68c3490431e6c1a89a1d342e686c41082c32ce15d361148713055a0a42b38c351327e5d32410c4b70fce0884c3b96f1339653e43808707086610c44a48ea91a3629b4537984529fa59c4ac246b1a9f225244518821095617043f086b10ae1680e1a8836d3405689629487b328c564fe1a8836d327d688e09b8d2cb443518c2745a1d89520d44d0e9a1b1da6205c77386fb2de208841b68c40b43f11ec7435a1b8f36686ad0ec4a906a21e6cd0b8d2334371dcccfc5a178ef2685a0efc4b503bd56b625b842d3395077e2a296fe837f219442e81df2b5a06fad0cc4811915685e1a8879b06ee0b0c3a8997b119a544444296b109520c44c3d82df05ba1f04183830503f6038c087840f09e606b429f88df11b2219442081df01fe1c04cde5a0fa9f22524a7e5a0987de14bacfdd739291a1c1c756474d885a50443a699ca8e8f0ddc3cd948d29fa1c1c2df8b98895312a4355c59b300d) (q (ReplayFast.packedGroup 6 0x1e343c78edd0d561e343c48f490f1e3b74704878d0f123d24cbd8f4d0f2a1e3c76e87590eaa592cccc858f1e32399c1b396331b5e33841c1960318ae3c14753809f0ba2109c463847b34693c166d783830882513c7a29739332a251478288ff338e6852b01cdaf07062b6c56c949f19c2399c76e823d012662d4c548441332a580ac54cce11d4e62a404f85d12105580e7829a1503b610b410f8709296a24d44a28f4510ea65e4b0159998f1a2f42b25c78d17a216ac3c687891e9265ec7a687950f1e3b743ac8daf06ce576467096651286234cb258f050baa163c78c597b8f1a1fb4cbd569b8cfe5a6a704cdaf28f23822cabc945128623dc4669956b3032ccc14e8b1ab2fb169c3c4978b8b4a39d2b51c7952d466712770ced91dca19ec7704ee3af163b8acbdc80f1e9965b633f86791e91655e3ca997cb29b1c6c23559458106561ac9fc6fb0b9e1e7c3f8593d88d664d620a83f4b24f0d94a44590f885a17942bc590d810604fac4cd4c3309139a637d8e691211624e15c99acb10f566c10182050f7d50162e89404b0f716dc3cf89089c1b1e543f84dcf9b9e3832c37c2bf0f06246a6e7c5a91b9d5df6b4c954488a72314229486183ea5df2320c84310c21902c34c25730ad609e08481030f5a03b2c0ac2cd069d20f641e80f6af7f43340b691ecadcf50fc32656e5813262d411c834cadab67cc49b55ed846657b2156c71304520ab4c878268ace35acc133566b8dce66a2b33c76b333953263f494c8aca708dcc4356518fce649ab01c48f3131174e0c785d283bf176c0ef43138dde0c4aaf8c36d33c557a63f39650ab731754cab55b58dba6432ad6c6e72cd506ce0d997be88e70c3c239557f8eea56d2a00c04b280155d603486a89e8f19ec7a3553baaea47ec0b690d8aa4b0b0ccee8638a9f70dd459a5437883e126a336c7af0cd923e61ba94fa913b068c09985bd11f22274a1b54fb86e62cd2a67c5a50b4e344aa60c5a7327951e60079935101e1aaaa03c58f1e4d34f607d92b090ef01bc43b4d3b836a07c2645c67f0cf634ea63ac817300d31be1ba833698830e34cdd4c03813e16f48ba4ab9901e601a55acbdb33b22f42544c68d0c9d294603595f09293165c73c491d91d6209a458c6db11071a0cb7c96e7104d21de033849c908f0b0c1ba9602904f1bf423f872a90371be4395475186e631da228c45129f621da3a6d33d02f646aa3a3c79b0cfe671c343d5b92a490c360ec830c8c730b0ca9d44b184460cba256c7b334110ed611581e8862b0edc1e940e7a82a529407341cb8f1622c2007c00f0be6686c0e583b5062912a6388846e890711fc39741cbb436072c1bb83b50f365234383800f29fa16dc2df84830e8e50445d585971c91120e25b874d2ce10ed60e59a1b001e0ed41618941282a0ddc19b815d28f10ed61108948844f1bec39541cb85861e6cd0d81cb044e67f465342278b3e003a0e5da1b001e17cc1138315044e559425482c30f360ddc0079a1b044e0ed434389432a22072c24182e10de212c42568941282a251447b85f30c721d42241da1b001e0ddc1619a19328a294424146878b123c6231cc79b055608a413494490e260a4c0ec8305061e1e3c31c876705d90b862c48f1e844f08a4d0d800f06ee1f9c11394fd295a16fc34386f10e8e649c3148bd6844f0b841da8943119a251447b82270fce0aac1149a1b001e17cc254879b04ca06e431c9525346e672c71d4639855608a413482650fda1edc33b86391031089ed0d800f06ee1e6c113948d29fa52b438385bf0b6e2f5c5cc99c917691a1eb9c8bda844f0b0c3cd8377128654440e58941282a251447b84c9076a686c00784a90d0e1d4437882268ea30aac11482650372167c7338b870eea18dc09995e88d0f1a1c170c6f105c11ad62f988188d0f19dc3f382ab04520ed4d0d800f095209a413286390b3e399c52884831ce118e6a2487130e7e0a4c06c943f012e18a4bdd45578b12334a1dac3b53436003c3cd82c333fa56b2259c47f1ce112c63bc8311001e0ddc3cd82c312865444466830530f607ecd1544ad8b1234b21dac4a933c6686c007993f0de608a425482ab04ca06e41bb879b05860c443bc83b5110a12ca1dac35532f50c56ac094fc86271c34cb642e1801e089e2f99826844b04b41d841bf8e22594a007c7ed0f6e003c39081bf1031072e020803f061906fe1bb800f0aae072c0df82e1001e0ddc254879b058604dcc0297391282505425882250f1e251447b89430fc624742c98e6733c6329a112c5931a25072e1bb800f0aae06fc00783772e722504a0a99e1180506fe1bb800f0aae072c170800f037e1e3c1bb9739128623344a288f709521e6c16187e3044a04c409982270626334ccf1891d1e310c4e0ae96b0844f1e3c25b9a310afe1b0436a843318de2f42112c1cb001e0b840df84c906ee5ce44a09415128623344a288f709521e6c16187e3300a0cdc35a8227044a18e455c8ab519a6678c78c8775280e624c64596c12df25434065831506260ed4203882b30d212b440d463985860ddcb9c8941282a0cdc356821d300a1e3c4a188cd128a23ac47b84a90f360cac25b94333462606431c99e30f1e12dc257463999c232ccb6a8ca70536533a0e5c2e1001e0ddcb9c8941282a250ca88894511d6231437d82c333c23134a198c350396) (ReplayFast.packedGroup 6 0xb9c2c685d10b9e38a4a088e488f1b682c784458d9716163424a899509da11445c3878d0b76647465f98068f1b13bc5a9458d8b1a2dec2c68bb50b4612522c6c2e7092a2654276878d0eae16dc2e598070b1a50745bb458d8b6e601c29a87950b46205c55a42e7892a265417385c50b9217042c68b53932a16ac27684510eae1d4c5cc8b5d176a003c740826f296a0d0c4a2990517ad0b9e17389950b5613b422887570ea62e2c5e08d9f19a6173c2e894b51dea3a644a2834311fe623c78d42e789da58ccb01963304de12544ca85ab09da11445a98b691d8e16fc2e785d10706601c6f78dd905ce373ca5699571dc92d4e22886e3092a26542d584ed0f2a1dc40078b5306ba16fc2e785d106fa601c6c48d73092e0b9c3808d989717169c24a4b4fa7fe52d2541c3810fdf0d9424b4495932a12542df878f1b0915360078b4e892b13b44ca879508a21e3c6b887ef1d662a0c7608d7d173e52d424a854c95071e3c4ca8d7108a213b43f78eb30f2a17142e48b8b17422d3ca5a8495928a250c47f88cd311e37b424a47ef9ae22a0c3f7878f0b2a32e26b8c4ed0fde2654228878f1ae235fc65d8ba1296a173c2e889451d6a39fc47f99c9311e3b326b8ca830f1e35c42d48b789ae32654541878f0ba2574c2d48e1898631c24ce04a83932a1e3c5418ec91756173c2e88ebf28223a1a541c78f132a17245d547ef89da1e3c3f7963318611fbe3f784ed132a1e3c541800f1afa17245a74a838fde1e3cb198de30b2237123f7c7ef09da1e3cb198a83174b37940078d7e95072e943c7963315052e9627684510dc61e543c78771001e574c6b8870706ba125a3f7c4ed2c662e9400789950fde11443c78ec5127235fc6b08817313e360a762c45106ba55425d2c78f150716a46e247898d06647a2a6c5c90ba239f224acec50b922e92173c71f0f1a1e243ab875332865bfc1f7966f0a9a154433a8a83041e004c17386a9092a02a42364eb39d662e7c2e08b9c9d6717242e78eb2ac971c44235562d8c2e186c9aa56039bfa003c6cf53f78a76601a9e1ce0f001e36e2782c00f1ad93b7ed0f8e3a98fb0e145ae4995932a169422884ed132a3c1476f8c7d1ce13c16cab99c49dcb205c6fc4edf8b4e2652763cd552c663202650c7570ea632826f6c5db1e0932fe40b8bda98fb26547638c74986f0d646074beb801e2d724cac78f08a213b43ca8beb132a0d7461b499589da2fac22889950f1e32fc63e8de8997f1b8cce286fb0d06251447b88eb2d821cac21b8dc498fb2654763878f102e379261bd55112624ffcc5687f497d71e3c5f54c319bda003c6c349958f1e26545f5c45109da30c45f58ee69863671437d8945313e38ea5f5cec7102e3b4a4cac4ed08a23b1c3ca878f2c662654af183710fea25145f58cbb1862205c65f4c318df6627c64c4beb88a213b43ca89952bc60dc43fa8941103e5544c7b81311d8e1e3c3ab8beb301250740b485a916f2607c70c4beb8f1e55924cac3672c6613b422886e31d8e1e543c787710eae31f458b8c3917d60e143848497132a165461b4995870a264c4ca941d27f658b46184c7dac6613b422886e30f1e1dc463e870906ca602a63ecb29324e31f2768c6fb0e1232fa763c5a10b361e3cc0b4ea78f2a6714b4c96f89d0b1c3438c8ce69d032dccb198b329b0b16845d544ed9d4e1684276433386f20cca648c35b33f11fde6428377192113b675387890f1e13b47408ed089db205c276474b8fee1fd4359874a997b1e843f04ba9a7864dd2541c7570ea66304292465f8cbe141a276d3f7197a1e243c7997d1dca3b1c37d960309da629c3c787891bd6114477586e315022a0c3b88757092e0d449fd8131175216840b48ed11dbe5074660981f1d0913b6b018cbd0f1e1e24cbe8ee51dd61dc42768d84ac0732f43c7878932fa36141c083771dbe33025eac67917a9574e3ab941ca8b30df4a2c53f78f121e3c2c785951dd53d2637d87f69e330a74c1d4edfac6637aa76dc67912513b5e07d93f6997b32f4753c7890f1e5e2c7754cbd997a1e3c3c485a91c7132f665e87890b32203c740c5a31cb9379e1cc82e8997b1e247ae878f1979206e33c881a9b030facb934cbd8b4e3bb261dc5e51db91146228878d0f121e3c7538eda8d571e84cfc44519d4e1e3c3c68ba30d561e3c753878d08a23b7c6c08f19197a52d44a28875001e379c1c087090f361dc47a48e811dae3b2cae984972c063b64b3a8c3b31ee58b60988169303d580e753878f0f1a3b5c40b8ecaaba71b7440b8ed89e931aac3c78ea70f1a1d5c76b8ecb283a574a76bc5a10d551146753878f0f1a360478c8cbd0f121d4c4068ed91e920d9c1c595e32bb65ca461d880f0d963b2c40285ab17460dfc49a8ed72e4e0f6c2288e812faa3adc2b0962b2c59114637f809f2cea11fc2284f498f1a3a9c3c78f491745574e2ca8ec29e931e3c753878d1e3232f46f382231b02203476c86ab0dba1dc41ae989c9e331e3c3c68ea71b023c64753878f0f1a36043a98f491d861e24b1995f7071a203c6f385e31d9615845d18eb706ea03ec29b929f297204cc9774f199e323b7a7a4c5950d553c6600796331bcd3c163b887572ba53b7621685809d4f169c35543438e2e5c320e2c34329da63a40e294a09c130e2caed86cb100933861b38348918f1c4c159873e8d57))))) (q (q (q (ReplayFast.packedGroup 6 0xe6431486c507561b3cb9882910ed60e841a3997b33a266f481582771f2e076ca4c89d304361af439f8f5706b60d5c62e8d4532fa09a4c93848d2be9674619686270c5236c46db867b0cf236fc4098dbab37b0dcca4c597b865a1b141d586cf2e620e6414886270c5267046728ce3102619eccde54999b9e076c64a432d8ed60e843678399068e1b141d5973105220eb410d8629204a413c81c900720ae274c13a8c951912273c19683031fda3f5c074949900fa65eace5d8d11eb56706313862919ca33a433c8ce2b37b3d546df81db19d966a6cd48ffe9e8f62dc31386291cde3d1c7a859a99fe2195c80357318c5218b4b98599d8c5218ac1fa85e107e5666676a85a10b363bba50bcf771efa136c7b049d3942e2bd40ed89d2b1a3189c31498d0b2f705947c0502daece401a3ead02d206d086e3ea821a8ea31d4468246879b8233dc1ab8d5c843718a4316821b03da1b1436786270d3e1a94cbd84230756205c1cc829133323b54c3c8686b3331da43aa84e28d0f189c3148f4d1eae37047ae8cef0d0e3bbaccad98b18ce0d7460f598b86b20d9470b591d88466472aa4d5491f4f057c0a68fa6b23b08647404c598c4e18a4c8e8c589e77189c3148f3ab15f189c31698aeb2fb1b3c35e82b904c965ee3138629043610743524fef9ece3fcc1208feeb2f309dc7f8595d84ee067acadc20f03d55526aa48fa8b2af108c740594b80d601a47405027a04e40341208f70b257404481e82d71f69649e01c86cf0d7a09a40e480d900e51456314862b0a2a0fd2c8fc3612a5d6476632867b18b95d9ebb38feeb1a363447a658cd8c4e18a4c6659058dfe1be467258cd9a7e19e46a24eab8df21bf4755502d9f5e136c81658c38c4e18a403580690d4562de31498b6b183189c314994ab16f62dc34186791ea962de3138629319a3d2a129c6270c5a094cc57c21103a15e36803978d1fe556561019594af2b03a4bca58ad883e12826a6cd4d1a7e19ec6a2558d85ce0bc4ac64ed5b00e3b52a82c41f2a0962a6c038a78b14f0d7c4f35801883a6002350d3f70f811a76350869d1251627e0a1813f096e0084c51589d8f6212f47415407885a501ac3bc4272db538363838e0c923b1b8ca758679123a2512bc5c7150f5e650a877c695328d414e1b18dee8a37146c1714ddda1de440410681e89943377465090531eb63c242e78bdaa0a7414c7ad56f58de6071cb7a505397b61744d054ca19bba5c3cbc5905319426022741c047009614ba650d4ff0ba216ac2168ca10b4e3a0ac0fc2bf0622133ac04c5a91705414eb879809178e16ec8295809ae1e16fc2e894111d395e2e6ee970f2f1660245d985bf1df960262db85cf178d5e2e6ee970f30125e2ca1985cf34222e9ac04cddd2e1e5e2ca1985a71d755e2ebc585cf0b962e52bc5cbb30ba23a32b87c5a91ce55c2e3b098c2994312dc499854509ce13943c58ca09be70aac1334ca18a8a12f4be184111942139a6eed70b16de203c70185b90b7a37cca088ddcae170e2cb85570d8bf64ceab85d9bb2e165c34b8785cd101e3bf2b87d70b2e1a203c5e3570d8b7a16d45d9570bae1654045ca85b91d195c2e40795011d395b061c2981ead5f025c04d86f12f755a6669383b0ac7358e41c18381166158e6642838516b533861628ce085075394c5782829daf662c364970a87c70b0c76b40a581de050202bc057105222fc41980a507c537b63828decac531c2449e55d386fa04cca05553386c65c527acc3612e2939be7ac85a91cdd502e1ae940aa9ef0dd4b1454cd82be440aa51c0ad2b6658e2a41c1752359501e38d847490df1b7c37f829d10de642a79ccc751e713c6e20983f48fc31e7c2e787e09deb1d143f547038f461c0a772c2e70fce1b34219995a9d8f1f9ccae85809d8b0b9c3f384bd0bc61ec4a51998a9d831e743f04eb3a99a0cd2199c22306653a0631486270d4924f649e8e810e8a5aba740d48d0e8224f272ec35b30ed38661bb971a9bdf1b743f543bd8cea19bc1de988a9bdb0dcc31c81db2a6609fa65cc2291971378e10a81d09b333fec1a4834b0eb21d8416686c30d9608e4c5b9727076e00aa11bc2cb046e0d3a6c4d1c902f644aa6c2c24124d935ce8cf932b02f64a4a6b8c3cd09d532fe0dd90108e071c0ca414cb98e3a53da63dc07d005531d62d48e5c838b0dac0e24b9f8fce64aa5c5c2e700720bba0e2c2e7058a0bc40e245ff8bfe4f525b4d7270d492d4e8b9819324cd1a1e3cd867b0d0e623a4a4cdb928f2383a430c04110c11e3e1c6970a8f1b53c4aa844ed8c4613b4486878888a3168476741c5838a63da173c2e70f1e203cc0142e78f1e0b9c228878d1c791f8e1ae99fe8f131bf43c4478d8f1e0b9c22885a91ddd165e386972689db1f8cce8445185ce1e34a03845112920b9c3c68f5b09da1d5c73c8597323a601ca0e8eb08f1b0b9c3c785a30f19252640b98070b32205cc0382e712912ad63cb970e838b0714af14995901a3742478c80d1ad11e362d38e3c8b1b32a41bf8d6e85cf2e2c1734495870631ea173c9950b1a1744173849509da114455a878d16d223c42168b5291e33784756837d11e12da64ca858d092a16fc63a4b538eae0b9c4ca85ab0af11e364ca82e7092a114455a84ed0b1a16fcc0385d10b9e2d4c47888170f192d4e2c68385070658cc6434ab5932a) (ReplayFast.packedGroup 6 0xdcc1bf8b7491f706e419682850c4e18a4c5782b911f60dcc70b8dcf1c1638443bd979695bb284431386290d9e0a141b895db065a18b40f8821b203266f46718ce515ba1a1c7a899c095bb18a4508862d03e2086c80c86cf050a0dc4aed832d337a2c0c3138de306da2b7481d4b0384361dac3aa82ee94230a141b8821b0d8a1b3c3b586290eaa2844148943f05dd2bbec608c60942b3fb47c0814d200d2846142837104360aac1d28a10866f307c3138e0b043618b40ea83371a09284636286cf0ed61d54b3382eb315e0a42343d04505f2409232ed00d202a0be44149008865b370419683a50d0235743438dbb05723044c57835b0cb91a1e1968681074a18a46db8a1119121c143138db11b821b8c14d821b0ed61d5433c872d1222243c454881f314a55440dc82eb0d0d2846196821b0ed61d541558c11315e0e9434082eb0d0e19763138db104361dac3aa82eb16050cb658386291b6e284450a86271b62086c3168dc10ef62bbc6dd88131b7e19ec3cb904520723c740ec81f1287e09bc1968351074e55448038939126e047406388ff119a621c32e84010f792bbe6e08b070c5236dc3138db10cf23c74a1f8aee9e3b2c1c81c828506e21b143678291204a09d46444b079b822c1c3138629102a205c34f4aef8c4e36c410d876b0eaa3f04a1c8cf6850b0a14577881518bb36a42d08dc095df189c1428dc10c5236fc577869f102e2c1e2d08da8865b189c6d8821b0d9e1dac35e875506592c0ea978cf695df18a41428db70c4e36c433d905707260e748278169200d0cb613282eb1822647c67b4285850a0e9419649ef8c5218b410581ec93a7274c7fa483b971627b2196cb0315de0a14196821b1e3a20ec81e902b18ba4044a4a8033074e3fe408e80c713de58cc1b68f3093df189c3148d451a7e27bc583483b850a2bbc78e838910763cc6142821b0ed61d54177836e90770a145778389160620ec1a8862706da341469f8b4705861b8c3bd99fe9e3b1b143678629287e0e4c148483b9606353c57786cf0d8a086c3b586290eaa20ec1774d2f8d8a1b3c1c98294907750fc41d8290997f04ccc654c5d8d8a1b3c148882920ad2c0e1428aef04361b14367862907260a44a1f992a95e7205440b8f4695df0cb467785a9195127ae67181bb17e920ee1c98284905318a43168685841e07b2142c32d0d0a2bbc823821b20761dac142882906220e747fb95d9166a33b40d1881519bd20a610d88290ed6576463b48298ed61d54176428584361dac3aa82ed15e60a147e68d05168e0e6c8148829018e02f40618ff71f2a3dcc091968d2d66040c0748fdd28362c0a414c21b20762bcc1428fcd073640a41018b471a9e189c69f86e30ef63414414887b331a0a92414c21b20760e6c81482031f6604644f789eb0c4e225441d8c5d10520c7482783fb0f6e51e474080f700da03840814c5d93d634fc33e8828850b2bcc10d903b0ed6189c314862d0eaa00fc17f8113203607b40f8828d050a50fc0f9820f1f2a40a4175904f017a27ac69f8b07b19a19f4acd4af3843618a4579901b287e3ec2579c21b20760c4416886270c5a0bfc7e68af3020601b40e9900e95e70b4410d903b0eba189c314862d0c561d54074900f1fba5d640e9904f00e2195c82583f307ea1454a0d87db17c23c9409c8e1495df2bbc196876b15e6576457acaf51a9e0d746824b03827234ba57ac36306aa385a579ccef06c631da577c32d15c32b84577835d06b2319a577caef17ea0d946774aef8ed65764cc58c1e95c31d5410d876b05d606e40e488fb2efd2b76677835d192923ee313862905360aac15c8ce319de33a4ce086e3320a23ea4e9d7531fe123eec6e98a48d0b18a47ab832d19ca086c3b587550d0a23ec176862918ba189c7a1862d03aa54bc6a248fb8c522f6410d903b0ed657646e78af115ea1b1436786270d7a18b4315875505560994134943f20360a4c17f96b300f63f3401580e905da3f740e9813900da3c74a0d81088d0b18a43b595d906ba373a19bc1bb20190cb6314862d04de07c419681db203a0e741c98ff1203605847d6432d865a18a436286cd0d9e1dac35e8af515e2373c7ab83370c52189c7a186cf0ed618b4aed96611a8a31740ea8cbe8d031b3c3b5839b074a0d1a19bc393069a53b42ca8f1c865b1a041968223058618a4316826f03e2076caac901d11f60e741c994151fe2406c0a783368d030b0c31486271e863d5c1ae878d09610cb61378629065a205440999cb0d02076c2d08f348d0318a431681f1203a0e4c1ae901a865b18a4316826f03e2086c3138f47316e205c79d832d20324074103839b073a0e4c80b8ff12036031c08e86850d022c0c7a58b071eba19f44e946818cf61a0456e8ae113a63d32342d8b70c4e18a45778af31e863d547ab868513a70d6ca91432d8c52076c2d08f568437189c314973107320e8419699d113a63e5c1b99047203a086c19383211e6235347da82d920213e5e19686c507561b3cb9883990522189c31499c119ca338c7a8c8130cf633b24e9c32d0ed60e843678399068e189c3148e0b1b9e19ec246c6791c2a204c708421bb3a21dac1d086cf07320d1c36283ab2e620a44314997b337a411ccbd99d103b618a436283ab0d9e5cc41cc82910ed60e841a39499065a086c7a38f51064663441ab98cc8437)) (q (ReplayFast.packedGroup 6 0xbfc82883952081070647d977a834b013c05b8303105d025619689ef017602540d284591f321974196873b1f4618b431396951f1a18cc7c7865707563e7c7d1875d0c4e18a43aa87db1f261eec79f41a58176025422c8f990cba0cb439d8fa30c5a189cb4a8f8d0c6600dc05b8629083e06947c289ef1f1e195c56981451f260bfc6d541a5883e069432e80bb012a11647cc83b3065a1cec7d1862d0c4e5a547c68633006e014405b8629008e049c0a280731f26082c7c786571d46070445983c909925d0c24e972f101622f47d081d50b960f920e0c1ad00a2013c432885d115e07840e083110d15069632e80bb012a11647cc83b3065a1cec7d1862d0c4e5a547c68633006e014405b86c50d9a110423a81a5008e11cc20f972f024e132403983c9041622b47c788b72f6d11ce04a862d065a189cb4a80bb1f1a11642208f990cba1cec7d1863300a20f0c3b4876b0eaa3e7c28a8f8f2e623e4c2398f828a2b19741d986332f6e22e445383c909b63e0a0d2c44101763e6432e832d0e763e8c319875d0ed2189c7c28515083e122c7cf852b09f2069477c451581763e1432e832d0e763e8c31986270c5214547cf975f09f23c0c32b89ef1f1d145605d8f850cba18cc196804f016e189c31489ef1f1e5edc32b88bd15a621940a296c71f2503fe026805101fd116632e832d0e7602ec04a8fa30c5a189cb4a8f8d0c6602dc34384131b7611647d0804b0cba0f0c3b486270eaa504475b88fb0a2a3e1c7cf84e30ade13547614eb79f4200dc3ae87690c4e3e14294817f028a3e4c4f78f8f05fe2d5a04ac09508bb11746dd4095865a025432e876930ba23ec143873b0c5a189cb4a875d0c5214bcb9d81631f4a3efc7d58fad1f7218cc32b84fd1e0536ee314862b3079025603d832d012a5dea39dc4210e7503fe6dd80fe83bb077407e4dbb908a22ec1f0432d9b7651241964aef82c63eba39cc6270c521ce45774e938e7a1282729d7312edd24763138629123939360b38f7a9c3b058c7dd4e1782c63ef2705c6270c523ae475b97611d7a3ad433c88111d7536ee06380c11ed920ae27c882a9b631ca48274d4d81925e426a4c03100663eaa69fcecd0cf63b2a68ed8071a3934be3b4875509cd1a8e40986a28cbb0f5c32e4ce586d257624f5c9eb1e71338e36d96d296071b9c1ad95548e77189c314873b2a9d0f5e3b486270c561d541eb8b0307a531ee2228a1098c31b1435e981295c32b842d085891d3131661ce880495bb2b74833844520c12f668358bd909ea13dc7e74bd9a0be13f47e94bd3824659e247dc04701d223ea58ec60b01ba2c2609581aa960f0e741d383469607106c2734af388360f4a577c7d30d3d2b8670f85931d252b76223844920b928465088e1d0b523a62508c5930b2a38a232ec65d1f6d27c613c973e93d7189c3148f2a91f323e42ca85890b26397a4e8c58911f1225e2c48f3890c7218c44b491d8e721a7a47cc8f91e2616a472648f98b3e168472946878c5218ac78d45418a7e4fdc2a0465d8d0e23e47bb80d50cb923e60af8ffd02d623e247dc62d0c5600dc63d428784160a1ca5348f9874e412241dc6270c5a378c1b697588d0f058c7fe467d88820f8232ec15702da3f8c2ad8f76891b1dac3aa825305da5aa219bc07b01290a6614c89ef05290cb605d80c71f210a16313862900ca1a8c40986a4843716ec48e41d58c4e0a1419681d50d0e19f41b8821b0c520cdc5a38bd916ea23e447d848d163a06ec806865d062219e45f0881317b9123614283710cfa0cb40ea833716ea23e447d86c50d9e1af42464337850a0cb40ea867d06e21b1436786bd06ea0dfc64a88fb066e123615597e304cd0cde14283710cfa0754196837f06ea325447d86291b9e341431386870436307c19b81bb0622123432e46879c160dd45e941d58cfa0cb4142837104361b3c3b586270c5a0d1c1b481d513a20dfc41d86871a7e3f0457983a71e5e068cb9e483b8c5a19f431381d5065a0a141b8821b0cee20a432e89eb18ed1a1e5088285065a27441bf86cf0ed60dc41a7834706d219f410d86c50c4e18a456e82fb15c220ec4f88c771a9a1a1c7eb89ef2f2a0a52570c32d050a0be417d8a1113a20dfc367876b06e20d3c316867d0c4e0d1c1b481d506222c145848ced18ca06ec7e390092f2a27bc6974add8c5a19f431381d5043618a480690451a9a06ec62c4a1193a21dac14283710d9e0d1c196821b14220bec0be83a71fe92846142832d13a20dfc367876b06e20d3c1a3867d0436284463b882915ba204cc668d4890531b14367882894230a1419689d106fe18b433e86270ed60dc4367834706d207541a7821b0d8a284432e89eb15ba20a641495fc95bb1d743aa87db08b63f5a508c62d0cfa189c3b5828506e21b3c1a3836903aa0d3c10d875d0eaa19dc3ed881308b62bbc0dd8fc693a318b433e86270ed60a141b886cf068e0da40ea834f065a086c3ae8755168e2f4c58e81bb201a197417d83110cee3f1c5f0845b0fb527360228049053123ee36286cf0c5250fcb5482908cfb18a43168a1103e2086c196828506e21b3c31395db16062b7417c88fb202e2c1c67289cd19c62744677867d142218a431681f10d9e0a141b895db065a2b7417c8b0715c2406a33ec2030ed61d541d38fad28723fc408c867d0cf25672583c32d050a) (q (ReplayFast.packedGroup 6 0x229e223803b2bb221263ac884890cf0da41444447888e203c4048c750ee6018402f81ab071a00dc00980110072018c0328a27027e04cc1ae8867114e27741b782c1045254dca7a8df3158202bc36c86f307ca571455e86a9020e1a0c92a817d258d229e030805f101e06ac0088013027e289c099844706ba219c453876d07422e2a453c2e71185219e01b954c888f111c4078ac8888f018402f8037002601942f981ab10120e3457e81a310ce15a40838aa10a6e16e48fc90d7267a499c9ac815303264b0c223917290cf068c1c6806100be17cc0d58013002201941f29989101a29b455b814115ee128423f8135258121963af87b10ad213a242ec17702ea46a242dc18f030e49a242ad175031644e2429c03b05ce2e2c424c76d09d520be01d880b8ea61d7c27547d58eda13a239dd2bd2d02498222ec45d10121042345c5b92e1119f63c295f28adf169c545445d88ba15bc1e44619a12647bc0a691d88c1f0474912456f8ade183c4078ac50b322bf2309c3df28e9183e2b78ab908ba15bc2cc860b941651e4517456f901e116222ec45d0821145637186eb133512364fe89db06222aca22ed633101e0184032856b00c60ca401d8459264e1174239ca0b13ce0c4457e445d8b32601a22cd879150d111e02f801300225a142f280ae88232a2c2d38b0c87cb0e34bea43c994262a2c582947914690f1604990de87532a5c2e08aaa872b28f42e08a40866f188c4828867048d0cb61968a5d0b6e2982196c5bb0b962a4a18aca430b622902146cadf0b962992144c2ab322d0a1e01d854509c9082e1be82c106ae68120f0c7f9148106b60d689630b9625720d6c5cf0ba2297a0d2c4110629053e13b82a4828b1ca4206959a82530b5c91840ffacde373a048c6830df61b8c3ca8909128a602cb5188f72ded014602893e5088a4f82028c449088e4f72027c5490b15013602680b70cba0f0c36687690eaa13ac2ad857f2ac9013607f80c3028a053c0948687009a40bc7e480c3206e13e406180b91f2202dc32e83c31f5e1f540a980911fb6546c2209596809b03fc05c807b016e069402689ef07523f147c58ff106063fe414495b32a9101360d280ff017201ec026828707523e2a026c1a5029e1cec0a281290d0e01ec0268051009e19740d683a920063fc4cd48fff076613e41f297ef117a0034bd441ad834a01ec1d48fc4834b053c39d814502521a1c03d89ef034a0ebc3ae87550fb63fd43149003200e66a43dd8db2834b27bc1d789d282531d743b481290a55053e0a780fe828b03fc0a2814f818a01ec80080c3075e40ca0a2c14f016e2c2420f814f01fe030c05c807b016e3e2c7f9814508c23a4a0a2c45d00f61cec14399a9200e3ffc0228fc5083e02dc32e83c30eba1da43138629200a14bc27e8f0315325d9c0a2848c829f03fc06180b9018a01ec32e8629029e06b40d286190d0e182c7e28f8b1fe63ffc802873b050e13f421e99a91c890696062807b034906b60d2875d0ed218643058f8b08ba14ba0d2c61b2001053e07f80c500f61d743b4814f0a5614a42ed8dbb0c2a40020a7c0ff018602e403d865d07861da43aa814f035a082c0f08fc50c262f640d2420b8cba18a48018f9f206e184c39d828717b2408c21e8e4483c317cc06180b900f60134028865d0c4e18a430e8f8b1fe63ffc39d8287076613e4cd483e51c8a3c0c45b83c511b214fa0d6c14f01fe03147e8905d20ca13e4832865d07861da43aa81a589c610f426a8e2c829f17cc07f80b9018a19741e187690c5218ac3aa86872fba0fe47e88f9d20ca41a4233906709ee13a47dd84db1c1504a6209975e81ff03fc7bc807b1ece04a47af80bd029d04a603d8f6708ba069207fcf630cba1d743b483db07663d8407181290b5613f429781ad03c2082c7af8195089203fa105c4fd0cba0ecc03d8f67009a014405b971f2b2e110407f83e1032e22fc7ba8849051a04047b582ff072e3dc20f0c4fd0b5619741d9875d0ed21dac3aa8f651d8e062c07f8bb10b5e2eba0d6c5f300f63d9c30d84fd0cba0ecc0268051016e0f0c3b48755142e3df42748b9d0a7e062c0ca88d91eca3d7c45b867d2b2d04a632e83b31ec601ec7b3804d07863dfc0d68f5f03c23dec0658f6d050e3dac094820b0be6183c50b8f7d086e13e442941299ec23d8c32e83c30ed21dac3aa8129025612347b88a1709d23da417782d719e1082e03d8f67016e06aa0f0cf7f00f63d9c0d68f5f0383184ca619840835b3dfc7b0865d00f63d9c1e187690eaa02fc05e8f7b1eda184c39d8f8109d606b43198f69075212320d6c65d09ba189cd1641a59ef6032c0a7c3af1ed901ee02880b70cba030405d832d00f65de47af873b050e3e047b5845d1ef20ecc32b814f1ec606947b280e502e606b41f2885b2ec906b622e8f7909fa13e47bf8f7d08c2182ca1b41a58cba11747bc83b330ba3d847bf817f09fa5fb448a414f818201ec19697790e763e0405d8f5f050e3dac22e8f790cae06940229795029d069632e86270c5200e456886331ed1053e060807b012b3d940a58f6080f70cb406480951a9a0cdc143904d204201ec0a7862d0c4e5a548098fbb2d2e08f4c2b414f819202541968d4d066e41340a78fe480f7032404a862d065a189cb4a90131a9a0a1c81081ad00f60cdc02780b710aa07047e8882f034a) (ReplayFast.packedGroup 6 0x78401c803b0996194432787530eae1aec3778309099e0a8c4ea44cf932e24dc46683e504160c043b9879509b61f0418884ce89b7082c305836100c601840168329132e24dc1f283010ee61e543ef803b05be133e2d189f485bf221418882bf099e0b7c26d903e86131e544fc8a7d13b229fc3378311057e67140ec87c10b560c2429880f909ee14a453944cb805a265c49b88cd07ca082c18087730f2a078433b87bd099614d44fc9a3313b1132e4cb8937119a082c180877307ca1e5433b87bd0a621efc49893ff127223ac17a860b0dd6018400a84cb062227cc50189fb04660e2434687b3140a1becce28ca50b565f7ca8b44cb932e0c041f2802d12624ffc17a89d513c21a34151c9e32e720e0c4a8402d932e24dc466893911d6082c30586eb07ca0c043b9879503c200e401d806300ca0b441739633099622ac32886ef0cee1a9c3df87bd061e14c45c587610eda00b45108a2b143614d437d872b144611ec5328a1e805b0484016800f13f2252c502853d0df61cb41519736899729ec500947914510bd6105860b0dd60f9418087730f2a07843ef80390c4a20bc4a28943128223fc466881f28321fac1a8835b1226241449387bf0f7a0c3c17489d513b20bd4265482f905e265e10583010ee6182c4aec6eb06ca1faa489c9df2c6628a2417c3e504160c04a56837100be018c03080650caa50f4305879503c21f7c49b882f0cfe241456a8a7b14021c4c1599479052208cc51449058c4a00e401d86770cfe193c32886ef05ce281453f89e306c2607a417c937119a24e447f83e504160c04a5694eb0b5601843b9879500261efc3de8913124e14c41ed84f505f227ec08185268c170c040f083e509a6264c4338a21001e27e2269c5a704150c0610581e10b4e2a02105ca5303c22a1c57e877707ca1e543ef8061006e00ec0318a0b0c1658cc4f3832908e6082c87f90911ede134c26d9716841707845438afd0c1658cc239806300c20ca44f3803b087a03d491041e1841607844178a5d0f162b640dd82e70602024c03080370072018c194847321bd20be2d4830089370a54a34828e83c320bc0f0895d13ce1de40f0882f12ba126c3728ab7131e2a841f285c1120a11ccb51881715ed257655e83e4891b28bc0078a0a83c31b94105882f06021dcc2c8848d283207844ed835b2c662892246c9050dca0f944178795007624dc46687bd0f7e14c418784e90eda2e2c246490589361b94180882f007200ec33b9865120a164440b895c920b00ec01c867730ca126c41788171209263e01d8917896a1514274490595b21a0c57b420b8416205c24d420b860200e401d820b0f16194c37989a5119f1b942c889988dcb00ec456420b87ca20bc3ca849b0dca082c4cf899913361a0ca198905131e0a1ca4b899684170f9401b80390452219c155828904ce0db436087950026004409f97d315562adc5578a2513b625943ba86fb04151b9603180650d520c0446786e50b222b62467c59115ed1b9618083e5105e126c01d88d90d061bec37287750f2a00dc75396f92dda170449588eb0e56164421c8aa10a8a446a417c301007620bc56b878b15fa13ac25b8916905f2bf418086e50c5e126c1f2877b105e54dc4d088cf122f164455948cf850e2a7c3cf8017096e50cc2578a6b05ce1c1c2e58f5913c920be24d8287153e20bc18083e5002e018c0328e6f0d521644559943314d60fc4213847b2db657345744301949e126c1f2803900760c0452498650f16230c529867714961dcc37d882d8f2a00ec272828709d614c451e84b70f7a5df4520430189361dd431183e50f2a2a2c29885450602248c49896f90f82292c1879537131a294ca0c885313ad0c0651e83e50fbe4ffc4679497146e50cc52083950956536c3fa882d060227d224dc49b14861684529449b93de285c48b867b0cee2a6424d80610076019427288b90ad259bc55649d386220afc16e449b93de285c48b86831572017c032849b15a6274c2ce953715ed2b4e17388be93a7018401c806313a616744d28a6d037611e4194847326dd274e2ce89e6922f2ae41f28a170f2a27bc5698905122e274c2ce8a6c95a70f943f695371031245e54c8a1713de0f9445c899913fa003c512963313b656b448b9a32957b282c0079633145d2ae62d48ac8920b1dd401d8943119a241254cc5850b222b22545c03b09c92996030801307de56f252ec2e713cd285e79c8a4f0b3a2bf24f7c3e50fda27bc50b8abc93df0f943f689ef142f230c40c49ef9492167456c49d38b7638324e8c67f15a125765578683155524163de88d98a62139245fc0610076019446c445d80c2017c01c803b00c6019433b868330ca2b7a1f2c45d07ca22fc52c48d989ca5b4427548c3807200ec3c586ef0ca522fe22e83e5117b16a458648b980c200ec03284e5282215a245bc6232a1d22be01d8787115b12dc275486580c200ec032875310c90f9640788af115a0f94459c9650b0e25aa457c809007613940308065188215a2456c3e512fd111e4068af687cb0e3440483e50be6018401d8065088e22b2453d1f921ae054c9614447b3120f942f989d087cb1c74030805f002200ec0328809071a203c2238233114e22bcb3e87590eda0e9427482950ad20f9405748af901e0e3440480610026004401d806502826624456c56909c9)))) (q (q (ReplayFast.packedGroup 6 0x133c4ef4305953e525c535430192624ffc49b88cd05121fb4030805f00c601943ca99c52df20c0217ac591155d0a262d4828885bf1e7c2db97148513169c016803700720a2416f8a4b1366275c4c6830506f60bd2182ca3b11862924371802d136600dc01c988105eb240c50d42df851200e401d82f5065a22ac01683e505be0d441b683050a2a2614aae84d3844658a216fc0370072242c17482df13110bd61448039133e0db450282e905bf0c8c17a42898b4e0b7c5258a3b118600b41f284d3138226c44d6877b0511134e46184d289b70d6c49e44d394922c0c50d42df8dd6169c01682df0f42134c4e289e307021c243bf99d289a7204c01680390076134c52789d728320afc1888361126e24c444288cd27fe0b74d1994b5037619dc4dc986513810b7e16f89d7283224c49ff802d149e26cc3ca8c3112b1134e3b9877f13c90ea637783a8899f54b484544cb86a2558a22cc03906a2558ca8343e580720b9c1b39426875300e401d8a88865b1bc44c64309805a00545338a9b330a2b9217ac2e7006e00e417a800f060a509c4c5890b14550c161b6836713150bd601b80391cde26841b6890a851b0afc45b402d851a169c01642df90262812146ca530b4a00b2144c7a11921082e37d872c83c300e401d867c805b082c0f0802d0f0e282c4fa859105bd0a1601d8ad90c962bda0f0c061007600b4105979f0f0e07841f2805f0072018c032828515422b64c32864b0ca619dc3478af70d761b0c36c86f3287a1bec4d28289145e0e24148829b0e5a24349ff95450dca2ada144c6fb06b2677a142c3e50f42082c0f08285051a266c433828906da28a41a889df0efe67e2146c02d0f0e00ec01c86530de6233c4c64285805a082c3c3803b2f3e07841f28285051a250417a94fd113613ac25b830485eb0f9419686af0f4200ec016979f0fbe00e417a9419057e1dfc49b950d094a549c18483a90d1e61921d4c02d10262b52196c3e50f4252341c1896f07ca1e84a468383007600b4325897685eb00b401d89130c9628acb1989e2851b00b41f2803b282a207c72e941905ea192c489428584160784142836507ca1bec375802d0f0e018402f80390076018c03299df1226619434786530cee50f435d86c3051a1cac396829b05220e2450d8481102a289a146c03b005a5e7c48693ff11360c22142c3e50df61bac11e87a1007600b4bcf803905a250641b0877f12725c54cfc963111d60dc41c1832d050a61944b7428587ca1bec0318677050a1cac396847705360a32196c02d002a00ec361823332a628a2146c02d07ca1fb4030805f002a00ec0318065065a654c54b83a92ca20a32196c5ab005a0f943f6806100be005403180650d761b0414881ed2fbe1a3c2358301851a2a5a105c1e1005a0f94030805f007200ec031806513f229ec325878531be2a1c53f86510ca650f436e86fb0cee1aec36186f31326082c4ec941906c21dfc49c963111d60dc4a77420b87ca58cc510836533bd07860f0820b150e16a451d420b913600b20f0c1e1005a00ec22c8787041627fc27584b713fa16144fa420b841600ec016878709d612dc55485931485082e1f287a1005a1e1c3ef820b12820c040168787007616244568ab68603188c01d877b2aa2161c1a884eb094a1db425b891b05e20afc4ed420b87ca00ec016979f041616dc267420b87ca1e8401694fd2cd22424105881305eb28ac57b96332832278a105c95710ce25320f0c3e512624ffc0f0820b05ea27e4180966912bd0c0653c85bf12bd0bd6016893127fe00ecbcf82f507ca1e8418085ab0fe21bec40984d2860300b449893ff00765e7c17a830907ca0184009810709960f943d0803b005a5e7c49893ff007223d43f882fb0df6134c952926f0d2a18cc95a420b902a00b20f0c02d03c2226c1f282f50f42082c11e802d00765e7c49893ff0c5e004c00883090c520c0426986fb0fe216ac182832d096e10b437a85812ca208cc09f44d387ca24c49ff8a9b158216dcb34897686130f9418484cb89962a4c267c5bf12c1132e2db85cf12d50c161828a930b622a3a184c3e52cd253ac4b8430185ea00ec46c8301005a1e1c01d979f15260c244568a8e8613161451e4301805a1c4c87783db07ca1e8449893ff126e234c18083050a0212acb348964860b16dc2e08aa8860322bc01642f5805a1e1c01d979f12624ffc1f289fb05ea28144fa881113fe161445689fc841700b43c3803b2f3e24c49ff83e5041626244fd9537140a0bd637d954505bf1b944fe420b926250bc9ff89372a2200b41f287a104160ddc70c82c32dd652b4182835103b20a244cf88fd1339082e1f287a112624ffc105898b2a6e28aca47838312ad082e1f287a1005a1e1c01d89370c461f7c4339633130e0afc3c0950d094a13aa0f0c93127fe0f944fc81e1132654dc53f8e1910ce28820f0c1e10ef62a1a0f0c3e5126250bc0f089d9150e3974b198a2083c324dc44281bb057e0d7c16e402d87ca078410583010ee6182c01684d313f2003c510963313b250641b081bb06220afcb6a42a385ce0e84178402d8c160f9410583010ee61e540f087df00c200ec0318997126e23340168329054629ec50089df06220d8416f87c085470a8c105830107ca003c0f0955a854700b44cb893127fe24dc466951105ea0f9410583010ee6) (q (ReplayFast.packedGroup 6 0xb44e283c508820cdc030805f0022005403180ad12ee07a45028329057e0c443cd8473071628ac1ab89192a4a227c445830888e7465c13b938888230cb401689c512ee0dfc50243c588820cdc196802d078a10441b88473138a0e2c4bb8a05145658941ab8919050a227c184951101f61e9c183831109972024737447390120f1436e841106e20cdc3bf802d08e6132c1c5894f135a26c415f835733fd132e36e83710efe620437f802d002a018c1c581e913e60c443cd98f12dd2373c33b93c088e70dc401689c731020e2c5164411901e10443d497d5078a2194a8098a900c201942b484728823661c2ef97d5078a018403288090ad222cc20884731525104603080650ad2004c083802d066e11cc56289bf13fe0c442084473807616642c384e514ed10d60c0819324b50f161e2880908e50f161968af712fe00b44e4806100260f142f38aa1020e200c505841186fe03ec93f83ab25110f164bf8011005a017c05689c90dfe1c6c0308013078a0dc41c58a0b020628bc1e48aeb0f5e60c41cc919c87931e94c5943c5805a27244048805107e2bf4407886515d6282c5648747150d0e5616b92fa866f02444f6880f13ba279c2ce89d6865b204c196833701220184031839506d20ca41e2880d08210f1640688c30122018402f80370072018c0328b05142626a456f831103760f1452c4395872a0f2456c85a914910f2604888c3101a0f221cac091005a0e5440689ce8753024401689cf0cee19ec9e089c2872b0cb4048880d161a28d4371955f31010cde4098091066e20345824337806e00e44858091065a20344d48091161a0d8401689cf00c2017c00a803900c601940f48a1306520c449b593870376076c56f83a915e10cb6048880d13d90c560af814b21710b8e36d84ec850b088c6f641e183c22742123c02d044608844c2412982524eec16c922680a301448d991b5088646c20f0c6830cf62b92048c315012200e40f083e5141628bc111800f099e132c57e41e18122279c1718285048e00b402f803900c607844d282bb065a629c9b141e18122078457e8779048e2bdc18a803900760cdc56c86f309a6193a0f0c2e3048e00b402f8063072a078415d439585c60a1418a8091007247fc196936305aa4d841cc8a0b07024d92196c037007243748ff83a702be4bea171c2850122091c57b83150e1200ec14d829d134a645c1a88369145e0dec111832d058210d43f98afd0e821e7c4408aa1072a0b8a267c4cf0629134e33b95cf14150a16048824715ee0c54016805f007200ec031828505360aec1d283ab05d2279c0f08afd0f2a1de419b8ad90de6193cbc18677045a28bc1bd843505a661fa19bc7790122620c50541e18122091c57b83150e1220540f08ac915b213dc36d890d09a50a16048824715ee0c5401b8285053a2694c8b8393074e0da4517837b2add0a161428091062a14f419b890c8a7b168c048824715ee0c54384853c8b4702441238af70dbe294a29ec72f0876294a280c0390076659432886d9315513de04883370629134e397848114a50e56bcf80f5150d0a16048824715ee0c5401b8039050a0e541d283ab05d2279c246c2d905ae43ea1cac091006e0e5414e89a5322e0da41b683a1072628bc4f3837b05ae43f21cac091006e00e41ca826321e626941ac98a7145e0b9ca134395812200dc1c9848d21e90cde5a78a0a850b02441238af7062a024401b828521260cdc51783e513ce629c16989a521220eacc8b4337806e424c048803906f60d5484a8de713cd0a160488037074a0e4c8479095053a0dec4d28369145d091e18a8091005a00dc00a8063072a091c14284d313ce0cdc27b824103762b6446183a9150e07ac07a908d04ea0e4c84a44f781220cdc18a8393074e51b4246c38114150cde4098091050a134c4f38247072a018401b806515fa0cdc12081bb15b2205c4618a870ad64fdc883433781220a1426980610072018c194847326d50a16048839500720d444098afd050a279c173942709190a160488284848f091c1a8809100720cdc4f382e705d2509c5058323145e003c57e43378122091c1ca828585a2629a123c315072a087c390809109a6091c1428ad907520cdc575443585825ac219bc09115fa1e544f38709141611cc1c082bf3161091e04884d313ce0c541ca821f0e121f7c37381bb048e0cdc43588a9281a10d401b8039074e0e9497d91ff02be437221ac0370072438421a8a5289a70c541ca821f099f1c2404883e514165bc45174395872a024401b8039121626921cac091134a0e544098afc872b024401b8039065a240c517432d8f2a0d4418a80912d620b041b689e6862b024401689c882530b4c094430586ae0c02048c5a90122169c51d430186f6134a144c36904c5024618082890e421fb440c809100760c043c384eb096e16442ce8aa881230c0401d8a4301221e1c27584b70b0e2902048c301148600ec2728531051222fc527877105ce1e2c3ca89d7149222c40488a3711720c52180c03b09ca14c42d483010dca263c1ca889b05121bec01c8a4f0ee620b4753867730ca2922180c3010f0e16a4144803b09ca0a1c2988395149e1e2c7538a4886031e2c3c38289007650cc27282870a620cb4498830127fe0c12196c0630e4201943c3878b0d520b9c3b88037007237bc829817102de) (ReplayFast.packedGroup 6 0xb9c048952b0eda2024ab0403784e60044173802d00be00dc00a80390076018c02889b1145222ac32895c70dde07a44f98a1b13160aec515829d00c228b43478dcf0126076c874406184e600b402889b10076004451495c7131600e445586ef14560a7437f82e70ca219dc36c89f3002e1dcc3cd96e92a960c3c429405180220244016806100be00dc00a80390076018c03282db03c2571c56f836d00a207a450082e912160a6c1b9830f0646624456a93c10dfe0f2456841e185b6005c008809100c2017c01c803b00c6019414481e111562b7c4cd835b140218e445094f911d624ec1438ad7100e2b5437f829d05b90a1e717801683c30b6c00b81e1133626244c6828713420d7431c94f10ff10a1e0088989058600e401d82e70ca219dc13980170fba00b422c868f28ed078614482db0446005c008835b03c20c8ca9582bd050e1bfc14e82dd121e5054434833502b6092a16ec01105ce0244030805f00c60194280880915bd0a1e008801706b60b6c17a83730c721df4a7c893b0fd60a1c4298a7a83c3005c1ad82db005a005403181e905ba243c0f082f506e618e4a7c893b0fd61dcc1438ad685eb28043778a0483c30044173809100c2017c03180650e421bfc14e872d0a0219dc56f8ad72782078216ec017282a207c31c87eb0ee6281a16dc011005a00ec4e095c713662614123801706b600b44d682db126250bca79894e85b7005c1ad802d0122273c3fc82dc8513005c008803900761b644558514850f00e401d801105ce194433b88ab0dde005c3a28773096239bc450868f11fe2814aac8ae484e70f940084271a24e483413e9216802f00441f2801714a600b44e48a2f0446282c1388639114221b402889a53216005c028827313490146028801084e700b44e48091161a0a742234271945e005c01b803906a2098c1ac89a4802f0044138803b2b8e005c15c8af684e30a6c529802d139200444d283e5145e282c10f83593216208c31c4017805a2724008801705360a744d2805186da645a00bcad90e42018c03280170d5200b44e486ff01222c34008801500c60f9451781e91416088c1b993c110e62baa00bc09110122c32009c09f06f246ba008c011065a292c14388090022293c00b805f00ca004c1968287101e12844048011005a018401c803b00c609c402886770d0626cc5218a4908fe6194327856b14761bcc9fb82bb131a0a749d9427180221b745294051802e0a1c4078011066e290c4138911119a68cc4fa4017802628dc008c28700260044536880f0b3a2982008c011005a2724143880f0b3a26fa008c271050e0cb4008847b08f2203c560401180be0cb40168063002e0aec0328013093a00440588337006e09cc144824100a241fa139c6ed043e017c196802d00c6005c15d870b084e0194009849d066e00e481a921926ce40c416d82d9120e1ae448789390e5e1fac57b4271802e0cb44cf8271134901460168037002a00e484d90e521ee0b5c13b8ddc802f0a1c196827315ee113423c8ac1078a0dc420880170bb20bd200bc05f00ca0cb4009849d050e004401680b1006e005c01d883f07e6014421c9083088641f21e2c273065a113457b86e9066e620451583c5050e004402f802d002602c41c580370076469c21c907a889b0cb419b805f00ca004c24e8011005a02c4144844d22620b6416b91a10742466a226c27308230cb41e2c09f12ed0a26196805f00ca004c24e8037007200ec9be843d21c909ce02f8065065a004c24e8011005a02c401c847b04e209cc8bf809f12fd09ce008805f005a004c0588337006e00e413991310512098c91583ab05a6488a144c393074a48cc13c921884e70cdc16c82d704e64ee401b9101074e057c9914273806e00e41d083ab04c509c623d86df00be01941968013093a0cdc01c803b0fba1dfc13887eb04e610f49be82d9247509ce01b803921360b64872427188f61b7c385842700be01941968013093a0a1c008802d01620054031893912622314475872f0e5619dc139844d1f360f6ccdb866d04e207ac8c3427388f61b7c016801500c609cc13b99b703d2407a143c091161a0a24048832d15f22c3419b83c5126e23342b78091161a1dfc048803b11360a1c2728b05154a14c422e87990f790f16048832d15f22c3419b83098efe414a009c0130122296404888bc85132b3c2ce8a58802700b4144801305bb20244e3428980260c241e2829b066e0a74144880915f90a2640486dd051228b4cd089788513202414489a080270c241e2841100260a6c01689c9053a0a244d2401388220cdc1e2829b005a01840098473129e0e2c14497d5130a041c4dd8361283224dc44283370ef21edc0168061006e018c19489ad057e0c4407d82dd048242aa239c309002200b402f80ad08220f1414d829d07160a244a687b7066e00b4030801500c607a4194898906220dfc2394289806e00e4144441186120f1414d802d006e004c008803908222724517897f053a0de44d28263027e04cc4bf880f07260e9c56481a32579104618486dd066e1de43db83c5005a01840318329099e0afc20889b1129e0d5c1ba99fe88231b74267831100c600b400a81e90022017c056829b006e00e414e841112ae262c1bf8263072611ca267c02d135a27cccd0895488230dccc40430988220cb44048e6f15ee))) (q (ReplayFast.packedGroup 6 0x69a4afc22133ed1e363c6895e92e31bfc37e86f9196125be0b5816523f512461668140891712442458072922324447788bb892231724cd34907920e4344995816b23e1241e4888161120d25ae66c847b195d16c6884922f02be4cca01dc03b06fa16c2319c2450c6624224b2c06b00e20aea4b0c0392ce6380a01cc0391b9611fc6e1495fa6ee090488245b192be36a22d6c5ad0b7e16e42d98ef68b5b16c45e185ad176d16c62db85b1175d257e1ba8e0692b31b0c35d89cc92af255c6348385166d255e1c08383163d246e5f383811815246648c891a92ab25547038da906e6337a4aac955191a0e046ab495586f60ddc6414951927a35741c28b48929f3254591838318f125364a58c9507062c8a4a5c37729f524f61bd837306f22d7a157c20903ae0abc148492f9d1216fc2dd85b7171924a698f92ff05ae47c2493d25302f6457a491cc6b070a2ce248dcc1106e62fd248cc37b06ee2f92355c77f06ae1aaa489d375276e0b5c9144911a99a48a2484cc570b5230a23dfc2c703a11dd605a80b3004201a40f44659886222ba271c7b12bed0f5e3b783d709c513c63cc9487119a508c32c84f10f791a863bb86a08c6f1dd445488cd0c6e1efc0dc830f05d5241e8f8816521292416188879b0f8121be10f886e92070e24c6448fda4260e748f4475180de581235cda2309cd19063a88377070231aa1dac2290769150606797a088e7045420084f90a8107761ab8472828b189c3c2876e81430d9c35c4009840a0512003c1f70c8220cc05080070012077247ac23307120a5246cc7011d81235609097aa8cd319a4a1f48cf853a639a124c6e10491230e03e813e917f21dc30f47f9859a1fe221fc4270dbe11ec21f48bd9252526ca4b48b98b9e03eca5888b89177019c2ad48b98b9e50d2199c35d06650dae379822d06d663dc0e698e8849300bc0198248916f062408982fb0dda5f3ca26401180225412459c0111b3122c60088ec4915f004477248ad802262e2455c011313d06fe00881be91370044cb3488b8022527a441c0113401220600898a28463004411840f3802203ca1f6c01107d921ce0088ae290d70044c224869802260fa433c0112801219600894d290c30044b8848538022578241ac0112df920be0089688897f004425f482d80225502415c01127f1209e008940e904700449fd47f9802252ba3fbc011294112e600884b88fe7004449747c38022511a015c011005501ce00880728f4b1fa43f381428f230454415478d848608fc8724789a7424e7c222918c8f0330541ae8c348efb09a4117822d027d1d1e3fb838106f635623a2c76933e21972269da3309a6248a3a0c7e5332101d614b80748c47188c3c082bf12351cb63b4875f0eca1d5c46a41eb8e3a1c540f546ed822603f21f1c37507c51b961bf965485bb04ac16e46b9858a5632356c76d2e151a5601988608cfb1b6c3c4467bb00e2e92156c6f10559052623d81488c9f1fa4af6464b824606aa1dec6c90779190e2e1962083eb07d4bfd46398bca501a317c38d197112c61c684b08c170b9cb0045df85ce579a175c2e705d50bb617382ec8b470b9c3c8456f8bc662722b5c2e72d8914f615c8369312d1486173957e8a2b08a4cd54501b096512a27bc2e72e0d0d0e3d9834289db0e14d0344e98eea5bb2269c7792dc1133e3ca987e899b00d4be044b1845253d20d3c203034d1296173864288e7207ca0a82c12d6a1ab4197446986ba211a22ec01132e6539a226d82b1ad10cce09983328873113421c44598b52291a226c5a10b3e295a225c4b50a925fa2223c181032649920a7c1f710fa053a21cca470b522b32208c7ad0a550fa63ca96f333610f96954844525590f860c0817d22950f26025804526aa45d4222934e878b18049aa43a981d25c0cad94337849a097419ac46908c61b5a177c2e705dd0cb6288961a85eb2dac5b0859d16e50bc609281030212148407642dda98615a2005c8351176028c00583e085b7046416b8318857b00bc05c881c854712d43d69528851301ac03486a6850f1f243e896ca84e7101420693e284d700c40179088848f1b6c3cc85371105078637e88eb118a11ecaeb4149884e1bf4225409189765112032c5a900c7167c79e40618556597414781af30a1017e011814880a300443b0876d1d060fa4015403b97962d541bb8b6a8073120423d8dda806f08cc148402d8732598200ac2fb2f1100460088015057a0a8c5c540178d761b2c13540158076005c1ae803b006e005c0489551126250bc02f8015101e284a00ac03b006e005caa88931285e014449b88cd00720c3c031802d002a07a43bd86390f360ea43df405180a200b44e38639140d017e0088051002e0b9c01688bf315216644fc8639137100ee01b801700be554400b827300220b9c01d835105e21db4275954a80bf004413989f300a228b43cd802d1362024451a8039061e018c00a81e9002e00dc3bd86e30c461f74173803b127224dc47b88ff119a5434c4784a51b9e4f0433b86350f86133429884e9144100e601c82730022005c2d38853144100e6008803905d20db41a88017006e091c02f801100720ba41a88063005a00540f48051002e00dc3bd862f0122019403089cf135a271c40689c50d524f04aa8993b1385018600b955f06e6203ca9c405f8f1a0cba028c011002e) (q (ReplayFast.packedGroup 6 0x80c08988b495ef2bdc0bb817324fd2bde96b817d24912bc65248b7e95d7010c01f92a695d317a4bd397d295cb032454d4ae38e42345423f8d0695bf108c354985300da2aca56cc9fb237e06140bf92a295af0f0c32e97c32b952b560f981ef03f102ee06380ba818702ec06580c321a92b4e921815f222d2b460188033005e422a274ca9f0db613a4567ca2117bd2b3698a931b032e496a564c721007234543bc87bd12562494475881f31de603479944d3944e28b42698aa5152f19e43418db2951718142fc93f4933f216c4cf8a970e522a2a562c41f09452b068168fef12112af632e82631eda40a481c863320152ae65398a9b26ad288e5118ab9157a1ca40b19232957b058c91c4ab9a6821ca499d4ab78ee65712109c21306512ab68bb8aad24d52a6e54d8bcf0cfe2f32559c4152aed2abe957817d27b12ab60c9934084e70ffc1394a9f953e2f12555d1c123e2064c8904aa982fa4a2a3a2c7550e89134e5548aa508fe345c7458e951d4a3a8c25584d2954b2a949de929d05fe4e42554cd970b0e36ba552caa525160be493b4aa585f60c0c9c54aa185f60c0c9824a9f97a2161c5dd473b9e722cfc5aa97711789161617a81c30b0a2c941b98b4a8193032439d4a9b8d062f52521ca1f02c6290c8b845858b0a16745e04a73807225ac5248a731e722dfc1718b8e9533080c0fb9304952f27ec8b04a8b951605cc0bc92ac9527496c394926a951f08240e582f294cf00fc5334447830644da215d147088e4a721fac71b08e211b421583f495174be40bf924e94d700fc5354a35818e28d24e6c83f0e3a569a4e4ca8113991cee39d89c9229e064c9234a6d94da47da544c2f924b1285e50b8a348f333ce45d887991e7213a45e24a87a49205e49424a8182e605f40bf92f0939b27244e68181226d28ee08b8a3a94ff451c394914c94fb07f410192fc942f032c50b4a79840a07f41018a7926e529ee53d93af07fa4ec253dc40908064eb253cc1f32e6607e253bc1ff040e4da2539cb8109022f12536d1eb0e5247f2418d3110e524ca215ec2bd10625aea535c043008249d2533c041007a44ea525c03f1495299616b925694c3465c0be913e94bb1d7ca8c4a59a5b24a0c0c493a893db00fc08a89ec94a7294c96b81932491294e0c6818724fd28a6514913d147a05f4401918e949f0e641c696c305d1292e01e913893db081c4f6460f9376183a517d25102fa4bba516c721145a289e5178f38821f046408b810f24b9267e5138803133d03264e489cd030205f489b40c19296322205dc0bb0182032487b40bba196031498b40b98176459c05c90ca9493120423f8b76948329048b84a47a7320bec9d34a43a4ca06549aa4a41888e4cea51ec17b02fe464a51dc11d0222471a51bc045019a01ca4cfc85b133d28d6b50969f232128be33f8f28945b27543418e2093df180ccb549e593de279488e4a2ba2ce496c0ca931a945310d40bd927e8177030405d9076944f27244cf4a25884615a2511d21702c64c52510d5510ef6548250fd1f7239a05ec8984a1ba38e47b40bd9128932f044c4cb463d8c7a1bd208dc117023525ae3908c9712d6327a50bc0bd22e1284e1ff93ee941742c41219294940f058c9214a0584822422501c03d2289280605e80c320e527fea3383f113fb0efc2754791807e1e424fdc18302f64ad24fcc18302f647424fac17b2165046e08d810f24cd27ce088811f239d27be0bd8181239527b6207978093cf5fc408349e582fa44b24f1c27504f2449245bc51f0215039607288b693c3518c18981a493bf1f943f385ea83f307e44ef820503ee4e324efc1f926fe07ec9cd41f983f2081c101938493bb0b5416c936c93b7081cca849d983fe5f9207ec1ff05f65e9444888931082215cbc380fc802b043c17d80152f9e0c6245cc79f1171190e29b864293af12545a58381164912561c28494923f18640b2891e93ab39bc240847f1c4d27467a499c52c711fe61a4834b0ff21d8436599428ff3532ca1588b28c4b0e24aec864f2e521fe2269c6250cfe134a4e7c15502b2422230cd5430c31273692692bd02f645624e4c9c9031a05dc0c4913893931cec0ba81732285001e13b800690b7215442d817302f2452a42ac9c910b621524e4d14f248e0654962428383b617341ef8282938f1a7c20b94632e492716c3a823b00460fc24e1c41909452706066855a937f0d6c11086eb1dea0cba446c7e70c521ebcc98470b84521ada278c6f90cfe13c235bc6270de61b5a26dc22109b5114eb2094b48507027c38594e50506223435b84528023011400847cb88321f2a3eac7590fa926ee08d811f024247b24dcc6cd0d8a11ba4d9c08301120a52322c64530865b32051c03f0cce028c000881c9363033cbd18467317d26b638c98e4935335a41888e6e90b705d442d49a580da67a24d0c8752ce9267e8a992b702f649224ced87d282e1f824c2d1db257a057c85f491b8042261248cc9191235266e0db81ec933345c49858277262d265e08c811d2381264e65f8b74931f1e843ce879f1b1926361b9837b1add246e48d8c1e850b0a74142498b82a605348f84989901217aa488c133026a37da2d6c5ad12222f2c78085c31e29261e4c3909f02ae43124c3c15b02da478a4c2c01f059d25fea0b8f4892f30f6caea49778092083c03941a7823a) (ReplayFast.packedGroup 6 0x1c8400983af15be200c1da942b0e76570cae083f1303217a239dc5d3144113a69e083f1005207a21dac29714e5051e009880f028e1e2c37984e90e76570c3d787150ad227fcafb806d0cea0ed4b6182648e7713a440787210026051c3c582970e8a1f9441b96430396137c20d850b0ad204b41d887ff07161dbc48d80970f3113a63908013028e1bcc3c583af07360ad441f940904ab09543cc41478e42203c14b8013028e13a4ae195c10ad227fc1f8806d05ce008c01481d3012e098a274c1470e42203c14b98ad002620dc39d812b024e25c43cc855b0fda13a239dc80f00261ceca2482dd0f311cee40785690836202c3908147052e62b4009873b05ba1c8414b855b106e1fb4b0d84e989d2267c54d86568e77223462c8798828f051c1cd883e828f2a3c1d78721101e0a5cc568013106e051c2b4812d024e1cec4b8d4490f311cee14d87ed09d21e6412a82e907360aac57289c912e21cea0a3c3af0026051cb598798828f004c40782970e420eac20d884905da202c41b8a8f075e0a6cc5687ed0f3257dc1cd8971028e2b9427480c90e772a2c39d4a8f875e203c14b801314e7156c3cc4a21944205a40b1923094774c4c394932e94434cd40b791fc91571b04b11488d8d7666d225cc4b917751e66446879902de05c4844488d82d2058c0b390928f33433c0b691ee815f1a0c33f8e62802702bc306829710021f943a2801304c2613232bc65702c605448f2465794da055c963410f9476043a2e9cb410b42289a20ac7e52d9666fa12ecbe70ba647f2009c0af10021ff4401860d0e420e9c1d083a506d2195c3cc80132b8617a4c0c97d307e21b0453984330cda5704ac98af8838f1bcc1da8266802702bc30688030ffa200439083a707420e9432b8799052e62b41b4836d106e0fdc2f48ae930325f4c25880c900261b0412e878b038e52a420a98db17ce13863948aa509c22d6a20ac0c92b1e636cab79569154209e4590425d819209721fbc41507ed1e661b4836d0e8a0a5c3f287212b2e12c43cc95c31156644c1f895c10f161bccc25888c91571f9402f83f12b821e2c37999208f330a5cacb87450e4262b43f288370286644c2bb83f900260ece12695fa802713245dc801315e62b441d98799155e1fee0d18a268f332a6c56943b381760ecc98b479797ce2f6232bc0af0c1a0e941b697b50cae29cc392d7d30bd1174e86d8153258d13fe0a990d489d3215454d92c726ae45dc2e9935c89c319fc5ac44d3907e1c74ce740af86a2203c14b836d074e0e841d2839306d202bc130825b0ab61c8414b98ad028e512441f8721096225c406497c7106e14c426983c309c219345728a9f0f321e5c56784e90db628845459573152613fc5da44d3819212c441f81cb04bb2b940098a071571051e14b81272ed2041a057c80f0e420e4c41f883706d20e941d083a706da0a5c0a397c72b1202bc3af84df2bee20140e584d2815f203c390836d074e0e841d2839306d2051cbe388ab0e8a20fc41b82970fca1ae42758569094201b40938a230e4a093412e80af038e2a3c3fd86d703da562c3178bed019200e44b58373176d2a3e51195f7016603242c247258e4220fc05786f3281102be39084a1107e0f4c01180af09622b9439248abab121c8441f8837052e1d4c3c584e12bee2014269c6bb0d962b141338a8f0cae134c059872597b2004c5034147901e0da41c98c050e4a1ae40a3856901de016c4554725896e050a0a3c80f0e420db41d383a1074a0e4c1b48c050e8a20fc41b82970fca14c435c84eb0ede15a425083f70f261fec03681271446051c3799409309650fc31780b115922fb401c896b0e4a0dcc1bc8a8b16a92fb65218aa516aa2c165ae859d16951c96394872516092b260fc8bd900ae54ec39287291591051e60886c114e62fb4b8c8146982315e402f83d2980b1d4c3ab88050d9215e40a14bf5845257925f3c16302ce42825ecd0db02da47f25eac16d21952f3e536816d21b52f3637d8eaa978b2b7cc8a4bc38f1635c25ddc78b1ae200aa5dcc78b1a3d2c0e38e829291db1e2c58184eb096e17a2304c8ed0c112ede5248b54948f291c9404bb1a50e4edc181938684bf097cbfe4a738d826502516c72119161a0c69c4013ab6a1c845398a2d15c625844b5801333423a7c2408e28959317dc5644b9d93aa3ce25c6ca2716822e745c64ba58812100c9ee4b9d944e2d04341867f0b0e3c5a5c6c5870b3a3942512c7d31449195e0938a250ad201c420d985f2fb61e2c0e94057967e29b49ab899926464d2c8b88b9d142e4c2c01881190806195c02b42d9971a0b6491582d726ed0e568f5839526212e769aa917108924d2a5c6c2d905aa0b4c9044b8b830a060c8d44acf953e1b6c6718ace968724a4ab981992a62458a5a0d96d31d63d02484cb41053a24243418c04968331c43418c728f2f2a6c5a08b430f2e13a25a7c77f1bdd0b669b7922305b24ee259fc043008200f48c24b0d886e10ec8894b058e422b24545847f0902275433f8e2295933ce4564867f1d3611ec72c4b038f1620fc40584eb100a12d435d883728492bf60188035005e425a57cc78b2e4a071c275978b0971030e30b8074817702ec0614aeb82fa05ec8d44a038086280a45ac20303fa4802087c10f2382044c8f643b395d64d0c9a5934521aa4c8c93283b3087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cee39d8838959b615c3cc4ac98f9e2062562cb2312962c824e6c167213127264e689c9216a05b48e949c982b6055c8444259939209648fb425d87ea1e5c394825d1393058c4e446578cae18fa55cc0312aa52abeb56872e938b055c4e24a9f8042025a54dd42b2bbe0d2a4c6c59f0b42329c4c68dd4952f034cad94a939cd63992547c4b70b012a2e70283551a6928f6743858f1d31095612a991894574a049da81952321031e51e8a2a8173031c05c416582ca63f4c814165951605940b089f920e12a2e94798ff0b6128f651e98f325092a1ea9d8a87030605fc0b1911c950f63e40b698fa90df16a42d38b78866f0cdc0a6814b212113fe27f91df10de4b0227fc4ff10de053484d44ff89fe47da266c4cd320d293e8d0817b252928ee01c822312d528d60d297c308dd28a61b4836d2b41288e165802a85070dfc1414a1780fa0cf409f4a07ab6611ba501cd75013e320a500c16f09be055c95d41b5836a07a218ac3152a8d27fecbc8f8a93f72bbc7f949cd82c605440b39086818f031c50049c582da05bc85e499fa3ca05ac863491f946a285a00ac2d70029246e19182ea8c7b18f4927915b03264bb231ec91b0c7a451a48dc18d030e4a72476d18d25aa061c93e48afa52a46840c392e2837b06f42d481bd0b262f0241cd0d502e24cba31fc63f123e47da405c80b02ea05cc89e480ba2ce061c92d463f82c605448ef463d831246a22c2c17d0302450226fc16302d205448ec44d3901e23e21dac3b50285106e54592f302e64a8a1fbd31503124ada009c0131072203c1da88f8877b5f240b4817121950ed625b990e84ab27ec2c2914c80af6284a4e40078226001a009c839101e202402b8013052e026a0decb870b2a2df202bc80904aa004c3f280570c52570c3d78715076a203c07b8569025a0bb430582e90f7e0b1c0de883f2bee293c26989c5077a18fc36b41bd8e4206f21dac25500ae570c3908013101e0d9c1c9883f037b17a425b978b0f5e18a417389ff303213ac336863d0835015e40780568187562c2c04057933e1e641d083b504aa0b9c27584b70bd2586c4058721037a202407b829707ee030c4cf8013074a57dc1c984e10166015a1dac99f076a1e6220dc2e7100217a420a88af2fa50ed612a880901ee106c2b4812d09c2586c39081bd0186267c1d28393076a09541b3841b0bd2137cc0c83d289c350fc4cd82ee89bf137c5e18393074a202420d8569025a016c12a94572c361c840de80f7052e030c4cf87e50ffa17a402a88af13365f4cacb83f504ba2f9c270872902c6287a39dc16902ce44121fac73b02ce058c847431587ea0c540a6908e8e4b4ba4918815322150956407825486774e8c989817f24f9095619d82550f310cee19d8809073a142c20d880b100a1b24274c93311f1015e0fc8a67017620fc57e84e9233a1c944768729174a2a9402b8a1f2aa6068ccb848ed95b22ab2392ca29159913a60fc8693154a015c2748b11053a2c8212ac809052e0e9c1a8833b01ee1c84061801307260e841d2836f107e06f4b0d883f04aa565c4e681ef076b288ca9d825d030a1a4c50384e107690956a63823704aa02cc064872486770cec48d879890df052c0af90c08e4b07a45528b4b164221bc588433b90120a5c19d959715d10cee3a2801306de20043fe88030e4220243f2833b067e0cf402a85e911da15dcae5433b80260dbc40188090e420cec424834f0daa1c9219dc803046e1d1440087fd0fca106c02a856906760b3402d8ad7097217a4219808c8f7f1efc17649cf94764cd232bd8db0e52195a3dfc7bf05d10a663678298923f055c960485790d60bb241cc809101e15823fdc05d00b6158a3ecc2ed05d21dac12f469394922bc423d8b8e800f0bfc0034013901e004a30cc03f14050ee620d83b88b0b05fc8df456780d6019c2b34013802620242b044e9a1ee057c90c44d3ab8613a433644cd950e05fc0b992da885f247c30c89cf32d2474a1fac31523a90cde85d815f23ad08968f591f523da47cc10184cc801b20e400641bd8fa620da07bc0710fb1003642b80f7001a038c0de9256838f2a5c6d5867f1b590256aa48f671f4e025203ac7fb1535004e40787211012004c38d8225038e512414b8075341e025a112c99f0f321c844048075052e1d140e380130e361f9411287530ebe1ffc3d7880b0d7252142b483f5329a01b436086d52f865024c5d84d3010d09765368bcf0e761ca412cc16d21a908960e38013072654620e3c0130e4220240e387451006267c38d87e528920a5c03a8097085e5eec237826104b2089455941c7865a267c3cc87450e42202400985e50ffa200c4cf871b0fca0e941b481430b0a119c19b825d106e2f1434981c70ce909763368bb904b92a2e0bb817d24a909765c6825c8b0b004c2f283690286267c25888032ade03242f2858494e75d5c4dc4a2582c627924e4c1672135267e30d891b90120b72009c80900251cee5ea91ea876b058c90c4255b1b61ca412e41cb823a51920a3c4b7314268f2009c013028e183440183b504aa072c096812b0761072e51285690836072a12ac14710020ed4306872100260aac1d7878b0ffa200c47694672dea0954b93883684ab1bcc12a864c876b051c30682dd076a051c306801310060ec4096856900e217a425b86b905ce0ca21dac1470c1a) (ReplayFast.packedGroup 6 0x30021a9cc5306a638122fcc795137d17d6301873b18e628042fc85f51bb9180e39d8db318e6379c0b886029bcf17e42fa817121ad36ce39d96ab078920ce0b791f88e771cec2f5481d80fa035c04b4667822a36ca051c6670146207441980032d3937760ae92c29b77097cc334db3824249726d4c11d02224a326d0d2c5031249a2680c9ef1b521814300917304ee4c3265bd18124de05ec9814603a1b2180c88c4c198e3e0a52358c6b118320d7c68049ef93de368498b4ca5994a32da6d6c42d093136ae1aa8de0998716842cd8cc29b5326644f78603272a09dc8dc4a6d82de05a45364da18c024c626ccc59f1ce136363e687c50edd1cee39d88191b1a361625b97e8999301acaba4cc1931e1fc265bcd692c762f72652cd6906ee3292658da17181d2e0e33f8dce924f2e0c4934bf797ee1804301933a8807100c9f34ca587062dba4a7c17d03024522060c0c1129d19064ab864119ed324608992668a67324429d8533199132466608537196d1cf6155822904c61adcccb473b9b0a1cf41e28835192231d441198b50e7605a40b8860121ad1cf66c2882302761f9c65888650e7a1cdc3998bad194a5ebc3cc4cb19b0a208c41a8c911961365e11983893039324637882b9289e17bc6484d8db0f2166cc0b4d07b0f2341a6b8c41908260f025fbd3d50c0a4cf2503c36517ed0f4e1e981a500d6281a683cd711a0d36164098d8500ca168473c4d858b4235c62cf8d5d9baa3c1473a4d4d89ca106466d4d39aa122dcc1c28c929a3f349c2ad4d178de21f9c364843108aa22acc2798592d9a1392671d6f519c600aa683c0651cf132463f38579078a1b246484cf1b34a324a5f5cbeb17bd33a6b6f97550e7d338e3c583cd2ba132e6bcd807d2f1d32c6c5a8798995f059c9954ca5845a613c1344c978b3e392264ac7872ba131e62d48c268bef1ba4c0543c58bee0f12639cc7918e531d663a86030c0a4f32115c22b00553246c2788aa991f05ec94f4c898d725bd41e943c599120f149ac4c8d8fce5362645c7e7085a6564388857901e266fa2fbc5f50bf217dc9a94c898c0618149f84c798bea17e49984c75a66218049974c73a666180c9e74b8f8b2a3c5258ccb19171e66cc5e44c1fb00e3b54c398de5183e3b4a5eccbd91c0930568ba819324d12eb63998c1496532f845ba8b5f28f22eb2591c00f28f23ba2590cb29164251e45914beb97d62dca638c6cf0d7a18a431681f1287e59c414c4be78b1216845f34c59a5e248dc0a9911098af3cbc700800f1b4131562d082e097b32f6479e4bcf8f66165a5c1cbcf06fa2e0a620cc4115df2bbc13a827920e92bbe577907a9883278c0a98c31986209d413c91509863456413b92d293c7278c9098277225930a66d383111a6910f632e843d086e3dea60fc3011975305639b86d6980b3cf469b8c0518a930467028c173366376a4dfc7f51282505440f8c11182a07744df8c00982b34d4b5b8c52982367bc702450398a63cf42818e0533be369a602c7730dd60b041108eb297db4ab40be93d697cf3c8cb018f268813197420483fd20c5094e36286270d7a18b41298de30e7d2f660078da697ab0114025846c979f2dbc1bd8b2e8b5f16bc2d985bd1d2d16be5de85af17292f163ef879d2b6e53aa5e1ce0519ba60146d3445190261142010c02133b511465e18549009e169c2284bc38a92013c79b859b1dcd2e0e1c28c8e94a72e0c23c8b94924f38445ee837919d1245636e8300809f0e9402748cf831e45b242dc8cf0702253a42ad2ed221a054c919484594a62f0a223c85b10aa249c0bf84468017245400588448403080410381f905e64d825d2cb4d0b762d7a5d0c0e92d0d013e47c804f0e420e4ccdd881896ab601c5d045558e422062027c04f0fa60e9c2aa978d13f65d2c4ecc7291c39183ec80990285d7585c1754117822e183a42dc13110b5252e08c89d8919f0dcc4a542db8b8e5962145c6e1119d07fe0ff82da810b02141454a1781de285a539ca7316a90a663628298971b10345d24a77840629da4f9c11713e5191610a8644916315bc4584aa98dfe58da079c02501e5053e020814e92ff08a46f940098196002244dc7b3113508c63f3823090cf1fa4433465795524ef22aac7ad009e15542a48b8d0f9e0e9c2c587e7097a09744bf86569787463c89e818922a5013ebfa9411009d10d6cc18435227a05f48b34bbb9b0a42ba198c37d06612ede1c2837d129d25fe3b796cb142d1b4636893aa866325fc19846d1b2224c520f1c1e3052111d636386d108e92eae06e84a0971b1f4cc384b598ee637ba33dcf390cf63b525aac6cd0d8a11c2588c7e92cad2be6852816d2381299653291c095e741cc0b6912095e34294120925695df09dc8764ae983f2082453b4ae5a24e462c16b917890df21bc5c385a517552b7e2f585ef085a5f4a51eca3d0b4e165473e4ad9a6662a4e0b791fa94fb29f497d81ff26210a2e145945281631aa434f8069041e4cdc05847478e8e2a4c70a83731b7d2a4e3a38cec939b058c4e640af815e2a4a105d48f2926082a56bc62b0c521b34362993c95a751244e44acf8d761b0c148483190624c8a2abc5a10aad10ee9aa843b21b12806500815d02d24b12500d33302a24b9a26fcacf1402137c0ae91d2959f280426f91ee85d75b0c0f882c705d520e61b083531ba9)) (q (ReplayFast.packedGroup 6 0x281e1ae8a069cf739ec6494e938b36167c6844cf18b36167c6e24c6b99e20d8c1ae8c6a9a070da429e989503a52ff65fe8e928d373a5c34d8d029d2f0d7c1aa83631839302674b836506c6302275cd493292d3ade75b816302a2475a75bd2b902ae47b275ad21f02c64c7a759d7bf02c6059c8484eab93920ce4ab748ef8cfe23ba752c08f04953a8e78683111b213a863d187a71b6d363e3cf8d8e98931dcc3f585950dd63122146c7a7051932762d48c9c97fb0d8c1b28bfc877f0efcbe64e9bae5a440a74bcd4f06be319a471c4ab11c6670a74acd1b06be30d2749cd2906be3112745c71905293a2615b969884971b8414e821f0495238e4a0815d11c5366e0078d9a9b1f1e543d08d8e9d07056c970469b86aa0d6460341e583ca1a6cc714e818b2639e23dec7730f7939f6371980a9cf7321c0078cea9cef1ba4727430186ba1b74a4783011cd7250440f8be89ccb16a473b4e638b5239526b5c5a91ad535be2d48d6e99f70d8c1ae8cfa9cbf0d7467e48efb38e23bc1454e5dabb6214c2ef4e5991de1caa554c8a10e2a2aa272bc8091e71394638b98e29aeb359423d8d7483c31b7c0f04c798eba31e2667c595199d391633b84529c5f1eac3c296dc9c431c7401b4337866e3882713d77b1fed388e3b094549a1b16a4686498ba00a3efc0af8f7e930b26144c590d102964252710d1ed219a054c95c4e1d84b21ca43cb496fa22a49040af93548b6316c44b790d902c2427a5e1cbc31e79386603e87989c17278c0af8aee9c07156c04b8081151d0af601e82bc800f02f40034e0184f209f49c140e581ca4f2a6f9c5951e212816502939c9bdb4b8491481532205379e2ca8df681cb03949744129980a15fa072d3bb274a4a6c9bc812901c929de87d921d02a64b72100ca7704024dcc0fe939a9bbb16a472d49fdb26a52144fe4db3869e0dba6d0cc413211345e78885951e6d30163f386c10d9261320b9cc0502e64cfa674c6ed257a065c9234c7393e6046c8fc41b1836215aa102cc7323e10806102820084735d6c801408d84720232671c8610afd322e97193c503124a52644c031005e424a63cc7550ed61da41eb49d580de019c250448da1261234870453b93aa14ec29b8ebb08fe39ea639d121031a474a529d71d294529265248a5286c30d84961933d0312499a02fc60b00be215a60bc6270f165b2a598cc1716624a7c0c391aa966306240c6914896432c845984c1198222d4c0c4914a8e171c2c114974497531d543ae87da940b2ea49ba8a05220530e69e692f702aa48fa301c60322d10d4e1a98c392679106620c83ba98730d4c961818d22e5305e8ae92ef03264942608c18d16a501e603c818d13e130160b98da096a746b4978818725412c66235986108d918ce9ec937b278a443431993d092a30dfc4a8494f929e2d4a517ca2f02ee520a517d2f10302457a0b9c1731502494c0c2924c94032234c2c473d8d861b2c39f46ed831606449304603a572063498f45f9808600f48b7417382ee05cc95045f585f61bb21b0d62f145d0d4e1a992ef02ea46aa1a9c177030245720e4c9f92269071600b87550ec61dac3b4875d07ae162c00b81c50ed2664c3cc41c5a9ce1dac65c81c5284220620e2ccb90d9e1af4c7481c90d8a204cc4982b92d56156c39f806b1d01005e47c8017038a17d42fc842d126660ba0e2c01714020d4c00b85f511f260bc09e813b314224cc432802b0d821b24a5c83610c06071439e46038b6226fc47c982f3142624c58c4361b16a0d843014b8f845a624a4fad0d913ea420a5b5d1ad254205ec99f43538bea0d4c00b88f92f8e60ba1a9c35311f12c6640c84b70f0e322464a435386a617d4301982e86a704c400b85f506a62c645b58ed516aa601c7698de528b230e25b5ced516aa601c2e78eb496332c642fc8ed516aa601c7698de506fa502a58cc6f119150d4e09880170bea0d8439d8933085a17e440983531e711cee25b97e68bf324bc7808bcb0b9a3a821a9c3530e760d4c58c85f918210d861b089329517250c466894511ee1a0c290876d3461270e3418520937f26fc1b18365180125c64b8836506ba305a4b8cc5306b2381248aca8b06ba0d8c67f48e78dc6395a3bec77d1e711f2e1ae89148efb2f645c785951bee003c6ca4017802e17d456f982e86c30ae468b401786c2005ca5c85f50e7b1cf463c85a906ca39046b28b7f01f6615239ecc531dfe2f2472f8da7012603ec852816921590f4e3b99488879f2f642d48dcb1cc2003c6b2403b8076381c5b583831aad005e47c85f5305e15d4bf385f5305e23e41b08577079e08b42f78c8d07a60aac06882b5045a04ec09e8ce307365ca41a3802b03a61d643ea88e7002e1f2c23743d3845a323409d8263111a1df4a4582f30e7a0f4c1c48ace8e7b325440c43cf86c217d439e83ce91d30d74180473d85560e444aa8906879f15dc3f3888d079e25c439e43cf8aea15dc2f79913111a098c47484e52c160f3c1e948e9b226223437888e919d213921e9c1a5138611bc1e98c052b65270ebaa89c3180b00a403481d286c30d8447c406580ca39821b0c361316926fe629835f1a691cee6028e068bf30df42fc43618bea60bc1b085ef045a3234301cd8510310d862fa982f0aea644c27284e70f160d6eb07855a86a70d6c1a983612a390d6e69a8cff06b6) (q (ReplayFast.packedGroup 6 0x23e421687e709be539c6c3836e812b058c8424001903223e400085770fce02543cc83930f320dbc094c27302510ab67978279198509ce37887132e9a3dd44bf412992aa55ba04ac8f9000217bc04a96ab2d6604a41c9836f04b6540c33d827303463a4c4aa892884e72ca42d08bea82530ec4094980f0cce294463a867a8253230c07782ad06263e8a04ac0012d5617bc00088c301d223e43a2810f01c20094b5987210aee644c27787e7123e02541c9836f04b608f4a818d871cf61cc453381f9177258341ad850d240e04a40028b8d04e625549ec4129886a3e0453d9598812b23e4000807d0aee1f9c1d880990e8a689a000c81911f217bc25e8001139203640944001800223e43f3873714a2137c1c9836f0de20cdcb598bf501665e9c04a94d4866f0dbc11e85ef0a22043c2868721123e032430c950316aa22d418a833709fe26141018f052a4611f45cd8b6306f62c9a45ac5ef14a212f4094d4e70251229e3988f588e6f00042f788f909be0e4c39b88db0a3e0dbc11e8351022e1c8448f9503183e22d44538315066e13fc20586070406324245ac35106de540c60f891f0a3e08f408b8721097a096c45a853f3032539c2bf863f180a01ac1e8920710b326ec002c2a92a4621ec42c8043007a00147888f35225d26ee7ab89ba916b0dbc1a8950313de307a39bc8db1f4d14fe53e8203116a07f40a592c8800323e4000853f286e03644e4453f8e661cdc3f38d2f309e2722000c5ef11f200047d583b10a7e236eb5989c88a7f0dbc11e8511022e147c264872109de247c50988a7062a0cdc27f840b04060aa443d88db0a7e181c648c26b0bf2548a509c5111a5e12f4c0c960b2fa601ac6024015881a102c50940018e4217bc0878c911b522acc7d583b106de08f475b98db139218fc10196b304b65a7c06486190002548c1ff8c7300293eae1c984de9b5323e42f798192c1932462a5812e823f047c6d48c9126493e9e064886e9f4b080c0fe936a95332a649a195229f47168caf44bc78d262f1a156c3910de20ab411499d4977f2efc5b84f9f809e004a387c70f0e2217b27bbd21b25b2054c87c4b1fb2123ddc6208b1e9efb400c7f3814d1ef92efe09b8bbe9f3b1d142c54f9b81aa67927ccc40b0c0e25b40d34f979a5e162a7cac26113be61320e1c14303853dd6385820894ef582cc014a05911a22ac23749279eea29da358c9270d622812072c99f01c93e4e5c48b8516c2003c5a54f918286137a5b7ce6f1ad22f740078b6e9f1f548c7c6d74706f21a4a0e1c0c9038616242d08bc09e033c747804f858f2a5b8c3e04f81a38a058c92d4e0b84f209d47054f7fa46e057c99f4f73a5be487c0aa93b69d2f48a40ab92e097633dcc5d8929305fe4e3a668c759096a6884a2e48a79d2e229a625cc4b053a33424ffc9ff1fe53d8e0ab914e9c07055c95f49dd80ce380a003cef91ec627740a990ad20f2001c8754f79a42e4e5c16b93649eef3ddc16b917b24da001c9af4f77a39644b400392129eeb3dd40ac816b23ad3dd684881552175267e4cf815502b242827b9cbb105f60be4938466b8cd6656a7b8d10302da48a24aac98d12a93dbe1d083ad0f313db60b3816320e1382e70591649ed70da4c5a4f69a1ea059c98a4e7bab7664bc0f84be79cf633ba3becbe70ef93d961ce8393085d3d8e8e492112256001c90a4303a38e483c181921e9e3b09d478e4f61a71e4e7413b919e8233048408c922c9ebf02f406591a0953f2a7cadd4f59aeb2097a6d9c3931b6500060188033000247fc90289f122453d469898f5123dd3d5e303840507fe4f7a7aac7e932dd3d46018952293e7013432e82a92a4621ec2028895154a3eec82081ff202504564f981149e9b057c8e54f4b84f2566a782c031005e000484a907113e2423a6d5c6cd180933ee67d8dab1e09361e12882610dad14a63a987570a5135f67a58d7d0b2a361a7a5c5a70b1e367a7a3c78b03493d0e643859519013d06c038ece9e7f112c2c54f3ba57a055c8f845138a2654fa639c16302a2477208dc0310066479a00ad263267247d499080152601045608d8c73022a4702332c66505113a5e74b909d029a478274bc15f0296430a503c03523e526ee4dd9353080e4d124ddc40b080a4d1a08bc11713763cea34dc0310066480a333c69b1d2e281a08fc11f0ccd3cee9928119023a47e2797d0811e5e45ca79ad56d22f93cc601f803d22813cbe0af91329e574b94883815324592a2679c8d3719e6003c67f4919951249723c6d1c92496054c85646338c661e3448c4f298ab63a24c5a49dda496455c00392d085a7277490282d3243d3c7613c91829e2f4b8c915815322091236246824125953c4e10a81ce9a2f4c740b1921c929325247734cbbb00e32ea62acc551a2d3c46021803d233134562a294c495c72b8c68a4f0599f6346a151d79f28c60a8a0a7c0bd029d3c0e25b84e69e034e048c64d19a5ce48bc0a9910895c717cc5718d189a8335047374ef9a42a43cc0a992d49def04b42b14c978b42325a760c5a11d81184e3d186129deb11fc6af4ef18b3e162471f4e8d9de2386c2408e8c9de311fcb3f4ee5a47e058c9a94ecd8b3e374a762cdc5001e3582761d0d702da47e2760c59f1ad93af62c48dfc896711e425942859c26318c7378ceb1b7a0a147a949058ef224126cdcd9b1bf1) (ReplayFast.packedGroup 6 0x6d61ce8798814b3a541b1836517f10026004833f036a0ebc000839d10320ab4b8f9825010656942f280a4855b5854000839d103220041c383ad306a0ab4c01961500025ca440c94c3298a0d1c044809109ce1e2c35481e927820edcb09816f02e2174c85043b7a9865854044809109ce1e2c354881903d24f0436a84e5313228d447c81d730462f4c5d88d691d82174c50191a4870f598413188ab29165b22156c001103260d41d6839d2e525854a6197b5163a142c00b850d0bc65f540f482ad070e26fc0b781710aae278c84743879ee22ec47a18ae11e3a1e22156c22d2cc2098c13488490c8e5b220dac33f075e0e1c19f9615001200040da8439055a1c4c6cb82332b4a1504c1282910ec21894a0187352b990ab615698030872585400097292986531429c84e5068e1b2c429873d09ce582c3c583b716d10ffe03283850ae50ab6000880d075a5ca45c796152f6a07a415641b58002002419f8387101a0eb45c79615298621cc58e985d1b2e600c00094c5068e06d4156c2ad181226fc0b7817103ae167c24a9094855b3dc45d881d71d820ab46414387873a0cfe0048798855f1cc439a850080130e9c00441d783ae167c2d08b86855b0e141bf8c5c8013002447c41a58a6206947cf8b2e834b55bc20b866d03025ed47614009834a000419c833f06d215d42bb813d074a0e8440c87fd0bca178c4008b111eaa00043f483f51d66126412c82ad2b2e567c035829704de0a4408b8f7515a200242d1863b15c61e5c39489a880130fd43c584e501625e743cb812900860022156c49904b20fd4ab784172e6a09e41578561197614ec15642af8f161bd20d2c1a53005075e5bf85a91791069647c872100020ce419f836906a21fa425b8577027a04ec1d283a1101a2eb41fa80bb04b20ffc2548797070e3c0c08b84e50a721e2c0d281290086075c243826f0e260abc5688008890f02b405a80672f31075e0948043022e103475982032ade16ac349852b0bee17bc22081d7054e002443d8031005e000c42185f52109075e759820304de02b403481d715a2167c24343878f2e0fd4759820304b202ec00083392ade04f42bb87210fd20cacbda810f0d261c8c13788c70e262b3c1538f7510f621e456889db10be254c4bd8311070d1c8e05680b50bc20a5a2fbcf3912da2f2c5bf8bc912d2002438485f68d27043c75982030d26068c13585a10b3e295473c838500111a4e2068065070a0a9c43f88cb091216a45638acb001112a639887351ea90ffe759820304b255bc3908d97082e00f413c82a710f61a4cbd68f03022e13943c581a5025212a41ff844513691a4eab7841704f215cc33685a1166519b620b956f0302064c57c4573993e16a466e453f84f2105e7b68af287674c7c17f930884e704dc5b8400180020ebc13984df000209cc40e879884e70e94000c00104e63e6c00083b30742137a194c06f00e20ca21fdd24b02f6455a1d9c00107320e84794827285c73ce4c038e31197639fc6f28ecf05c63b2a18bc169106509ce7b7800083fb2bd41398c6a800b07f478b400191f2000400294c30bc6142c39b40058e4a001447c80010bca178c3f3981929ce200440183b106a20dbc11e89c92d660c5c6c38f9504b612c4212857300d60a5c1f8891f31b618fc66d960b0a7e258457182c107661a4c4b58a3b0e461c9c1bc81331fbe5db21d9d207022e21647a043178fce36b46c39866800b23e400085e30aea0014a61850b2986644c53b40058002001440183b0800b23e42bb80010bca1f9c392800511865acc074810f062e0e4c400836f047a096c1288d870d6e1d54314865d13f63524638869f078629e4533974b13e601d4bc6431781d2043cb59866331aa5d3c1fd841f0826108411e825b09ca64e49038619040219b42d187fd2d9627ec026974b0ba6548a002c8270e4a23e42bb80010bca178c3f3836f0726200411e80bb07ea3acc12c956f04062e745718317000a1e5c39482a910f60ecc4ed8ac314d211e452643b3957e25d40d1826a800b25847598203047a0014035806f07f6105c20e95972cf22bf430c8f8e800b25847598203047a644c1f8812930a6010c1ff86270d6e1bcc1d98bf515a23e3400248278e4a23e4b6c80008e4b203400041fd9df21ca439241b18e52267a000c0011031005e5288b088003000447c81b1002e03540fe44ffa33e4a4c0c392e083fb1f9ca738c05306e1c44b5740799eee2cc427f882700f2080c0fe9370916b061c83d407993e201e403b90c2904f4bbc8878153246913fe8ae908102a644ca00bc1b1002e13fc333815b938a424c0ad91d88e6f530cc0c9803096e582a27fc017036223e445586f1111a10e4413427386f634e41b18922836306c4bec800083630004b0a81b10042073c1ce80170cce09cc275c5a10b3e0cde6ae8e7884e700ec4898a88836323e42ba9913000209cc1d38a0104c6624cb6681b109d6600a139c001163a23e42ba99131a9a600a00bc3a70003206400b879900020dba002c23d337e0ecc0748ad1021e0012094c9cd23ea05b4869400191f2005c3cc8001085a1f9c1c98128802f23e400082731032230c00d85e108fa0cdcc07829706de005a19bc47d0e2210b43f38d87066d11f62ad96ab289201accce89b8866f230c00d807d0bc2071414b809684e7272440c80010e22)))) (q (q (ReplayFast.packedGroup 6 0x156000805510320e8403a8077054e178c2888f9680eb0e940e180770c4e18a402a869f00020d9c32e803507260e8440c80f70bc6050c62a978d1f3e01d481c906d208a41a420d8f9881ef000402a881900ee0e841c982530386189c314869f06ce0db432e83c30d8a1b3c2f480f704720a6414896832eba50fc0348ac12b2e053211cc5e90c5218b400082e703e21d743b4876b0ec6189ca7383d72b3e0b8c6808533047103de31386290d3e19741e187690c5a3e7c07b8d6903a207b455299932e9608ec56081a313d5094e02a80db103105367be8a15029a27aa0e1c0550932118402a800106ce0e4c40c85e5038505363039793029a3dea02ac0770726203412985ed00020d9c1b685ab05660e9440681d50d8a189c35e83510e7e20a415794e702620152159c077101a094c2f694e700ee0e4c129880d03aa00041b3836d0c4e0d442d5813130ba0a6402a82af9e7265d462b8e7d0a05094e406800104a61784157425384a620342f742af86ce1df2129c0770742000412982a786da19741e1876b0d7a18b4177883b2f72593a129c3a500ee20342f594e700ee0e84000836d0ed60a9c12982ee854f01dc1c9880d0bd611f41d0804d0e42197401a86c50d9e18a448e868708c2102430c829515aa105cab783f5021e3d2a03bc3a700ed08ee5248bc683f3341c33d41a58a1215a2083c461093101562cf805481332fac5f14095879e3ce203bc07703f20254b418001316a026c04c801f0726041c45888f8820f019c083848680ef0e9403b408196c6003c5cd4077872601dc0fc80952d06000440c88a506ce0d44c5a809b0132619c04088f90afe5f4cbe28c1f131a2fda04ac07700020d9c0fc82e71392050c3d283932ade0e841d283f5012a206440087fd0bc65b2ca5c813f010626cc20b866d04f22c840d28f02812b2724759823b028615dc3d2991300020b9c168880d175a02ec21c8095010604fc43596cb05de0a9c2f095e933ae567a153c4a90bde1ed435d86ef0e6a119ca2d8670812b1c841fa956f114a105c13c894d012908ee4cb97b5022d08961738e2280ef1b2c36986c303f26584000836700ee1b2c361800105ce27243fe8414812b080c15395130631021600f810a80ef272436586d30d8600041b381f905ce612c010813f0476038416480e92d9609bc40c872105660fd41c9956f07423acc177810f040601dcc2e80850e7a096405d86451bc61a3401d8afd0f6a146428489bb14d6566a03bc3f5040655bc05c866d082e0a9c4f8887b00ee210c2fa8095214907e61b6800080ab16846ea8e792852329a003c7e70a390006000800700aa1dac0fc96e500aa1b3c3b5800103f232e41a641f980aa1b3c3b58007000207e4112838b316a0d3a112c1f900aa1b14367876b0c4e1af4314800700021a0440c8db3301e6354035995e83f30da40004065a9ce3e7202ac06500aa001c0008225071607e2112d42b00fd07e6000805500ca001cbbb88230fd2206438796af01aa137a032c00106d201540038393087202640408ce311f1015600397d9000e000402a8819071662d41b48f2880ab001cc5a800705763ca400087e9000e5aaca248d970a7a5b0c15c823d05761c841cc80552f6a03a445b82af03f228841128c7502d227bc59f8117123e4d34a9185a100ca2bea112cf3900cb019418b816902de1eec8f640659a2e1eec99881632459015600087e9000e08b4b55880d0de212a4a248d970a7a5b0c15c85ab00aa143c29c81d701ca0cfa02ac1d700021fa429e82b9045a203437884a9000e5aac1a0835b0e1e1c442ba80552892365c39883990e1a2b542ad8067021e5b0c533823d05761c8403281a3044901564f08054844b247c9a48f510b4205bc2cf94dd09921394559822486b71bc4c2c8501004a15acb6540658732001c2ad810f00d201ac00087e92892365c29e96c314ce0d0440696ab08720ae448f86f1047a0aec390807d0b563ce419f80910ede1dc43c58d0303a615dca2788830052229c37b870d06b628841f9806502d205bc8f58a071531019668b806518521ee44739714867f3ce4c038ed530e635fc68e8ed306c60f4a02acb9f0a56192402a85a2857700047b5800681cb3404661400994821ca45564007800e1dac00480010d9e5c12003c00703ad036e2f288f8800f001c00480010fd214eca619615070e3feca65961103d20aec1c5942b06920d2c0e780db10021d6416686c32bf2597c422833f091a584c28593c10c9a03945a083631211142e35486a72f1622ca15dc0071031036e06d82ba80f3223413188ab2916074a003c80d000200241c38ffb0fd22e3ca65853b2c2a0e74b0883af03d2073c1a4834b059a1b0c365965f124e57e403c8b1f000e30244ab836306be2c6a03cc00100123fec1a587212c2a07a40e780792c221b5419f8845091a26fc28598370bd9142ea0d8556891b2ec4634848d17c901e6b0889272986142cb4680790a822c7c003850d137d150619f88450a822ec44df8bfd181214dc07d838317762fc22a0cc8518fe14dc641453b870e0024217450d97fa302429b9638895317aca5985ee87ef2bdc1fb925a890f03240eb43b7876e1e6c3d08be0876f2d6c3ca8b5e870f00241d389c8867f310442242adaee63d9c7fb816b1f51002615680090ed61b3c0008347074e5d22156c0010672) (ReplayFast.packedGroup 6 0xc647374125824a54d41a44273826a09ca2bfc8772a6915ce25a99628ad35d04486441fb226107a153c5cf054d106e483841b0b61159606995968ac7172409bc5c51731002e09a813716e5001e00580068aaf002cb2f42258016089203fc00b00fd144e00585128aa7002c72e454d801636322a0c00b191914ee0058dba8a67002ccdf451d8016613212fc00b04bd146600589e68a1f002cc2742f180160bc2143c00b050d0cd600583348a1b002c327450b80161d02284c00b173d140e0059826837f002c0df450180165322079c00b01e513ee005984a89ef002cb2844dd8016623226dc00b0bbd12a600596ca85cb002c17240ed801603b2043c00b010d128e0058920891b002c284448980165142243c00b0dad11f6005876e88bb032cc70435b86b639ba228c37f12010a0614e8280887b1bec3808f4e886f0d741b28c1a879b2d9c0078b5083a30f340e8441f804600a421887f28837065cc2a42398472241a1ebc9491cdd0cfe19f83d6882b3c842e18f0a88130d9c305440787065c6a202c135026637f207bc74f01ed0ff60c0928887e70d941ae8b1287af3c3c2e18f2687a72ed42e08bc0879f384c1ac8c62870f23ccb35435b9b363c821a6c135132507260e498fa867f172441043199b062c8c6f443178a9a2d9211cc2390b61002612a80c700121ca45c58bec85ef1fb45db42e3885a653a15dc197030a4992159c5d12b050abe4458393115907ce0b981f319d22a0492642ad907e3b5cbea98d8847306140cc823922d50a9e2e88e8e853306146744295927a2d22133c267052a06440c28199229d0a561338a2f258a06348ba426784ce0a5446792bc852b05e40c1915884cf28bc99f4051885a50b4165805084a73dfc888421582623042103cce329a104460778a2881fb044407e4201b3ea13da0f9c1790dd907961618c6e80f7080c03d41d58b7215920e9c79f1d4105361b48b8e823b1c640f240b1b0d602c207ec17d01f903de3d1865e814710043c8407b861e2ba203bcacd09bd01d637584da809b0df44ce403586d2240a005c04d001600d409580752af9002e005807718c200d2005c075006a013400586cd0ed223e42bc82dd0bc6206203bc075009a00d407b8b0880eb00d430d804d8ec631e403b8035809a00d43a2814c806b5d2c03a873900ea013401a9007009a028cba44035ae76075410a81f30c4e002c31484232f7a1a7c390991d014600d43028e4c806b1b3c35e8267087a01ec32e8035148a309c0b390271ef6047420288c903a5028e00586290c4e1a7c05188f883ab002ccab4075809a1d8c63c8075029b002c3148627029a166c2cf81d480eb5d2c005891d0ec631e40269751305d01363b486270c561d5425780750c1a01320eac00b0c4e18a4bb541d3886e1222051d4e70d8a1da4cc9855b01ae028a026c8170099028e07b9858809b002c31486270d3e1d8c63c804d01465d2a07bc00b3295028e00586270c523b8c00586270c523b8203bc6cd0ed2600cc699564809b013432e40758d9a1da4bf040658a9e1142026c4d509ba3ef2005c81504a6002c026841f10266122026c2530fae1dac02682ed0d7a1b14129800b075e1f4c39f804d102a19741e186cf0ed6189c316961516120e7440481d3019e035449f8347052a2af433386b11b6218ca026c3a700170134156800b2d560a62026c6cd0ed201342bc88151f390136129881508a2262412988150016107c22887451dee1dacba480d900ca510c17798b5047a1fec07b985d0cba18a4315993500ea0ff42b181272ec6013408680350c4e1f4c4048393040217bc03b887d054d01d67ff81631f71002e12988150eba1da4314862b0566002c2288553055a0a6447d852f07e62704539400b8566094c40a8ad70016262c49780748017094c1598ad70c5218acc9a82bb102a5acc3eb82af11f6002c03ac80903a9002ebb18075009a19741e190590c42189c314892f200a3efc833904320c241bc7d08fd5088a081c0bd80a3001613ec5c88b9305ee18c45e242af84a60acc56b96b30c5218acc9a88150eba1da43b587551d8e0abc56e82e30b5a201c00985af1d390b8e8028fe91f7d0ace12988150ed61f5cba482b308a20a641768cb931690ace129881510120acc2f742bb8fa6094a159d44914e5094e12982bb05662ea215dc3ad04a50ace40a86270c52530cb0a86a284a734bc40a86cd0ed2094c2bc858a84a7094cba496ab05650a9e36286cf052627ec2f2845d07220a944ff816313c5094eba482b300fa23ec69788150eba1da404b806b04a614accce858a84a75d2415998b50cba01f404b80d713f601ac11e88fb022a01341538407006a1d743b587630c521d54ac8976305761f6cba58e5304a6548a15dc81331850ace40a8064855f3e1c7c5814b1f050a9e70b90028533389cbbd8fd902aa3ea2129c9d92f1907e602e80590945069607488c280ff203403f414d9e72601c69f4081972e02045a6412d80aa137a03fc05509be053409680550002182c1628399005a01fa096c14d00fa015400082e70f4a050c09f99130aea006c164885703f2139c35c812d034908ee987827d22ed08e6890816b20e507c60a196bd28bd070e1b28bb0829b1e6402ac3a700a903deba4986900c901de314862d18e207c4230997680eb01d47fa81131f8901d6088811d1f95)) (q (ReplayFast.packedGroup 6 0x6600c846a8a43006438740a180320282115c0190455107e00c841e855f006415744bf8032154a103c019040d017e00c805e838b00640e244b98032215a256c0190971127600c97ea8927006432c41bf803206fa241c019110108c600c8230888f00644354439803221a21f2c0192f650f2600c88648767006443041f9803220d20f8c01929bd06b600c882e829b006425f4073803220b202ec0191055016e00c882280b300643fb404b80321fca015c0190055012600c8072808f12a40f84035806a2a841d940359232498200ec01d27b6181c9eb401d8bfa17fa00cc0190926260a00dc8090001006621c801d00b2006404b801b0032272401a813e808b16a43104035808a011c4e48799067219b200ec615003a012401a8bd500b2006404b804b00b61874241405bb2b200d2025c019006a2f5400d8045008e016a024c03517aa012c02280470036006400e80490c72016e0a0861d088d01260258035003a011c290852700922a9c51f85c9152250cc2d28a74809300d400e85cf0b86296c55d94330b4a2a3200ec035003a07e201ac04b008e1484293801d00b60164022805d006a06ac25084472ace01240d683c9152a068c0a643c98b9a16e4531404980b2017400e80350942016c0d5804b008e148429383c903462a541f28a62806b148400e805900ba127430f805d003a016424e85510b2e0f9451c8019012e1484024801b008a011c1ce8215095a1b6c929914b24f242cc09f827d012626dc4c8895900691b6e290804b008a064cc1943e58a42012c00d8019008a011c9f683e509f203ec8db809f030e064c97a84ad027e0e244d745978aa2017400e8059093a012c02385210a4e006c00c8045147e297c54e83e508f646ec04f8187032626f497c956b071204fa2a8c04b008e1484293880f0359148602380450a42006402c8097150d148602c805b2ff106b60d68a710b9a2a9a268c19324a50f260258047269e49a49ac83c92a3d120e00d8019027e011402389f5039216c40af83392e4111660bf916c803b120c00e881708b1124e2d4895a8907168400e4479872603220a6c04b008a18e42b6804708f227dc3458a5e803b154400e9777029900764068b0f008a15446cb89cb13060e144098b010f2a1c244d3804b0092007424184d109262f3c2cb867715b62a8c3b086e70fc2251447b95ad13d20d9c2904483941e260c4d38059003251044e5805b009201140238aed090624b45378a57012641d4853818702f6065485b90c921e2559c2eb81aa8aa3204c4068551161d186637d8aae8b6b16dcc3d86188adf1b6c40d4551941e28c40078b00895b012c02393d3254213e49ed44938096012434684d08907120c4e5448b93422512241caed03b6283a23cd78b0096120c4b389730ade258c2da83df27d211e44ad4483af16012c02285bd091646dc8dd847f101a120c1ef8ae689170114025804707ca05ec0c983c9073a55aa241ca9d0ade2ac223ac6fd090511b629c960709ca3d1c2924145897a1f9c3d6814488d703bc511813e868717442e38f26841f1e54b79973883bf66045ed40118022205c0ef4011acde108ca55820f0f661c5cca1846b095a049c039801108da02a41a1401188d612b4093966f091661c43d987173286108ca55820f00e6124c008966d08ea1e2c28b448b8fa659ba235c4b53392162a0efd66f084652ac10787b30e2e650c2a781df0aa259b4245807308d611b4c0086c101520d0cb6187570ca51c3e173886b08f907e60fc8bd48e1b334c2c98ca6889f1c243f044278dfa109c23d844e8e1734446a546f78a4e14a425a9a252b7d1bb60c8818b252510ae5208aeb08551b5e857816d23951b3e38f88f4811b04f404646cd9142227c47f88cd1569104e2098662866304cc19846c585ee030235ed2a3030e46ba358d315231e05d496b46a9a58a4b9c0b091e28c8b57e4b4687b101d9145e32285172c351a8e2a480128d27178c009468786ce0b1448d468185920bb233dc40b02422092338c263111a22ac38543d581d257e2071c0e307aa0b5c41e43e587ca452a32fc6ff0cfe3964ce3465d83b2076ca558f5289fb18842e18b8889eb13f427a92b28c9f1ebc33a40e781ce2342324c0fb0b35191607695148c771eb4284463387165402318c6df3251189672486218c4a392c40786208c5b0764315c29b1c4118a63b9879532fd189e1c1946b2c9918963108625102e391a312cb7b1ac6101c4a0881f0c4a0c2468546259ac618946e38b7b07061e842d38e2d0c42101c4a085951c7e50cc70d881f128a21d451f83672c66208c64d81312d8259d4611836b1c8605a4aa8462596f6358c2038941282a11a2310cc971c811866a758c468c271eb43c384b508f910de4688506879f10dc1e745f782ba42fa28dc77f06ae6034160851a87771bac3f5429987760a645ee45f59cd6101a2efc9432cd108ae117822a8ba7174c8fd9121031e474a2e9c5d3226a05d48f145d3830605e488f434d997e0d346ff44158a4611b438b9934841b0834c674299853210521ddc29907762eca2e2d4810c250eee2e785c117790a662e485cf1de50306060893d12a22dd20f9c3bb028905ce0b9829903e516be6cf8f2328f237f22d6c4dd08ae540a296c21d0d961b54296983a8b471e1434786f32b91166e3cd967681ff19dc33f80fe8633) (q (ReplayFast.packedGroup 6 0x138e09a8133070635520fac2f920b6218c0fa44738c3a2eaa0e8c02903a1086610c81f0874748dc8e58195225906be9e49293032a467a0acd88902c605bc995415580ce603a0a9c15302aa05fc0c190af2892450a0aacb6b289244420a9d33f24c243440ca944922d903160479a2f195d00be01780c5249a0efca6196150e4a1edc0eb86cd23b6054ca2480d51f36127439a92df1662138c4c48dab02aa4bac23984f911be362c44c82ff12964b4c96696c3035e14ecc2d97d082ab03540eb86cd28921cd427189891b563e6c1d3880909fe2a6c2f7891512e211943ec4153805e476c39c83be818b1c941df81d70d9a0312017c73f130a1cfc39281d70d9a00bc062c1230a061e1cc01402fa9861edc0eb8741019e06accf28b090e6e043462c984110aa1d4401f802f212a43f4887803102aa102c6f683a321ea080c0658755157100be01f802f02b2054c0628ded246a487c1d1840b242e555c101875581f623723a8d1cb02a642ba3a0c1d70e8205641d384fe8e8322d4857473f83ae04cca2483bf2c2a530c06a83e502461cd4271873f153613fc6f88d5702aa03ec8e5473f874e0efa392c1d70e7e000402a87252c7a08043a081331be2355c07d929302aa472a3a0c73f00aa4b843a894490e811d4639f805500021c94100982f03ae032416e87511f36531417647518e7e0154970874182e242fa39fc1d70e7e1d0413396152986048c1f28c590ea21ce48ed4751831e44b43a2c15320f51b363f487e70d991d06a2489852c2a530c09197f72bf11cfe0b987350e7e1cdca248c588e7f476ca248739a17e05acb1a47378316472c0a99449215d1cd65a987278e4e063c0c591428e4f45640ca924c8e4b0004173982f096a041c2718725019e2c2427344e383ae041c27187250e4e1cd40bb818102c6447a39ac0c90a220d4c102844b0e631364c1c472789c60efa392c07f10311c8e301817703024552271d803089660bc79c800100aa138c3b08509875a0bb2271cce1020e00ec17384b503ae138c284847d0d9b24447f044e3820e33845ec803b2c2a0b1c2718ded12e20d74030865903d20ebc6d044e385ce12d4a619615093a139a236c16f23b5041e47c85e3305e12d4083826f03ae1ec4cdd990f0af25184249959f08da0e2c1ce8393122a116c307410789c6178c3668107101a37ca271c4e3020e203466c46cdb3da041e3d881070d9a202466e8e052bee1c3eb1980008d9b202436681070f6260bc25a8ccf2bee000426d8de68d9b041c3d885e32bee19641c599ba820f1c843d886cd10123374afb838d03ae04cc19585e30bce050c02a8da706ea4b844b884b12892041cccd88548d9b1b342f18e5706ba075c3b985951bde3654498942f108d1b361ae86dd03ae04cc3d895f70d9a20fc1b8880919063ce41618ab68d9b1ec4afb81d719ae395c37c87b12bee60bc3b9867f096a1b342348c828dfb0e2c25f4283a5260e6c93e40f7850603ec2e683df01ed1b9e25e970105e214aa36dc53727a91a1e3f282e70c8919e6262802a8b870e24b1987e906d2170a304c59d0c4911b625a846c8023176c00896fe897712ec166847c85030a74140809d101516ee23f879d0b7639a20f0c80f0b5219e40f086870db637d440686e70a6e1822373ce0f002612046fa8d5b27e21d440848d3d16e51b6e0f084e28d0f078433c85a90d0e138c6fa46878b722dca0f0c5a903c2203470741e183c216a4304c8091c2507860f086790b523af20f0c5e50bc61ff433c84810b5616a438e8df516e6378429b81e10346182233cc80f0b523812272d61b0216042439684e709ca009c037960883c31b7c47581e1170664a2339ce6b327d1966b5c8c928c6f151425a85d508d910e609e84388c433aac303c417033254ea198c2c10661168e59c800f166d14961aa95a28a2705549994453839205bc30743bfa9c23cea1bdc4a9118506b6182822b03590c1638b8d80860328b4385428b8bb6149203ac0751c7a181c407983880eb01d464c828b1c720c04b198ec4860335841458e390c422de4684838308a65ce2145ce3b102a61e203ac6211c7601d4684877f060a35841b1963080eb01d41808e390c4238ec36e828b0cee09bc1bd88e91b890dee17387ab06461f6c3f482c50d0e136cb618e510ce6144c1df43018c4238ec14586770d061dcc71983012c8630846b0838106ca58c2180c6211c76342418283630c510a2e6b0828b1b8a0dec13786210f420c0471d428b8cb201d4310872106ce0b146b087a1296a25144a188eb051630841b58e33310a18dc71c86871c7606e431086dd0f561e841c094b50416251414e88f7184262942d18e328cb318846848d61296a114e4a0881f061238ea03ace3508a638ec03a8d0906c638ec03a8d090efe38d431086dd0f3a1bec24b83058702358203ace350c4219e471980751b8a1bec1b58c21043e0a746b081db070251eca5a40758c4238ec36e8e350df60dec18280751a12308436d86770cf2196236dce3508a7114c6b04659ac8638ca310ce370c0e205cc1c46078b4238ea2ffd7b11d910fbea88884c8023176c1f780108a33102c20793ea824f019409385188bfb0e24b1985c3855601842cbd4490ce11586076810281171f9cc5097c7126612dc23e808b0031154e40a81d68aa30b9c545432f85860cba235c5610789) (ReplayFast.packedGroup 6 0x4dd49ce82412205158e5f180fb1b81084610896c889e707846e5446bad9e45b220ed9bb08d510662e2870287fb1784caa43f38f320e4cab7427d84fa1afa0cdc8a301f616e409981a303350f461fe925d22d2064c98f43cd883a614a1dbc6fb0ad21caa1a1c79f0b96186218bc5cf0b921dc2113c68907a210640358b18826f23344429a3331ae10e2025c04b06863a642b18eb080972f0409b8be2804b009400f84a90095020604085a9171102060de83b70916020411385a91f25089e2d481d710de0cdc37d87730dba50cc4eb8b770c4a58cc2e595331675020637d83b709161dcc36e8497291a0d4404085a90b4e0d8c1b28227062e2e0459d836b16290c5e2a88b3a844f2cf458b82c506d6270c5d1408189161dcc1f98227041e02041e68316844f1c8434187a3001e2db2040c3b70df652344a288eb0dba089c04081d687e70edc37d948d1282207c4a188cd128a23ac36e848b0ee6125c1f98677044e083c1e681d7062e0206a19808087e7122c36e83f32c86168c3b196b5120a14c41e684f316c90f3629a93f7066e0f32245cbdf0b522e12227c3850916113a2bfc38906d201822a7c3af0af5149e924816902e2496cc0890a889f30424085806d004e00940f4866e87af1bec36e980b0e161dfc5a7971512621d243d088e11b3a63d46bb43b9a7863d6a19bc5d5097a5bbc1578021066e03a42414337901e0abc31b80af2b72205c19b42af8baa518415785d5282262841dc861f0f6a205c2bf43b9827a1754c50801902760f2458342af8c6e02bc2ea83b906560abc40b861b08b63284a9d9449316a0da4229886e8773203c40b86370a9e02bc19bc3190b4e0f5a061c0cf304a030a0b6c17f1e9902be05786c129fd02beb7783372fb21c8cadc87210baa12f430d861d2822684c29485270dee1a24c6389c7077201d405784f902da491426a923c89f3446c26a9112877316947718b0d248605b488b43378e461754407941109f20cdc3c483b90c2f169477743b9901e39e219bd4110e461754c5087b509f2185c19b85a50b523b7c12c9449148621ba19bd4110e46175427c95b900ea0cdc2d38e74866f1754391941109f201d4c5087b529fe0ee4b7785310eee1fdc6af833700b22d2c2e883e92a763a9c33b98b5325a0c8219bc5d50e46504427c880f2b720cda3fbc5d50e46504427c8075101e62843da85312b721fdc18887f9066f1e2419b47f9861e1024a6747f78df601d43bb8f8507061e245c347b58baa12f4d098527307a187a040cf9308f60202391c7210baa5044b7783d508b622fca9a46e7930e18544e441e183c21962301c2e7331d13467808f6088471ed43734215842a1cd4268915e82eb180c39192df02ea465a210c4230842187a32bc8310fee195c39493bf02fa4a423fbd27b02fa4e5a0bbc18102ee454a368c6d10fee06640c291668fef464c0c0931a87fb29840bd83fc8fe754d445d87688fc30e0c1be8d508fb3148c78d86388f734bcc976872925ad09f661892cf04fa454a2fbc6c72af1089611282ec8a0314042fb91028a0305c474143219b5e16a46b3416182c20722043c7e908ae034c2808086863f0c8418f80488f6b38048c48275232507460e883c08a3b035428e47a39ad21a0c5ab441f89b6107c2904727817a080c393479d8e422752398c6010e611c9e13c974687b31c9c0cb8199032244da0f9c1f307b11e6eb9480788d7f30c496b4671851e5dd4148420d80d20832134c22904d21afc33845c18816053a2bdc22d0af60e741a5457bafb206ca27ec06900f106d6179943f0f56136a0d9c1b3102a06d2257c5c109fa395214ccca1053106ceb7d822d335a06cc2bd839d2d2657ac40c80570eb21db43a084af2ac906ce0d983b10d530dc43b441b3845a5bec13181b307320d1a180c3011a8115ee446838b0af506d60da88f8839363ec4fc911d02fe07222bdd9252bd506d62bd813b285a628401581b52e51174e647933c8a275ca401042b985720ebc1d2807682971aa42e9814b0a25181601a86051549007600e933d2e1a4cfa1e9c33f07a62f8a2e0c6250b9e17045be4795a6b64d44051926a8e9b1d3494f4791a0f642bc0bd90d08f1316a42d380748f0b0ecc26d477d810600623b8cbaf008a0cfa3b7c605304105360a6852a8cdf19d4c45866e889b11345d3402f807600ba3b5cf1f0b4e17fa043c0b30e22021a29fc7690a7e0fd2373d393275609dc8d642fd89860f020e9c2fd03a6263c6c941138fce1b9a071c11301c51da675587988a671e942994645ac7a1fe221cc77913a50c1602c8438805300a4182455f8fca191228cc4010a3112ee3f484ba844b1d9c11240f3803e03ca2aec55d0abe01223b1cb5d166e0d5c5a4475d92ae1d741b18c7c8ebb321c1b189568eab1d541ae8c368eab302c1b28d5a8e6f0f5439b475186fe0dd432c40c190b60302181c30307060dd4682430396720ddc5a342f986060be490982ff23950be617d82f923851d06af5942b2e46006239fc38506fe36fa39cd81115351cde1a482cd2bf10b4e16989128e4b06bc1d1816b222241ec0ca90ae8d031a04afc4273977e09cc0998dfa8ddb1b1427f46cd9b7a0d746ac45458a8a4a6497381892791151637692e1032e492a285c19703324502202c10302121304075850a8017101400544f98a8a1bda005c00b1781))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc67c82f500ea1e2c257813712860c1a257ccf906c63752183c1db1bae618c5b042f58b32375210dc2f51b9e370c0ed8dd71baa0c1c1b28363182633e417384af1ba2086c6e58503128a23dc47f85a700ea0e046e6877b2d7e3b6c1e189170c49086e6ea86dd03b6375c10d991b0b750e06af896431c8a1962183c1db1bae370c2908dcb1baa16546e483370c4a172ca4b894311a654440ed8dd70f42370c17a8dcf070237442908dcb1baa16546e483370c4a0f7c45e8b61070603ec28385050e9e0c1c40887bb1ba514862d08dd487030e0449893ff0a050e066ea86dd0b421fac6e58773102a374a17acdd5070212bc6e882f503b6375c6ea86dd0f42140c4a0881f0612169c67c807505ce147c3f585952aa21dcc6e48dcd1ba61a3c3d585590805147e6ea8941103e0c2467c83650992304caf88dcc8a07076c6eb840716c113266ea836319f20d4436e8789099215446e944f3902e372a275c78b026d0e061c084e59ba613266ea881505e90e0632c84af1ba2370c0ed8dd71baa0e0431487b70f4205740b496c1010112be6ea8433902e0bd62d08dca83b70bd421940f783b61c1407b42f59baa0bd424cc5871b910bd66ea84af099220246e982f50c4a14dc5b085f31aa203ec27584e5101a258424c92aa89d70bd40098994899320246e982f50c4a14dc5b085b90be617942168d5101f6132454794b903464ac416e868a89933754257c59900e90bd64078dd505ea37242c38dca85eb20346e882f5304510ce4078dca880703943ed42f585ea203cc178cf105eb203c390842d0d920bd4219865903c2370c3c78402886713242168433095e370a264c721085a376c0838402895f10b4219859d1bc110ce216843304de02d43908dad12c2100c04f85bd0bc646ea201c4031be218246fa4403802636b42168961080613cc0f08b611012374c29b8d5109ca03ec95544039b5a10b44b082f5085a10cc13780b50b9a027c8dd85771006456c31e885d2d1a45c214bc8170b52383a045c61b080650c414b87cf0f8e022c47c44598ac63c3a222c05b31ee3092214c4af07a5100e30d8b08832b065422c43ff846657921fed0b30326420a1f6c40902850f9e70782c31b7108de31e88450e5208dc1f39161031229fa1f3c193031a495211bc8450c7a1ca435e87b8840f1f9c33c852081cb0e84072405d80ba08dc103834f086210cc1a2c2cd005503963f387d10fae0eb44048815064e140c072811387fa0712072c7e70fa20eb43e4837b0fae1f443e4881307320eb41d58809102a100c2f784bd022618ec192972933ce5c8c02d834510ce0fb40158c9528060f9c7b781592892198c33880e507fe075a201c327102a20241d687e70f921f443eb85032d4e07121bdc4df06f61e621fdd295278a064c8d043e787ce044a1f4c40d081e100a0bcc179030a064495d4179a65605e497043d784ce512421742db974a16f42df8d7a812b13ac04a4205a3961b5c0b794492526450c9508183074e49820b3c267118608e207cc5d5037a176c0b380f90b565acc373416781f2184430a85db0baa081416d833302ce284216dc16902a2147c1f480c8840b081428f8fab01910816102914f257e31ec960420589be055c1c9820481f3176c2ea8a110baa185430883d70c1a03e42ca85a70bfe5274b0640f98bba175416d8f270c2a050c07c88152c660e247918d2d0852367a16dc5d50c2a18441eb814301f2163c2c988152c660e2416d83fb1dd6348c6be842987060c440ac83a11d690fee2ea949d0c1a58321ebc51f174203a409482592d0a11142b440f98baa03e438685d501f2165464e4167813a18fc2228c731c0655c207cc5db0baa16ac0b383710d06598c4a3884f01f20f5c2ed84292d6603e42ea861502ce0fec8a7815d072645aa214c1671eca03e42d585d50bb6059c3419663128e213c1b883d782620fec0ce40f982ce0dc430a85d501f23d943b4814281f305442d585d50bb6059c3419663128e213c1b883d701f206841fdc09f14210f5e2ea816302d2176cb5983d702a20fa61c983fa87af57fc5d08d8885b7177473c416782ce0e9430a85dd02b20dfc1c28d6f1b81059e30a85db0baa16ac0b382db02860efcc6d86e704f25acc19942db85b614fc5d083bf31b609e4199c5a302c63d8a16dd6b32b3e27220b3c5ab0d06598c4a28875070a18542ed85d5102a205c0b384c90b4e163c51e876b2cea31342d7836902b1059e40b88150bb6185434183850d1216acb318941103e50542ea81670b2a0ccc2ff82db0b8a0fa41eb835102b10f5e06481311ae60d9c1eb8c491cdd0fa6b5983f285b7050c6fc8dfb019218a4b599a2e82cf1a0c1c286150bb6175416d814300164af406481672d6642fa16dc817102a16acb318947109e2504a528945118a0e142ed85d50be60fa42ff8a3d1dd62a1416d8ee687d3205c40a85ab2cc6251c4278941294a251446283850bb617542f985c50d7e268c6268c3518be318c16dc135013e10a416d961f05420a7c39481a10ae2028c3a183e88d7f175414e83c68d1351bc21a46838bba17543418e811e4d1a0e2ea85dd0b2a398a2e2cd152cc1168e8908151223d15a65d08416848b3b0c0b181672139090e60785a9181909061208f3d0b723c3a120c5bf0b9e3bfa11fc241048643d411f90e28487091412193648483) (ReplayFast.packedGroup 6 0x122c2ca8385189650cc6199405013e17444a288c5084e30b20aac0410b4e318a050d2ff24da05ec8bd4041814201042458155053a1cfc0bc81fb0e7e087c37f829d0dc20d946de8f5d296a189c4a28eaf10ea23ac2288f1904fe1cbc7a9809d0cba11dc38b852305d60cfc2388f23084a238a0fdc39107260e741cd931306761fccc7641798142122c0aa873f053a010411e8179074e0e947b496830da105e6050848b02aa1cfc14e8041047a07ec0bc821f0dfe0a74370823d06ca0f3c1af8dbd0e1652d431395db128a3abc43a88eb28fe14b20fdc0a1065d05e69ce8285075e02fc0bc415589160284062cced19d617d464240bfa73a0314c2b910280830284390804101f22062020c7210916055405082eb062a0a740208f5d1b7e0d941bf80fb10320a0c30a94b909bd0106050872109160bac18a821f053a05542d5823d0dc22744b1c8d8f089e251410593fd0c3221b443a840d008207ec1248f1904960ebc4d28109075602fc40c860d073617cc2e9811f090a16942a1424b843e1bfc14e82eb0e42122c11e88190c2a0ef4047824b06ca0d7c6de870b01f60804140852682ab16ac050823d06a2015407c848b05d60e9418a829d02aa18541c989d12c7225147b4886d1d490c56676867319d5055607c861507260c541fa98db02aa59e218acf5d086a169c2ca96831dda3c9418a94332b3d0cbe7328f5c850b4eac1d293c881430284195880f1e7208f4390832f0f5e0d642d08284865f02844078f3906b21684050832b07d2087c14e86e1047a1c846de828506e62aa419740a187d20ffc4078f390142100c7668147330e54640008ce1097e131c26d44039e7210cc14e86e108ea243443885a11b7a591c24540a19e723b34bea87b10142122c3858f390866087c14e86e108ea027c487890d103e21c4a0c84031e3110ce2d08eae88070dfc6de430f901e0c3a1f4c80f07d23ce21ffc38b0736203c1ce83931e72122c1f4829d0806384c1b283fe88070a74245835907ff068c98943e98b4233aa1ddc5e514ba30ea1dbc1471c110e3e0a394b68703051cb2d430f8b423ce2175c0451e19086e40781d6841f0efcc6a876883b756c4c0a95ae802b00541f4851927e505de3588177256e1ac40bb818d22cd03de07b8f088387139cab240f79ad22f6c6738ead01ee3d3a0a3c80f038614c40a38539305d070e3d481471e72076c3d787b10f261d840eb838b05ea070c7998da718a6083c1b38d35101a0c443bc8f37317a23bc370867f0df25ba40ec862b19b9083e6d38f332bb20d1cb15821b19b9070e3b082f50386090c3d781471b461ea479c87730f26257449b88cd0f7a19fc6d241c38f52051c79c87730ec20bd43d781c31256249447f881f041e58cc406895d189e3144ce38bee841f3ce43b989bf1bde0eec4068c5083871ea40a38f390ee61d8417a838b0f5e1ec43c989050f821ef418781c30cfe083c4068d32841f1ea40a38f390f261ef448287b10f5e0e2c3b082f50ee61f0418781c3070219fcb198367101a080417596e5041e31420e1cd31189e58cc1b3820105d6070a1c0c7a9028e3ce433f880d1cb5051e0a38b050f52076c1db83810b720e3c0d18055074e4d621dbc14703b61ea429b85a11b790e3e0ed85b90ec20e3c3d887fd0ffe4f6c1a4962b256205f40c993592e3e46f21c0c7b10026051c4784307812635b20a3c38b0f5e1ea43d8875f0ea61ff440683072972015c47c83050af25ca43608dad074e0f1420e83a1106e1ae40a396e70c090c1e1c587fd29a223e210dcd3b24e5076e3d8876103b6086c4078c4305eb0e2cb3042df87fe567c1a7421b901e1d8410d838f2c6608cc38e838b03b61ebc3d487b11dfe362c79c8efb1a4a1dcc188880d1dfa0e94a9e98bc8437076c3d787a90f62203c6c58f391df6331c0eb837f126a203477e420f86ca024c74d41db8b421ea43d887611e1a0e2cb308c4503b634a43bc8ea3041e2034784420f8f5e1ec47838d910f523c343c9867f0df21b84c7898bd2dd218b466541db8f621d841c59661188a1ebc7838d910f523c34b198ccb101a23bc78441b98cee100a07fcd511baa083c6e58599043637540ed8dd70f4203fc6e6877b0372083c6e585871b921bec37182f51b9e6724312987b09920b7a17ac075043637540ed8dd701fe37340dc820f1b96161c6e4842d0e421954a0886250b6a251447597d30ade2d84098876e841f375410d85951b9250cc3c441b99baa10cc6e840ff89ca083c07f8dd11baa304c37581db1bae0bd432c81b903b6375c37d8dd50ee61e84a46851f092d0bd60ed8dd70df6375437587730f422a0a07fcdd5041e304c37581db1bae1dcc3d080ff0d1a373c3808b6107061fba07fcdd5102e372c24c8b610436076c6eb8383282218946ea820f18260d9410d87111baa083c60986eb01fe0b9c0ed8dd70ee61e841dd8497127224c4359886d27fe221c3fa848f0b6e372a107c0ff2c8619dc17a81db1bae37543b9821b08821e8450c8a1d070257c46e786590d1a374436e820f099e0edc105829f0242180422e40ff83b6375c6ea87730f4233e407f8dd10dba1bec17a8363092d0bd60ed8dd703731f845b040ff89e633e418881db1bae375410d87a10be60bd46099419107224dc44288cd087268cc48286a1037219dc29b80752ffe189407f8dd085eb)) (q (ReplayFast.packedGroup 6 0x1e9cb328941282a0e0cc3e8e0f06d2016a08ec2230f563c246a382311dce1c6408e83c70946092cc7189ad0cee3d14b648255115256b462f822905560a44149839333d509562e785de8497351c15f83830b9e0764a7295110bbd08c615f83830b9e1f7c07d87a7094e1e0cb1f81a11e9e339c742823103b25394444951130de250c3578cbc84631eac3d389ad0cea3d141ed8623086d088e1c18f090b9e39bc1118d470c9254444a1808c8447088c73796332785088e7848e6f19ce4f0c1c185cf0f4e59944a195110c92351c07d88d32c92088677383c706ce016a0d0c2bf0b9e1f7c07d87a72cca250ca8888d3051a1b942838f4512f23d3a09cc1a30271016e0d0813100b506862e787a72cca251c4278709070603ecc1581a10346027c79b94331d5908760b4815d30410796404870e8273205479b40e79ad20b0c5ed832b1e1214dc07383b91e3e04cc16180fb0f4e04e428283db03ca339c11183e3013a027c31c8eac83cb0f6c1ba871d03ca317c110895f07c6227c04e95110c7253dc75681d907be193c7a741e586ea03ec258862f013a07640d083ef29ed04e62dc837501f6234446b941510a2223ca5e81e512be0684a7b8ce7043a317c04e81d905562c0a073c3750b7212ac321813901cd084e737880f1e6e0e341c58db919ce383c4a48bdb096e2274c878eac8417084c10591a303024f22109d32b22d6066499940738f62201436586bb2faa203c3f288090f3208c4039857308260f140834073896a01cc2a583b104ca0b9410942319012203c1188a512faa62b4c17841d0b15074612a81d1060108c640782312faa1e64c17824b32c6104c1e2424b8eda130425e95eb324501ce2a5854700e508d60a395a884630f5c10d42258e361f6210fd5e31d12156c0d9420b830a66e2100c409072105ee8cd928b02f64c8a0f1c0750c4a129c6b68e79117218920e8c60f233a0b540e441b7901e041a06fcd7101bd05f6578925a80bf017cc0d841e82935e142d840c181820a540a44155a5324f240be93328257033cafc8105803e02b2053d4b90e5a3b72046cf492cf639ba045c6c30d76078a014c61b05ba022cbe8839d014e186cb48808d0116179401482dd0f0e277cb0d812b03560354067957d075e0eb43e387d3074e128c7288adf004212a44fe820b059e28143aa8154814f186cb48808d05ba04ac0d580cf2c2a0ebc1ce842d0f8e1f4c251899b036e1c5cca381e907d6029cb9a80190461023630d82dd1312022a014c08b0c360b744c4861b2c2a0b74b48808b2c3604ac0d580a9019e035401481ef075a10241d7842d0bca12dc0468465040204f41ce87c7074e128c3cd801903a2082c121823f020a1d74604420b85f205bc5d842018c362b7a046c61b2d22022c21682dd0f0e04ac0d580a9019e0354014957d13fa11ba014c7870f5600a425d88090bd610b425182cb011a00aa0efd1d102d64a620dcc6171cf1069e1598eb082931b1456240bb860e090a05cc0bb30ba02e209bc60b072e58f2054c2b101521b3a04cc147100a20246708000812708040eb85f3041626044be8be3176a56143cf8b870dbe11ec04c8b450aa6122c3bc8e0d068625144a188c1118a23ac46681490cfa0f745e885931782024c29887c1034e1834b1640938f1657441e1843f02e2024c58d86f3026e2d7204ccbe305ce02642ac847b0b26525cc3b8bc1128a2f5c47587ab037218c204cc47b0dbe2f8c390848b1c1a0d0c4a288eb0c6219f404c867717a2590cb1981de8403075c1008817172a2e643f6820b8aa60202100c80f1735077604194ba8247048c112415582aa50843b382e70ec20e741bd4155a8421d9c173851705920b1c19182e90fa607741d78b092c2a080406787bf0c8e0554147849b09c208d4b95802a84030ebc5849615019e593cb9a815483bb50843b0876703970b9c1bd4179870666520aad6c3176204162688c830b42321a062c44104de668c082959f2d160d82057c1dd12820d5c3a594f128250106020848b018a05e4100837f015e0554b8d8941103e0c24016870a82ab082c73280ae82a349940b49294805b1024162802c815f05540bc8041049663dc09882d10402122c062837f04163d74b8d8947109e250c46995110f422bfc57d82a1053e1bfc14d821f015e09fc07c815105d61d3c07d982b0a0e22e40d0840104ee072c185427f86d206ccbc282488497080424580c506fe082c7ae971b128e213c4a19511008205e41b4829b0e160afc2aa821f02a206ccbc280af0493052c3f98452815f17242e78f23015e0baa0a8c37f0b5603e417580fb29ca09dc0d08151033d087e1b486150af5082e24580c504020dfc0bc80410536051c1058369101e57bc1c58f39000215eca8c81a3267e16f4757420b82f20104af7817904020314020880f0e160d8c245837f05363ce400081a306d215ec1c5932a840335ac6de4179818a122c02081790e8e0e44100820b1b7a1f2c6df420b8266088c37f849f065d08062458e131c2a3564b8d85a70b2a25044a38deb1bf6207c42783090e160db41058f390c6e50cc1758201054e377c07d809f252605740d0420b8e421ad20bcc30f02f107ee1bf80fb0b726574a724179901e055679c859f1ce90316675848b061e0312020c1551e7201042d08c6282ab203c0208c650082055461f8bf118c6) (q (ReplayFast.packedGroup 6 0x4ecb948059027a00ac261863301be029441f8147100a1b2c1a382110d3e50ec35d800f041602cc057845b03a102ce63689be815f068c00e823b06fe071a052c0091012203c1d580230001026600483a50756008c404838b101e000411a407180120e941c5880f028e1fa403882cd33ce0d2460b858a80e300241d283ab004609bc04c896509a60bd43ac86f3071650ac116807100de5ca440487e90c6604f402c87410912031c1e587152fb6271c057409980120e941c588090756008c04c972909a604f402c802b014a522c4008056814b0e2c00483a52e52016440483ab04de008c40781470fd22694c3680b3068e1d6406386bb0149031e24386530c9a1c54144821881671b2c052c00110090266b94942b06920d2c322986d0eb21b0ca48864c80470e2c0a383b719c21e141f640098012031c40780092c2a008c1c583a72e52029413781472a32201411a968b03d6604426880f702d62bba011c3a70716203ca1597d92c2a04e2004c38b001e0294407826f028e002404c9519100a1b2c05980f1068e0d3c16f8f9f01d220fc137810b0206041c036806713aa07bcc078023003903c60a3883f2a321fa43ac99f50a2e101466889d5078a60ba059c2f506d201cccfa40998012203c3f4804d07620bc43ac8124809b202402a4009843609bc00780a51012010404c80c9053a203c0a3804d2a320edc059800907420f44121837f06222dac60085bd17f100260a383b7107e5464404800f07620ca469395ab09420022059c80906d2087a026c809101e051c059804d0f0a0002059c8092bde0002026c8090b0601340004099901e09bc0a380b31002026440481472b3e1794b4280f109b60002059c1732a32567a052c80f04de051c10d80b3014a200c063843507ee567c2f2968501e2136c00d40c7901e0e9c1d688090c160002052c0b30436203c1378147001e031ca6183a72c2a0e2c1db98312e5215ecb45847303d228ac26889bf08fe0292063c0b3043609bc0a384cd018e52dcacf40b3843609bc082819f071602ca0d0c7cf0a2d02ce05986d0833f200c10d8105101e09bc19680b302ee52e4a9a97d5020e27544f7419d9ef20e540c08ae4820b0e9c1c5873681670414bea82df01661d640338404820b042408580670209066e13a81f4832b085c1064139abc61e6a07bc9e304e1030636280c081cf065c0ca40258fce009205ac7ed062d02be21882fc813b178c156402386e2382a007c00f0b2a008a007c00f016901360a386fc801f003c0268139101e0d6a026c0230272003c19580f71de639bc3b98d69101e3c845de82992cd2250440f821d015d003e0119809101e008cb87802301ee16a43128023027239bc3b9800f065632846b496691282207c2d4895d128e213c4a195110706066ca1987e701f619247128c2b1a1e01341b484451946027cc9b400f827235a44078b6f194a39bc073800f0139039e6b48023027239bc3b980e6833704e4d06819b033a203c18c419db41a17fc1958ca1033603dc75d8023027239bc3b98d69101e2e9c77480fb070659a44a189412a22207c2cd895d1a4230f4b19836b31ee3b4476c81312aa205a4226419bb41a68a209cc815016904760cd846881ef03dc01185a91c9d03de19b80b481cf384416180231ce6384437487e2816b008c2d08ddc815f008c73b87ea813b0a5c07f4051859a1eb425e85e10d5a50b4433805080b70df4057404d86d217f2011c3c70046016c0268bdb004616fc2de8f5b01ce3ab2026c023013a1754026409d816a3d6c5ed8023097a03dc75687071ad20cdc3d08383286a3cdc4a28943118a544408e85810daa1b246d68e7109664be4abd962727ae02740c38ce707360e2414983e70619047605a8f5b01ee3ab43838bdb1ad250d44a09415070604c408e8e0f2786587473780230f5a12f4b0c849329c5047608e8ce7026202d47ad80f71d5a1c1c5ed8d69286a251c4278023066e3cdc1c181a3033a0274b19857f0712584c9e483a7267d04760988023066e3cdc05a8f5b1ad21e8407b8ead17b6068cb6040f7a822008a05ac023016a039ebea8809042502d605a8e0f1ad2008c19b8f370f62178cafb8ce717b6227475640b597b6008c3d885e32bee339c6b4837f071618cc76b94bf1d59016e19b8f36804736e40118bda809b366479b40239e1201347ad880f1e6e16e40118e0f01ce132a011c04d1eb6203c01181e50701008e0268f5b004603dc0a3880f1e6e0e2ccc382e08047339c1bf804d1eb6203c79b8f0901f6008c02d85e505c1016e78480fb009a3d6c673837f071e008e38a8ce7028e3c244078f370b723ab427c809f00b6452c05a8775004619ba02dc8030bd2450cacf805c809b013440a8222809b013408e8f090b9e1e9c02d8ce72cca250c4698f3703aa088208ecf090b9e1e9c02d8ce72cca2504a0a83831c1e0f9c09994bc80b701341118f092c66383c1f3813302720e0ca0f982b10961accc4d404d84460e0c78485cf1a8e0afc02d8f4f087a23644a189472a22213ca7286e503b2339c40a811d009a383a08ecf370706173c07d83890346507c0cf8131013a532c1d2828e80b73c241118d4704623b9c15f83830b9e03ec3d3811d19ce59940d089451286251c255886d2a22213c78f94e5102a3cdc0d1805b033e07ec62f961304f6642c738405b8b9e) (ReplayFast.packedGroup 6 0x68c0af8281007633741bc8790803b04e4063800101be0e4c12a836f01ee0014c898131012603a4ca2853304560864092845b0d8a007401d8bc28137181cab7404d809a00cc60a404d88d6094a006c80f0099001e00288c301c20dbc130986904b60944a2481a5011e08f40a1809307420e4c087843507a2080c04d85ab000e20045128aab014245b489c916305f60b5c0ff819b0c82224444999770e32210400681010b4e136468d84191a8502860498005034a51241c9836f047a023c12d83a107a2026c5128aab04c2050c1288007100261a421a80bd01fa014c050892924c2533c07140fd817a080c049819304f2495c53282a5060621ec44a81fe8137024c0a981c9006632dc16b8c15030203f48a5403381ce06140cc9138800b024c002809b023600cc1c9944904cd046e093861101365124093803306de08f412b825b000a024c0c38177077e0e843068175022e0d4c1998181023606aa0c3c3930065049e01980551012049c79f85ea824f16ac0198055101204e404d836f04c21f9c09382210a1e117cc1b4127800a024c019839301361f9ca2482850272202408c80c9024e061a0d5c03d031a1c9c20592c0830f0d4c300863e8233024c140803b1a6a0cc479e409b800a272201fcf3d0b663c9a019c4df000b0e740028285074e00fc97380932792063401991a2807f0a14049803f031e06641ce92e0807f0a1401f91572892056a01fc285012606441ce919f289237b2019d4491a31001630a828501265854a618001000a0e9c09c839d101200cc118887308c21bb2019c285074e056c1428001074e0eb40028139046e20241ce87b7298658541d7809301aa51241f2864b021a3cc447688af030e13fc5988f5f0816080c320875105ee565455c80331616146c5194005874e530cb0a83af050a024c10d800501ba08c44398461073a65dc27f809b0f1a064c0c49156800b0e741428001043608dc3db83af075a024c00280cf0356192c0868c8b28923cac6448ded08161e3401f892705f6565477c4005850a000410d82370f6e0ebc1d68093051e00140d5864b021a3cc447688af16623d7c08c80610135061e94392dd030e465208cc40b04de09a464489270412080c33d828d259500161d7828f0bee0eb41428001043608dc13787b700ce02dc06a8269041200143e287cd1e2e3cac77c8c89124e4b2c2058fa502321584798867b051b5d1c44c894b2d4900161428004846f0ebc049802916121444067839d0fa608da144c5ed01f217c2142c285051224542cf82828513203c0d483af0cce0d4430a8289051a36ac2be428d915615f2144caf501260a2414985c905190a4e1498e5f1a590a4e1b183551bf90a360b791e28513024c099813500160d8c67e428586a2137a141c0ff06ba0d5468942818076381202dcad301263eac133403b8076202402d415581264b9ca5c815480b760bc79c80af0002016c01d8107122a1f740498281107e037c6f78937126250bc4238cf31b16368c16084f085030dc46868133058214943f1889f0db21ba447384eb1ac9016e2d480fe8077245414082830efe024c14282c100b600ec3f186e91cc10a160498e070efe03fc37494891aad0a0e0498cff2ba634da140c59501260a040838285050634aa142c281020e16541428df71e2a1aac6ca42858502041c04982838b52504470f85d11cc10a0604985a90b4e60e447c85ab1266189421685cd1c3d06e63c481b8834f024c19b81a7050216a47154281866e024c2e786250b52069a10dc1390001078624685ea837b078407f4093837a0a042a9821b0aaa0cdc049886e8503031c0eb427f801e07ba049d433012509ee2d38bfa81031c8404040458e420112004c72100110236390808c80e71c8403940878e420f32007c087001d09d63908ac884e31c842094265a9ae003a12ac2b9001d092eb25800e847716b4007407f80fe003a11ac7210cc908c63908baa84531c8474642238e7a003a110c7211b59087e6cb800e843b1c846644219914a003a10bc541001d084ec49800e84231c84ccd40b18e4202c2106c721315907ee29e800e83eb1c8414441ef8626003a0dfc1bf001d07aeba6800e83cb137400741d5b0b2003a0e8c7212b81071e485800e833f540c00741738e421a9a0b5c699001d051e34b800e8273204c00741258e66003a085c713001d0416388800e81ef1bc400740f18dde003a06fc80d001d031e40b800e81671c8437a40af8ee61dfc3854099901a0022040c009103101160078081008a026459985bf19b902665f4893127fe02640eb8407190502662df859d1649011600780450102026419b8b2b19a62fa449893ff080e320204cc5c9166616445924081808a00246778b3501020cdc66a85911951020666f85b30b7a3354a088cb4808b00240228b35199a16e466f8cef102a0202022c0990b9e011466540999666154c040c009010215b42c884288103003c00480990102173c02240998012335459a8ccd0b72169c2e68cdf198a50cc65a4009871602cc0a388050d9202bc407800909d20262059c8090716203c0a3800119c2011e3f4805500020b9c3c280468037203c00d40af8702203c0f240a585960d1204cc80f00e3330c65d4059b02263541e240238546042a004c21b101e00241d2838b10120ebc1d5802300e209bc04c80d109a6)))) (q (q (ReplayFast.packedGroup 6 0x9c04685ab0a9d00b604785c3012650ac04c8027011a16ac0168e89076256cc12a820b008a03a41bf80e081d350ac04685ab004e024c2e1802d1d1256cc07387f30409023e2e180932856009c04685ab005a08b469383ab03b60eb4ad981b30066023a051c3d5302a57e2046c02d021a000407c80e90126009c2e1839b056e0ebca51962b01460232070c09301c21d741b18dc0821b03a404980270b860e6c1d78149041605a454940e9805a009c07480010af606cca2480010126052c56c81018126068cc1780fd02c2183a07ed53513ba2e82074c027012603a42bd81b32892052c03e8057049202941b8966081d3031c01680f9021a52e408080270c2a184430687991a3e170c049802701961e6411e81111442045c071c0e301960454074803102de45ac998932f0b824c1a074c3b106e2032c08a80e91436470450f91f911fa03f4205814f05fe26aa08bd6c3153e08d422a948b04390446020872902f61eec772410d804e185426f4101a89204047b2942a8203170c01380832b3e04042eb9894820b18340974101805a512427e80ac81fb032c13b91e902d24842074d12b02d24482071c16302d23622070c95719ee0dfc63b40dda2e64c3413b931881975f2c0b4816f23d5009e1b6802681830f8460a40bd8c060012013c3690009000e002825506da03dcaee823d0126530cb0a81e9004e3e6cbc283e5093a1a0417482ed021a299c1278767059206fc46180bd01be0e74060863d16621cd44228f730196102c2f782030552548c277887b0062000c42191cb05f2040205ec1250a1d009e002825506da03dcaee961503d2530c109888d0da608bc2ab802701ba21cc18f81390972644c06f80930722030427f8da12dae2f9a013c0f7000a0db412a888d04261b4c2ab81c7039a08bcb0a94c3012657740ea80df02720eb41ce80c10d4a1a0425c82ed0e4a009c3b0889b035a17ba046cd73001b161404640078126001c59685d10b9e172465682af1955001e65a85cd0b7a171c6668cdf066e3352002c007073a001c1d38007000a050c00686150002014ec01803d9b0a112c014400d800e0ebc00287a5001a199c029803d0143165cb8f4053800e0014010814317a603a425e8482807b00343338007075e0014c8980210286024c01e8cfb32ee31ac0299615122a01cc57a85bf03d2108a039c83f2faa0892029c007075e0034333803d19f665dc0028093101e07f4bec8724807b0034049803d0b7a174448a880f15e900f60068093007a05bc1d1403d801a006c0b791d08037024c0c9816f22690036003800501260034c12801b007706bc28592990326468a00dc00507aa001a006c007000a0f540028007075e050c21680930af25404262990d027e06bc0448c190d89001e029803b000e0014c8981430126006c01e8667001a203c039883f122a068c05082ab01a231ac1128c0319f5003600280070076006c01e866700a6050c05e83b101ca00342aa857902b2507436086c90a2a07f205ec005000e00ec00d803d0cce0aac06881fd0126059c11c80e9011f023c0a9401b8076006c0508007012601dc0ac82ab0d890286002803b000e024c1d88f6f034a512405080a382d205bc555405380de001402981050216567c06f803b000e024c01e8af519f613b4635405380de014a050c0930f3205640d29449144a0236b89925e80a7037c01d8007000a1e94049803d0cce2bd407b84fb2b0e031c48a81a30b7e4cfc2d89449182900f6049820b328a512420d403b800e1e640028143007615dc1cd800700421e9404988c3034a512401e880300de014c12f853b1e260132029c005118603bc3d29449034a01f40a18575000e00840498053009a15342b5809706f619840fa40538c22117c06c80010bde09c41068410807b00ec037880307320e6c1b8803d00a501be09c80c70001014e00288c3289206941cd800701265aac026ca2114da09b44e78729149d00f60038005118603bc3d29449034a050c2bb85750b56644c049854d000217cc063941d29fe1844306988b123e00f4136869b1f4a01340b18d88809b47bc998932d24be1364051403d8cee2bd467d808d128a23ac31882828077001c002809300760694a24801d803a183a01dc0070f3100760b781c8801b1e943ab875f06f5001e1c9800d000e00140218092801b00ec1d2801d000e0dbc11e8351000a050c3d280930b5615d400083f507260034ab7804d048a0e8408c8eb3022e068c135803d0f2e04442a6403d8e52103c12c985d082e00f4393404d8f4a024cbda87c70cda64343e784a88077001c002803b0c22024c0268393013501360a1990d08ae60a201dc0050286644c1b78007003a00ec049860d0726010eab7953b0136065c0c2994515f100ee11e87a50126187c7b78eb307e6091412c83a5072620542ba857701f2175c08b840b07ea1ca43cb988b0252010c01d96790cda567cacb81f5043a1c645fa86b6807701bc0338cdb2b2e2bf43938416803b007409c80c70002037c1c983a104aa001c1b7823d000a00840a18093021e00ec041804d2b3e02b454b80c1042e10b412580b704a6054c12682230cd605b497f892900a61a54984404d800a0e4c12a836f01ee001c01087a512fe042c0f5823b03aa129417981ef308d00ee00e8139018e00041c9800706de024c0cf804d0392) (q (ReplayFast.packedGroup 6 0x170c1d395d929960b34c08814101061b3c24d82890096585405683fd0036077a022c68512ee1a44059804481833d741c18dbc8067024c1b89683174200cc04980990d9e0a2406040f1812660e469a8f2d1d3e03d40dd85d12415032ea2497f304b902ee07283b0801f003c04c8063819602ea007c7b7001e026403180a70aa9018eb1987b7001e0dc4000808b00ba04f409d861100c653a4a24999f2b2e09641fa860d0e521e5c10e81f501db079c256807480c71edc1b880072c66000430a805d0baa62d41b894b90cd9003e04c800f01da58cc0378e79014e018a076c00f013202ee677837f1b81003e1b883850706321c12a87b7000e08ccb19821f04ca512410480bb19ea090c00780ed064206ec03780a721ce16fc6d340ed81e209fa007c7b7000e090cb198cf5046635b412a826503b2087c04c8db501da0c8407888e5018e13dc00795d900de0e9c6d382db034610ea076c387335d03ae40a800681d30d3ccfa80c881cf065424d40e186820dea056c0930076029cb424075814e024c2ea85d90b56022c0dc86fb0cee1e2403a94c10b4a1e7c3f88943119a51f473a80e5015a078a03ac0751d7e3a1c75c8630815b1beca6085a509aa135c3cf85351c521fc473a88bd128a39b447b8e2f2b6a18d473340a781c2004409e813b014e02b4c5080a4814f0e7405340e1800a004401080a7075a0e9c176876d0592120a056c0a7074e0f241a340a7866e203c008808b014e1594acb806b2d6662841f881292a76096422181a6814f024c053801f07260072053d4b90021022e40799330bae6284a0e876d014e022c1d683a70a260bb418280048117029c2eb9433102a6284c99808b066e02b430f84150ace56ca056c093152e52e400f40a7902a0e4c1ce839901160cdc04999332866175c1008005027a029c00e8a97015a159c30f408b8bae0cdc053871f2866031cc998815085a6284a0e87570eda131411380e10106643401580070a1a0e24aec80b3074a0e9c0f38037011650fc328842102e503862eb809332660b8cb55861d150d034694e817f2675032e1c28383190d02d633b96431681011e04b808f008e10aa050cef51ac9016e0a1805a812300240a180110b1206dc40785e880f3203c2c48e9e80e33a1ca3c8d788093203c79c85a1101e225c791404582d6051c024401f80660112008c05b073a01c402d80110126007c0c8818b040a00141d380e080e3016c04881a90022024c00f8191031e02d4a15807900e2028c89695df0e8901e605a809100b606a41d38a52803f016c1ce801f0022024c0ab80788023028404980b5002201c4a24805b074e14042a2819702e2428a050c093016a0044038801fa892261a008c05b016a004400283a70e6d004602d801101420b9c0658091016a203c1d7861b01265a34afc801f01d603b407987b301c20e7c01382ef2fae50fc147827d0d8a4bbc97892d725a64b7c9759159217e04840fb844908020af2065c0b500b6032c00280d101c30eb434040d1874e016a065c12b0466028a008c011016b0e7402d40118fd21f9c3f28093002241547f584e3069900463f487e70fca1d943ad805b0122024c0658191069a04d409980b50ba220546ec861b04e60a2c00883db1b9e5a6c06340cb8fd200143f287670eca1b4c363805b0122024c7f0819703323f0c7c483af075a024cb4695f90d8a007c1778291333e0044a1f40a186ce04da048c8f92f8e600a03cd23723c6063489a4033806601e2023c7310a62011c6c28f0305ce0002023c5310a720324336807d0122050cbf48046812f253c3a6408f93ca2aaa03cc0e72286060c930407187b20852016c0710012001c3f48027005a023c03c87d704ea025c1d8838906825e1407181b303f2078204bc027045a0e74b8f944928be09a203cc02d011e009c00387e9305a01e41ce80a080f301c40048007305a00b40478027012e0e24acf95b307525e1403480790226625204bc02d011e020c01380072cc20ec405280e52939023e15580d0805b023c016834100e200241ce8027000e1fa4074857501c607142f097f501d2023c0388009005a0e7401387e9000e0d042ba80e3038a05143d6854d027a0e641cd80932fd203840da8263012e01ac03381f32a6a481c48f80cb14421ca40a88ee502f60b644f640e38f8e09d423e40e1805a023c09d8399073a0e6c2bf80270126038c070879881c7009c11e80e281d3023c09d802d073a0e6c013809303660074070c8bb0205023e0168071073a0e6c0138093000e023406e81b2811b00241a087e90bd6184c2c5402d804e08b4a2f9729005a0ebcb0a97d900f100b6b3082cd004e5ca4116945f000e00b407283ab064a050403e8078805b01c4004802707620adc15a96610eb200b43b080070fb602343b68761025e1f0c29581c4805b01c400480270afe024c00387d707620ad415b855d005902360389661059a009c2bf80070fd206840048093000e38640a08d85005b00b40ac40718272001a022c0c116d500b6ccc838500e1001e04685ab004e0114016839b012606cca24808f000e03765d0801c800f00b41c4808d0b56009c04c8045073606cc047822d01c207ecb6180c72892024c10b800702025aac4cc801d0b56116c07e80dd0bf660ba070d4490126155400e94b9055e2e82047c027008a137a016c02d008b) (ReplayFast.packedGroup 6 0x38a4004803901420dd408e403d81be002405e4037873a00ae00d982d00560e9cb948015001e00b4c08801b006e0eb4b0a83af001a073c11f82d3180e00f413d403780560eb40079615075e00540069653005a0e9cc0883ed039e08fc1698c070b2a2ffa015c01b005600540238027006d011e00687e9076202ec143814100fa241a01bc01500670034019402b801e0e9400a800d005a615c483401b801e026400d855504a9006e0078015007e00ac00d8367076256c401b807f003d00de1b39633001a5e14483401b803600ac01b401b8056001c00780150036015400f953500ce603c310401b8056003c00a83b12b62006a015c3ad002a001cc08803f08120e9c00a83d5001e0034037872500565c7a01fc081001f03ac00a800d001e06a4019d8b50ed1003e00a803301f252e400795b3301e19b430a8032801f00cc30a800f0066009c0068099007e02a414487690766664a01fc015001e009c006980f2add003e0198015001a003c14d83af05560ac4c079a2f017d00ce00a8033007e007c22d88150c3e001c006820e807f00cc01bd449001a55ba019c01500ae00cc041971f014a0e9caec4033835200541ea800d102a0e9c00387390e4900560198015002200dc2d594490dcd00560198015001a5a341df40378066003439a8615019100ce6708099002201742f580110002112cc01401b8002007a006c0930132003403185a9092a1632006c00d074a0aac1d78076802b03e4008400d80360e9c00696330066000409c801b001a00cc04c801506e217b401b833d00b900deb198001013217bc03285ed0766009c0498233069e04f409d803730ba63543ce81030cd900de119834f2c6600043f480372a6a019c2a6980f04b900de04987e90046011a00ac01b001a58cc019800106e202643678463015600542f58139076658cc00087e9318a008e2a680ca802b58cc00085e12ca6008c00a403380360044013809306e200cca5c953500ce603c04d81dd28e6565a019c09306e2007cb4180450125003600d8027001a029c01b80110066024c01f81dd008b54ec0c2819715f100fe00d8027001a029c01b80110066181c049400d806e006c1a8800d012658cc1198371013216ac07c88150742031c308860d015e37bc49c893111fe4ffc01f808b00ba04ec09e94b9008a0a3c745843508560f440ec8bcd0e52074c660865b065e36dc1888d44808b022cacb806b00d2032c0b980ed016100fe013823301321fa4144871f01521b3c19a804f03ba011201bc3a70037024c1b895d929961d643b682cd003600dc053814100fa020c11c861b038500de00d83710057532c11997290056024c03e80830472585424d402babb20b34b9494cb00ae00aa00dc3712e5208cc04c800f003600dc2f680bb2e465854ccf849a806f006c1b8800f2bb20b343b69729299608cc38f80a90d9e119c23189b3006e00ac1e0803f07622c24a4e8d85300500fe38f8195064e07c4029401b86e21c3c007d5d9059a5ca4a6596330466205430a800f015a022cb42400f876202b46939596801b003401f800f00360264b198093014608cc1b885c301f2012c008835f293a01ec1d28033074202cc034806d319e54d4a9d820900a102ce01f83710036003407c8011001e527404c96330126028c2e1804b06be01ec1d283a10066594c11981cf09360774a9d80519d6606140cb8a64801b00fc007801b04660dc404c87e907a6003402794b900a23394aec96832a7617c438f80a9066a01161d280832ca600dc05980cb008a0e8408240b3ac6601ba028c00d06e2006c007804f01061242027d42b2d062722006c01b012608cc1b880e90132024c2bf804b001e006cb1980a306e252e400f85f10d9e0d7c1d2800c807f013c00d800f00a2026401f85eb2a75014600d8371001e00540168051301d02b607383b080a308cc03482b1019a594c24d404f86e2006c0078015013258cc04980a30b865274025835f009e01ec1d2803300a101ee04995d90efa082a028c01b001e026401f953b009f0264b1985c3001e0dc400d8015293a594c00082890e3e008caec801900ee26ca011c71f0f5a0e9403286cf13660774233814c802b026400894cb05120e9456986ce801f0dc402e80990126003c06080e506e2170c00d8015067a01dc1d84015804604ec09e80990126003c06080e5102a58cc03783710766170c00d80a30fd257642a683a5002a1784065828f04120674027810300ce1e74c078e1c809f664c3364015abb20e943f4837100460ecc04c8093001e03042a688152c6601bc07180e50b86012c00d94b90bde047c38f80a90d9e00dcc07985d08ce082405c8657002a01ec0278383141a282418d404f8126116479e81a302f9008e008813b014e0264b1980930146170c025835f001e030400d823306e20394028833d074a013c745828f003e1b3c10494b900462d0c0a281a301e23cf2027c0a706e2006c04c8093001e0304b1980a30b86012c1af80e500a2004419e8139027608cc056863b009e0514294810300ce565c05984f6815b5124053801b0132024c120953a80a700acca481ec80a3004409880a701260264aec83b1041653a4028824102a9006e04c80930036003c060881500a5028e6a7838319e900fe0499581007d012e121838318cd006e04983710466028c1d780992ca6))) (q (ReplayFast.packedGroup 6 0x3e74b815d08d9003630a8815073a024c01f80528017002400580a700b62054006400b801e002c2ad800b001e0024009800d0286022cacb80f92972024c3cc83930cd90036007800b000e0034c0783f280272054004400f8016002426f89c9002203e45698093004e0e4ca2080850191002e004800b0c3a184406980d9014e024c02e805a801700240d4800900161e644e48067012654d440a83a507e60e4c01f8045000a050c30682e70aea011a005c06700d201ac00480d5146e002c26f8093002203e4084847880170024049800b00260ce400740138012205400d800706825b92005c0672a6a024c0358069146e035c06a80b70012001402981433226230c17380f90c1a022c1f88f03001601d4026400b804e001403e9913088e050c01082070012014c30680930be60e4c1d0842b011e28941e88435012e00e4177803109b2080c39480350cd21e52004c01d074e00241ce801c8013008c004800505ce00742af80230012001400e83ad00161db4176400b803a008c0048005075a606c0058015003a008c024801705d6002400980930b720ebcb0a94c3004a001417387e5330e11f40148231079e1b3407d8a47154a4ab4020802b133657c44d881d0802f002400287b10bc612f434396a70a5e005c2a3809c8017008c004800505ce0054009801d0016006401b80932986157c118802f1dae322c23f8ae0805f00bc0494037803a008c0058019075a00240028123012600a600494c3046200a4017d825028600941fd40298022322c01285e88033007400a800b0046002400282e700265f5400c80930abe0b741dd80290a6e3bc2014d2e5252e06249e3400b8046002400282e7002a004c00e803700165f5400c8093075e157c16e801107760eb42c580290a6e2cc452c81c108ce512417682e90faa30e40e68087036100a6011801d001200641dd80152faa3bc4009400b806e005401180090026001400e802f0052002c41f80b508fe024ca6196150b7a08c40b993f4801700dc0178029002a008c0048013000a00740058d5b0b12367c1d785e30d2636440498537048e031419099cd190d002e01b802f005200741d7801500460024009847f003a024ca6182310076050c00592ed01220dd46fe403b803a530c118802300120014173855f01260054009847f0bc61a4c01d81bd1bea09bc04f80fb2d16451a01dc375113a04cc9ea92ed0a6e2004c12965d199500a60118009003a378401e8029004a00ec2f1968d1d22024ca6180fb06ea08c494e403b804600240148de100e212dc012801d107e3aa471486df0cbe32cc06184b0806f005401180090026168400a80230012004c00e80370032012cc0883d50eaa00ec60e8ebd08fe0ebc0048093298608c402180fb1bea178c3d8809d28e1010e505928080330024c89814300321794039403b804600243aa835902620054009801d009611fc2c48c4d0076178c3498093298631141ba82310db500ee41f8c5b185e19fca85869d17e666246224037802200540118009002616840118009003a0014173855f075a530c04983af0eaa00dc60e803b1dae17940128df5046218f452380fb2892282a01dc0230012005475e8012806f008c00e8009000a0b9c2af80930eaa04cc1ba8359249a32c42f185e701223132017c015004600242d080128057010403083ce8033024c01b80050106033c00c99e505d900a603c8e98804700542aa401d803a1e6400a8055003a024c011855507260024021401d8046005400e80550aaa00ec013800900b2004a00ec0230f4a512404980150aaa00240d2805f0ffa0072011c015003f04b40084015901200a41d3801f01260e4c00a802f00ae0efa00fc0290726024c0158021101200a41d283a7003e0694a9a99452b0e01b4044849b0d8a55ba00fc029074e024c01580270046007cb418042804700a41d3809300560014191810f05a2050c3d28809004e0e943db85750046023c1e884350cda00c40b18203142e6354525831d01c610ac48f88990cf6025a011c1430aea1e94c86808301de008a02bc59f0b423b0407f83771cf100a602b8063012600dc00282e700523c0cc01402980c600a42a4980280c7600c02b878709be1e64781855b0d46035c02b87871e0612dc3f380630175015e03280931f22137c015982d011a00143cc944900ad019604980370286004479f898880c7137c07187cf0f8e038202fc1cb00090176310879880af024c06e86a880a70044053814280a300dc049404789ce01d412e4039a69a001416880932d0606945558097123e17e41e88039086900ee7cf85548027025400282e70fca041c0eb80510022050c06f80252972014cbfa8013304a5124c8684a912de1ffc15d80d0802700440a180df00a65fd408380052972004c01299130042011c41f801f07f20e9c1d694c32c2a00ec0b981ed12e2590c5528a271b164fd427a93ea808f0e740088107000a60bc0a184b729721f941c98399008d014e00883b5305d014606d982f020e00142f480df0d261cea027c13900fd012e3c0836506b23782023c09300be01f40418164807b35e41ae8d528073080c01888d4804b037c004847700721c6c2f28523085a0014cac82e70af264343af8024807300f406f8009007208440498d7506ba211ca7c893b16b2395a01ec0df007a08a4049848108fe) (q (ReplayFast.packedGroup 3 0x31c04a400180020034016803280030024063800100260024007800731ee000a000c0050026002400780f70002042c013851d042500163f480050ece004c00780270a11003e00481390012031c00780550021003e00b842f073a002406f80170126000400a964502b6003c0bc8754802f5a3c26f401580220024037400180160002003c0510009000600a8011000201540038019002e00241d6839d01be182c0ad800f332a1d541c18092802b005400cc009018e007a003c007004e137c00480c70da61b5400481e50005005e06a95de802b18540084013801a00240278010801b0024063400b82720026004800d0015) (ReplayFast.packedGroup 0 0x1800100a2000e005800901be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36285 : (runProg 6 (evenMask 217) (s36285,get4 s36285 0) p36285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h74 h78 h79 h91 h96 h102 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36285 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3245 128),Z6326,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z4346 u91 91),(R Z7084 u74 74),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5081,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u46 Z2465 46),Z5566,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3563,Z6726,(R u65 Z208 65)⟩,⟨Z1153,Z4578,Z7232,Z1153⟩,⟨Z2044,(R Z5214 u91 91),Z2044,Z2044⟩,⟨Z2674,Z5711,Z2674,Z2674⟩⟩,⟨⟨Z517,Z3795,Z6833,Z517⟩,⟨Z1353,(R Z4724 u126 126),Z7404,Z1353⟩,⟨Z2210,Z5336,Z2210,Z2210⟩,⟨(R u53 Z2817 53),Z5801,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z713,(R (R Z4115 u79 79) u126 126),Z6956,Z713⟩,⟨Z1571,(R (R Z4996 u79 79) u102 102),Z7568,Z1571⟩,⟨Z2347,(R Z5467 u91 91),Z2347,Z2347⟩,⟨(R u57 Z2955 57),Z6022,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z6426,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4382,(R Z7120 u74 74),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5128 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2507,(R Z5657 u102 102),Z2507,Z2507⟩⟩,⟨⟨Z302,Z3594,(R Z6746 u74 74),Z302⟩,⟨Z1192,(R Z4614 u126 126),Z7262,Z1192⟩,⟨Z2081,(R Z5252 u102 102),Z2081,Z2081⟩,⟨Z2714,Z5737,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z566 4),Z3854,(R Z6886 u74 74),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R (R Z4922 u79 79) u91 91),Z7437,(R u96 Z1432 96)⟩,⟨Z2234,Z5378,Z2234,Z2234⟩,⟨Z2859,Z5834,Z2859,Z2859⟩⟩,⟨⟨Z731,Z4178,Z6995,Z731⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5014 u79 79),Z7646,(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5488 u91 91),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z3012 57),Z6090,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3422,Z6510,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z4482 u102 102),(R Z7160 u74 74),Z1088⟩,⟨Z1977,(R Z5155 u126 126),Z1977,Z1977⟩,⟨Z2600,(R Z5673 u102 102),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z345 4),Z3675,Z6773,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z4658,Z7301,(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5274,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2740 117),Z5761,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3882,Z6907,(R (R Z647 u78 78) u79 79)⟩,⟨Z1485,(R Z4947 u79 79),Z7459,Z1485⟩,⟨Z2267,Z5408,Z2267,Z2267⟩,⟨(R u57 Z2914 57),(R Z5855 u126 126),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z888,Z4230,(R Z7038 u74 74),Z888⟩,⟨Z1706,(R (R Z5034 u79 79) u126 126),Z7707,Z1706⟩,⟨Z2413,(R (R Z5508 u91 91) u126 126),Z2413,Z2413⟩,⟨(R Z3075 u64 64),(R Z6162 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3501,Z6642,(R u68 Z165 68)⟩,⟨Z1122,Z4526,Z7193,Z1122⟩,⟨Z2012,Z5189,Z2012,Z2012⟩,⟨Z2644,(R Z5692 u102 102),Z2644,Z2644⟩⟩,⟨⟨Z387,Z3733,Z6796,Z387⟩,⟨Z1312,Z4691,Z7353,Z1312⟩,⟨Z2176,(R Z5301 u126 126),Z2176,Z2176⟩,⟨(R u53 Z2757 53),Z5779,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4086 u79 79),Z6930,(R u14 Z664 14)⟩,⟨Z1518,(R (R Z4967 u79 79) u102 102),Z7501,Z1518⟩,⟨Z2289,(R (R Z5444 u91 91) u102 102),Z2289,Z2289⟩,⟨(R u121 Z2938 121),(R Z5958 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z941,Z4294,(R Z7063 u74 74),Z941⟩,⟨Z1787,(R Z5055 u79 79),Z7800,Z1787⟩,⟨Z2438,(R Z5540 u126 126),Z2438,Z2438⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6260,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u96 Z3297 96) 128),Z6350,(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4361 u91 91) u126 126),(R Z7089 u74 74),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5087,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2479 u64 64),(R Z5575 u126 126),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3574,(R Z6733 u74 74),(R u65 Z218 65)⟩,⟨Z1163,(R Z4583 u126 126),Z7239,Z1163⟩,⟨Z2056,(R Z5221 u91 91),Z2056,Z2056⟩,⟨Z2688,Z5718,Z2688,Z2688⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3806,Z6845,(R (R Z544 u79 79) u91 91)⟩,⟨Z1365,Z4728,Z7414,Z1365⟩,⟨Z2216,(R Z5353 u102 102),Z2216,Z2216⟩,⟨(R u53 Z2821 53),(R Z5812 u126 126),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z717,(R Z4130 u91 91),Z6968,Z717⟩,⟨(R u96 Z1581 96),(R (R Z5001 u79 79) u102 102),Z7579,(R u96 Z1581 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5473 u91 91),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z2976 121),Z6040,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,Z6454,(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4398,(R Z7128 u74 74),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R Z5132 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5661 u102 102) u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z317,Z3613,Z6752,Z317⟩,⟨(R Z1208 u32 32),Z4622,Z7275,(R Z1208 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5257 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2718,(R Z5745 u126 126),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z589 68),Z3861,(R Z6890 u74 74),(R u68 Z589 68)⟩,⟨(R Z1444 u91 91),(R Z4927 u79 79),Z7442,(R Z1444 u91 91)⟩,⟨Z2238,(R Z5388 u126 126),Z2238,Z2238⟩,⟨Z2878,Z5838,Z2878,Z2878⟩⟩,⟨⟨(R u96 Z804 96),Z4186,Z7003,(R u96 Z804 96)⟩,⟨(R u96 Z1649 96),(R Z5018 u79 79),Z7655,(R u96 Z1649 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5493 u91 91),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u121 Z3026 121),(R Z6110 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,Z6538,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,(R Z4490 u102 102),Z7176,Z1099⟩,⟨Z1995,Z5168,Z1995,Z1995⟩,⟨Z2606,(R (R Z5678 u102 102) u126 126),Z2606,Z2606⟩⟩,⟨⟨(R u4 Z352 4),Z3691,Z6780,(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z4666 u126 126),Z7309,(R u121 Z1271 121)⟩,⟨Z2136,Z5282,Z2136,Z2136⟩,⟨(R u117 Z2744 117),(R Z5766 u126 126),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3886,Z6912,(R Z651 u79 79)⟩,⟨Z1496,(R (R Z4952 u79 79) u91 91),Z7466,Z1496⟩,⟨Z2271,Z5414,Z2271,Z2271⟩,⟨(R u57 Z2921 57),(R Z5860 u126 126),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z901,(R Z4246 u126 126),(R Z7043 u74 74),Z901⟩,⟨Z1736,(R (R Z5040 u79 79) u126 126),Z7738,Z1736⟩,⟨Z2417,(R Z5524 u102 102),Z2417,Z2417⟩,⟨(R u128 Z3085 128),Z6186,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3528,Z6666,(R u68 Z169 68)⟩,⟨Z1126,Z4539,Z7199,Z1126⟩,⟨Z2023,(R Z5193 u91 91),Z2023,Z2023⟩,⟨Z2648,(R Z5698 u102 102),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z424 65),Z3754,Z6806,(R u65 Z424 65)⟩,⟨(R Z1335 u74 74),Z4698,Z7360,(R Z1335 u74 74)⟩,⟨(R Z2186 u74 74),Z5309,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u53 Z2761 53),Z5785,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4093 u79 79),Z6935,(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1528 96),(R Z4971 u79 79),Z7510,(R u96 Z1528 96)⟩,⟨Z2293,(R (R Z5450 u91 91) u102 102),Z2293,Z2293⟩,⟨(R u121 Z2942 121),Z5974,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4308 u126 126),(R Z7069 u74 74),(R Z964 u91 91)⟩,⟨Z1802,(R Z5061 u102 102),Z7820,Z1802⟩,⟨(R Z2449 u79 79),Z5547,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6282,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3307 128),Z6366,(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4365 u91 91),(R Z7097 u74 74),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5101 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2488 128),Z5583,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u14 Z243 14),Z3581,(R Z6737 u74 74),(R u14 Z243 14)⟩,⟨Z1177,Z4592,Z7246,Z1177⟩,⟨Z2065,Z5232,Z2065,Z2065⟩,⟨Z2695,(R Z5723 u126 126),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z551 4),Z3828,Z6853,(R u4 Z551 4)⟩,⟨Z1398,(R (R Z4906 u79 79) u91 91),Z7423,Z1398⟩,⟨Z2222,(R Z5360 u102 102),Z2222,Z2222⟩,⟨(R u117 Z2835 117),Z5819,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z721,Z4148,Z6976,Z721⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5006 u79 79),Z7599,(R (R Z1605 u79 79) u91 91)⟩,⟨(R u46 Z2356 46),(R (R Z5479 u91 91) u126 126),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z2998 u126 126),Z6054,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3382,Z6469,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4416 u126 126),(R Z7135 u74 74),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z5138,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2574,(R Z5665 u102 102),Z2574,Z2574⟩⟩,⟨⟨Z330,Z3637,Z6758,Z330⟩,⟨(R u96 Z1216 96),Z4636,Z7284,(R u96 Z1216 96)⟩,⟨(R u57 Z2102 57),Z5263,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2728 53),(R Z5752 u126 126),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z599,Z3873,(R Z6895 u74 74),Z599⟩,⟨Z1470,(R Z4934 u79 79),Z7448,Z1470⟩,⟨Z2242,Z5398,Z2242,Z2242⟩,⟨(R u128 Z2890 128),Z5843,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4198,Z7009,(R u65 Z843 65)⟩,⟨(R u96 Z1653 96),(R Z5022 u79 79),Z7671,(R u96 Z1653 96)⟩,⟨Z2404,(R Z5498 u91 91),Z2404,Z2404⟩,⟨(R u121 Z3037 121),(R Z6126 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3467,Z6578,(R u4 Z154 4)⟩,⟨Z1110,(R (R Z4505 u102 102) u126 126),Z7183,Z1110⟩,⟨Z2002,Z5174,Z2002,Z2002⟩,⟨Z2610,(R Z5684 u102 102),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z366 68),Z3718,Z6784,(R u68 Z366 68)⟩,⟨Z1288,Z4674,Z7322,Z1288⟩,⟨(R u46 Z2143 46),Z5289,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u117 Z2749 117),Z5771,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4058 u79 79),Z6919,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1500,(R (R Z4957 u79 79) u91 91),Z7472,Z1500⟩,⟨Z2275,(R (R Z5419 u91 91) u102 102),Z2275,Z2275⟩,⟨(R u57 Z2929 57),Z5865,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z913,Z4251,(R Z7050 u74 74),Z913⟩,⟨(R Z1760 u102 102),(R (R Z5045 u79 79) u126 126),Z7770,(R Z1760 u102 102)⟩,⟨Z2421,(R Z5528 u102 102),Z2421,Z2421⟩,⟨(R u128 Z3091 128),Z6210,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3536,(R Z6713 u74 74),(R u68 Z173 68)⟩,⟨Z1130,Z4552,Z7217,Z1130⟩,⟨Z2027,Z5202,Z2027,Z2027⟩,⟨Z2662,(R (R Z5703 u102 102) u126 126),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),Z3775,Z6815,(R u65 Z431 65)⟩,⟨(R Z1339 u74 74),Z4706,Z7367,(R Z1339 u74 74)⟩,⟨Z2191,(R Z5317 u91 91),Z2191,Z2191⟩,⟨(R u117 Z2783 117),Z5789,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4102 u79 79),Z6940,(R u46 (R u14 Z672 14) 46)⟩,⟨Z1553,(R Z4976 u79 79),Z7517,Z1553⟩,⟨Z2321,(R Z5454 u91 91),Z2321,Z2321⟩,⟨Z2946,Z5986,Z2946,Z2946⟩⟩,⟨⟨(R Z969 u91 91),Z4312,(R Z7073 u74 74),(R Z969 u91 91)⟩,⟨Z1813,Z5070,Z7834,Z1813⟩,⟨(R Z2453 u79 79),Z5552,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R Z3232 u64 64),Z6298,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R Z3311 u126 126) 128),Z6406,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z4373 u102 102),(R Z7112 u74 74),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5111,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2498,(R Z5653 u102 102),Z2498,Z2498⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3586,(R Z6741 u74 74),(R (R Z279 u78 78) u102 102)⟩,⟨Z1181,Z4602,Z7254,Z1181⟩,⟨(R Z2077 u102 102),(R Z5248 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2699,(R Z5730 u126 126),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z560 4),Z3833,Z6875,(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),(R Z4914 u79 79),Z7429,(R Z1415 u32 32)⟩,⟨Z2226,Z5369,Z2226,Z2226⟩,⟨(R u117 Z2845 117),(R Z5826 u126 126),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z725,Z4158,Z6985,Z725⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5010 u79 79) u126 126),Z7637,(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u46 Z2360 46),(R Z5483 u91 91),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3002 57),Z6074,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,Z6486,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4472 u102 102),(R Z7143 u74 74),(R u117 Z1069 117)⟩,⟨Z1937,Z5150,Z1937,Z1937⟩,⟨Z2585,(R Z5669 u102 102),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z335 4),Z3644,Z6767,(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),(R Z4643 u126 126),Z7296,(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),Z5269,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2736 53),Z5756,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z615,Z3877,Z6902,Z615⟩,⟨Z1476,(R Z4938 u79 79),Z7454,Z1476⟩,⟨Z2250,Z5403,Z2250,Z2250⟩,⟨(R u128 Z2902 128),(R Z5850 u126 126),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z864,Z4214,Z7022,Z864⟩,⟨(R u65 Z1692 65),(R Z5029 u79 79),Z7691,(R u65 Z1692 65)⟩,⟨Z2408,(R (R Z5504 u91 91) u126 126),Z2408,Z2408⟩,⟨Z3061,(R Z6142 u74 74),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3491,Z6606,(R u68 Z160 68)⟩,⟨Z1118,(R Z4510 u102 102),Z7189,Z1118⟩,⟨Z2008,Z5182,Z2008,Z2008⟩,⟨Z2634,(R Z5688 u102 102),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z373 68),Z3725,Z6790,(R u68 Z373 68)⟩,⟨Z1305,(R Z4686 u126 126),Z7338,Z1305⟩,⟨(R u46 Z2149 46),Z5294,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2753,Z5775,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4074 u79 79) u102 102),Z6923,(R u14 Z660 14)⟩,⟨(R u14 Z1508 14),(R (R Z4961 u79 79) u91 91),Z7480,(R u14 Z1508 14)⟩,⟨Z2280,(R Z5428 u91 91),Z2280,Z2280⟩,⟨(R u121 Z2934 121),(R Z5869 u126 126),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z917,Z4274,(R Z7058 u74 74),Z917⟩,⟨(R Z1764 u102 102),(R Z5050 u79 79),Z7785,(R Z1764 u102 102)⟩,⟨Z2430,Z5534,Z2430,Z2430⟩,⟨Z3098,Z6234,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3545,Z6721,(R u1 Z186 1)⟩,⟨Z1137,Z4562,Z7224,Z1137⟩,⟨Z2032,(R Z5208 u91 91),Z2032,Z2032⟩,⟨Z2667,(R (R Z5707 u102 102) u126 126),Z2667,Z2667⟩⟩,⟨⟨Z493,Z3784,Z6824,Z493⟩,⟨Z1346,Z4718,Z7385,Z1346⟩,⟨Z2198,(R Z5328 u102 102),Z2198,Z2198⟩,⟨(R u53 Z2807 53),Z5796,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z709,(R Z4110 u79 79),Z6947,Z709⟩,⟨Z1567,(R (R Z4992 u79 79) u102 102),Z7529,Z1567⟩,⟨(R Z2342 u110 110),(R (R Z5462 u91 91) u126 126),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z2950 57),Z6002,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4330 u91 91),(R Z7077 u74 74),(R u4 Z978 4)⟩,⟨Z1817,Z5077,Z1817,Z1817⟩,⟨(R u46 Z2458 46),Z5562,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3237,Z6314,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3247 128),Z6330,(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4350 u91 91),(R Z7085 u74 74),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5084,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u46 Z2467 46),Z5568,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3564,Z6728,(R u65 Z212 65)⟩,⟨Z1155,Z4580,Z7233,Z1155⟩,⟨Z2047,(R Z5215 u91 91),Z2047,Z2047⟩,⟨Z2677,Z5713,Z2677,Z2677⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3799,Z6839,(R (R Z540 u79 79) u91 91)⟩,⟨Z1358,Z4725,Z7408,Z1358⟩,⟨Z2212,(R Z5338 u126 126),Z2212,Z2212⟩,⟨(R u53 Z2818 53),Z5802,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z714,(R (R Z4116 u79 79) u126 126),Z6961,Z714⟩,⟨Z1572,(R (R Z4998 u79 79) u102 102),Z7575,Z1572⟩,⟨(R u46 Z2349 46),(R Z5469 u91 91),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z2956 57),(R Z6030 u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z6430,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4386,(R Z7122 u74 74),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R Z5129 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5658 u102 102),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z303,Z3595,Z6748,Z303⟩,⟨Z1198,(R Z4616 u126 126),Z7263,Z1198⟩,⟨(R Z2082 u102 102),(R Z5254 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2715,Z5738,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z577 68),Z3858,(R Z6887 u74 74),(R u68 Z577 68)⟩,⟨(R u96 Z1433 96),(R Z4923 u79 79),Z7438,(R u96 Z1433 96)⟩,⟨Z2235,(R Z5380 u126 126),Z2235,Z2235⟩,⟨Z2869,(R Z5835 u126 126),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z762 14),(R Z4181 u126 126),Z6998,(R u14 Z762 14)⟩,⟨(R u96 Z1646 96),(R Z5015 u79 79),Z7649,(R u96 Z1646 96)⟩,⟨(R u46 Z2365 46),(R Z5489 u91 91),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 Z3013 57),Z6094,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,Z6522,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z4486 u102 102),(R Z7161 u74 74),Z1090⟩,⟨Z1982,Z5158,Z1982,Z1982⟩,⟨Z2601,(R Z5674 u102 102),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z346 4),Z3683,Z6774,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z4659,Z7302,(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5275 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2741 117),Z5762,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3883,Z6908,(R (R Z648 u78 78) u79 79)⟩,⟨Z1487,(R Z4949 u79 79),Z7461,Z1487⟩,⟨Z2268,(R Z5410 u126 126),Z2268,Z2268⟩,⟨(R u57 Z2917 57),Z5856,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z890,Z4234,(R Z7040 u74 74),Z890⟩,⟨Z1712,(R Z5035 u79 79),Z7733,Z1712⟩,⟨Z2414,(R Z5521 u102 102),Z2414,Z2414⟩,⟨Z3076,Z6172,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3503,Z6646,(R u68 Z166 68)⟩,⟨Z1123,Z4528,Z7195,Z1123⟩,⟨Z2018,(R Z5190 u126 126),Z2018,Z2018⟩,⟨Z2645,(R Z5693 u102 102),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z389 1),Z3735,Z6797,(R u1 Z389 1)⟩,⟨Z1313,Z4692,Z7356,Z1313⟩,⟨(R Z2183 u110 110),Z5302,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u53 Z2758 53),Z5780,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4088 u79 79),Z6932,(R u46 (R u14 Z665 14) 46)⟩,⟨(R u14 Z1519 14),(R Z4968 u79 79),Z7502,(R u14 Z1519 14)⟩,⟨Z2290,(R (R Z5445 u91 91) u102 102),Z2290,Z2290⟩,⟨(R u121 Z2939 121),Z5962,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z944,Z4298,(R Z7065 u74 74),Z944⟩,⟨Z1788,(R (R Z5056 u79 79) u126 126),Z7801,Z1788⟩,⟨Z2439,Z5543,Z2439,Z2439⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6262,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3298 128),Z6354,(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z4362 u91 91) u126 126),(R Z7092 u74 74),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5088 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2485,Z5576,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z219 65),Z3575,(R Z6734 u74 74),(R u65 Z219 65)⟩,⟨Z1167,Z4586,Z7242,Z1167⟩,⟨Z2061,(R Z5223 u102 102),Z2061,Z2061⟩,⟨Z2690,Z5719,Z2690,Z2690⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3823,Z6846,(R (R Z545 u79 79) u91 91)⟩,⟨Z1366,(R Z4729 u126 126),Z7417,Z1366⟩,⟨Z2217,(R Z5354 u102 102),Z2217,Z2217⟩,⟨(R u53 Z2822 53),Z5813,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z718,Z4134,Z6971,Z718⟩,⟨(R u96 Z1583 96),(R Z5002 u79 79),Z7582,(R u96 Z1583 96)⟩,⟨(R u46 Z2353 46),(R Z5474 u91 91),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z2980 121),Z6042,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,Z6458,(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z4406,(R Z7131 u74 74),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R Z5134 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5662 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z323,Z3620,Z6753,Z323⟩,⟨(R u96 Z1210 96),Z4626,Z7278,(R u96 Z1210 96)⟩,⟨(R u57 Z2095 57),Z5259,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2721 53),Z5746,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3862,(R Z6891 u74 74),(R u68 Z590 68)⟩,⟨Z1447,(R Z4929 u79 79),Z7444,Z1447⟩,⟨Z2239,Z5390,Z2239,Z2239⟩,⟨(R Z2880 u64 64),Z5839,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4193 u91 91),Z7004,(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5019 u79 79) u126 126),Z7657,(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2401,(R Z5494 u91 91),Z2401,Z2401⟩,⟨(R u121 Z3027 121),(R Z6114 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3462,Z6542,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z4498 u102 102),Z7178,Z1100⟩,⟨Z1998,Z5169,Z1998,Z1998⟩,⟨Z2607,(R Z5679 u102 102),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z353 4),Z3696,Z6781,(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z4667 u126 126),Z7310,(R u121 Z1279 121)⟩,⟨(R u46 Z2137 46),(R Z5283 u126 126),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 Z2745 117),Z5768,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z653 14),(R Z3915 u91 91),Z6914,(R u14 Z653 14)⟩,⟨Z1497,(R (R (R Z4954 u79 79) u91 91) u102 102),Z7468,Z1497⟩,⟨Z2272,(R Z5415 u126 126),Z2272,Z2272⟩,⟨(R u57 Z2922 57),Z5861,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z903,(R Z4248 u126 126),(R Z7044 u74 74),Z903⟩,⟨Z1741,(R Z5041 u79 79),Z7739,Z1741⟩,⟨Z2418,(R Z5525 u102 102),Z2418,Z2418⟩,⟨Z3086,Z6190,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3530,Z6678,(R u68 Z170 68)⟩,⟨Z1127,Z4542,Z7200,Z1127⟩,⟨Z2024,Z5194,Z2024,Z2024⟩,⟨Z2649,(R Z5699 u102 102),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3756,Z6808,(R u65 Z427 65)⟩,⟨Z1336,(R Z4702 u126 126),Z7363,Z1336⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z5310 u126 126),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u53 Z2762 53),(R Z5786 u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4094 u79 79),Z6936,(R u14 Z669 14)⟩,⟨Z1531,(R Z4972 u79 79),Z7512,Z1531⟩,⟨Z2294,(R (R Z5451 u91 91) u102 102),Z2294,Z2294⟩,⟨(R u121 Z2943 121),Z5978,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z966,Z4309,(R Z7070 u74 74),Z966⟩,⟨Z1803,Z5063,Z7821,Z1803⟩,⟨(R Z2450 u79 79),Z5548,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3180 u64 64),Z6284,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u96 Z3308 96) 128),Z6378,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4366 u91 91),(R Z7098 u74 74),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R Z5103 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2489,(R Z5584 u126 126),Z2489,Z2489⟩⟩,⟨⟨(R u14 Z248 14),Z3582,(R Z6738 u74 74),(R u14 Z248 14)⟩,⟨Z1178,Z4594,Z7248,Z1178⟩,⟨Z2066,(R Z5233 u126 126),Z2066,Z2066⟩,⟨Z2696,Z5725,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z554 4),Z3829,Z6861,(R u4 Z554 4)⟩,⟨Z1403,(R Z4907 u79 79),Z7424,Z1403⟩,⟨Z2223,(R (R Z5361 u102 102) u126 126),Z2223,Z2223⟩,⟨(R u117 Z2836 117),(R Z5821 u126 126),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z722,Z4150,Z6979,Z722⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5007 u79 79),Z7602,(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5480 u91 91),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z2999,Z6058,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3385,Z6470,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z4417,(R Z7139 u74 74),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),Z5145,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2576,(R Z5666 u102 102),Z2576,Z2576⟩⟩,⟨⟨(R Z332 u79 79),Z3639,Z6761,(R Z332 u79 79)⟩,⟨(R u96 Z1217 96),Z4638,Z7285,(R u96 Z1217 96)⟩,⟨Z2105,(R Z5266 u126 126),Z2105,Z2105⟩,⟨(R u53 Z2729 53),Z5753,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z602 14),Z3874,(R Z6896 u74 74),(R u14 Z602 14)⟩,⟨Z1471,(R (R Z4935 u79 79) u126 126),Z7450,Z1471⟩,⟨Z2243,Z5399,Z2243,Z2243⟩,⟨(R u128 Z2893 128),(R Z5845 u126 126),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4206 u102 102),Z7010,(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5025 u79 79),Z7673,(R u1 Z1663 1)⟩,⟨Z2405,(R Z5500 u91 91),Z2405,Z2405⟩,⟨(R u121 Z3039 121),(R Z6130 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3471,Z6589,(R u4 Z156 4)⟩,⟨Z1113,(R (R Z4506 u102 102) u126 126),Z7185,Z1113⟩,⟨Z2003,(R Z5176 u126 126),Z2003,Z2003⟩,⟨Z2611,(R (R Z5685 u102 102) u126 126),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z367 68),Z3719,Z6786,(R u68 Z367 68)⟩,⟨Z1299,Z4676,Z7323,Z1299⟩,⟨Z2145,(R Z5290 u126 126),Z2145,Z2145⟩,⟨(R u117 Z2750 117),(R Z5772 u126 126),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4059 u79 79),Z6920,(R u14 Z657 14)⟩,⟨Z1505,(R (R Z4958 u79 79) u91 91),Z7474,Z1505⟩,⟨Z2276,(R Z5420 u91 91),Z2276,Z2276⟩,⟨(R u121 Z2930 121),(R Z5866 u126 126),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z914,Z4252,(R Z7053 u74 74),Z914⟩,⟨(R Z1761 u102 102),(R Z5046 u79 79),Z7779,(R Z1761 u102 102)⟩,⟨Z2425,(R Z5529 u102 102),Z2425,Z2425⟩,⟨(R u128 Z3095 128),Z6214,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3539,Z6716,(R u68 Z174 68)⟩,⟨Z1132,Z4554,Z7218,Z1132⟩,⟨Z2028,Z5205,Z2028,Z2028⟩,⟨Z2663,(R Z5704 u102 102),Z2663,Z2663⟩⟩,⟨⟨(R Z436 u74 74),Z3776,Z6819,(R Z436 u74 74)⟩,⟨(R Z1340 u74 74),Z4707,Z7368,(R Z1340 u74 74)⟩,⟨Z2193,(R Z5320 u91 91),Z2193,Z2193⟩,⟨(R u117 Z2786 117),Z5792,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z706,(R Z4104 u79 79),Z6941,Z706⟩,⟨Z1564,(R (R Z4977 u79 79) u126 126),Z7520,Z1564⟩,⟨Z2332,(R Z5456 u91 91),Z2332,Z2332⟩,⟨(R u57 Z2947 57),Z5990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z970,(R Z4314 u91 91),(R Z7074 u74 74),Z970⟩,⟨Z1814,(R Z5071 u126 126),Z7835,Z1814⟩,⟨Z2454,Z5555,Z2454,Z2454⟩,⟨(R Z3233 u64 64),Z6302,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z6410,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z4374 u102 102),(R Z7113 u74 74),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z5112,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2499 128),(R Z5654 u102 102),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3589,(R Z6742 u74 74),(R (R Z280 u78 78) u102 102)⟩,⟨Z1182,Z4606,Z7255,Z1182⟩,⟨(R Z2078 u102 102),(R Z5249 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2701,Z5733,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z561 4),Z3835,Z6876,(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),(R (R Z4919 u79 79) u126 126),Z7431,(R Z1419 u32 32)⟩,⟨Z2230,(R Z5371 u126 126),Z2230,Z2230⟩,⟨(R u117 Z2846 117),(R Z5830 u126 126),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z728,Z4166,Z6986,Z728⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5011 u79 79),Z7641,(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5484 u91 91),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 Z3003 57),Z6077,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3415,Z6494,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,(R Z4474 u102 102),(R Z7146 u74 74),Z1070⟩,⟨(R u46 Z1939 46),Z5151,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2597,(R (R Z5670 u102 102) u126 126),Z2597,Z2597⟩⟩,⟨⟨(R u4 Z339 4),Z3647,Z6768,(R u4 Z339 4)⟩,⟨Z1231,Z4648,Z7297,Z1231⟩,⟨(R u121 Z2119 121),Z5270,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2737 117),Z5757,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z644,Z3879,Z6904,Z644⟩,⟨Z1478,(R (R Z4940 u79 79) u102 102),Z7455,Z1478⟩,⟨Z2254,Z5404,Z2254,Z2254⟩,⟨Z2904,Z5851,Z2904,Z2904⟩⟩,⟨⟨Z882,Z4218,Z7024,Z882⟩,⟨(R u65 Z1694 65),(R Z5030 u79 79),Z7695,(R u65 Z1694 65)⟩,⟨Z2409,(R Z5505 u91 91),Z2409,Z2409⟩,⟨Z3072,(R Z6146 u74 74),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3493,Z6622,(R u68 Z161 68)⟩,⟨Z1119,(R Z4512 u102 102),Z7190,Z1119⟩,⟨Z2009,(R Z5185 u126 126),Z2009,Z2009⟩,⟨Z2635,(R Z5689 u102 102),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z377 68),Z3727,Z6791,(R u68 Z377 68)⟩,⟨Z1308,(R Z4688 u126 126),Z7340,Z1308⟩,⟨Z2151,Z5295,Z2151,Z2151⟩,⟨(R u53 Z2754 53),Z5776,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z4076 u79 79) u102 102),Z6926,(R u46 (R u14 Z661 14) 46)⟩,⟨Z1509,(R (R Z4963 u79 79) u91 91),Z7481,Z1509⟩,⟨Z2281,(R (R Z5429 u91 91) u126 126),Z2281,Z2281⟩,⟨(R u121 Z2935 121),(R Z5871 u126 126),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z935,Z4282,(R Z7059 u74 74),Z935⟩,⟨Z1765,(R (R Z5052 u79 79) u126 126),Z7788,Z1765⟩,⟨Z2432,Z5535,Z2432,Z2432⟩,⟨Z3102,Z6246,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3547,Z6722,(R u65 Z202 65)⟩,⟨Z1141,Z4566,Z7227,Z1141⟩,⟨Z2033,(R (R Z5210 u91 91) u102 102),Z2033,Z2033⟩,⟨Z2668,Z5708,Z2668,Z2668⟩⟩,⟨⟨Z512,Z3786,Z6829,Z512⟩,⟨Z1347,(R Z4721 u126 126),Z7399,Z1347⟩,⟨Z2204,Z5329,Z2204,Z2204⟩,⟨(R u53 Z2808 53),Z5797,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z710,(R Z4111 u79 79),Z6950,Z710⟩,⟨Z1568,(R (R Z4993 u79 79) u102 102),Z7533,Z1568⟩,⟨(R Z2344 u110 110),(R Z5463 u91 91),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z2951 57),Z6006,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4334 u91 91),(R Z7079 u74 74),(R u4 Z980 4)⟩,⟨Z1818,Z5078,Z1818,Z1818⟩,⟨Z2459,Z5563,Z2459,Z2459⟩,⟨(R u128 Z3242 128),Z6316,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3263,Z6338,(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R Z4354 u91 91),(R Z7086 u74 74),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5085,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u46 Z2469 46),(R Z5570 u126 126),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3566,(R Z6731 u74 74),(R u65 Z213 65)⟩,⟨Z1160,(R Z4581 u126 126),Z7235,Z1160⟩,⟨Z2052,(R Z5219 u91 91),Z2052,Z2052⟩,⟨Z2680,Z5714,Z2680,Z2680⟩⟩,⟨⟨(R Z541 u79 79),Z3801,Z6842,(R Z541 u79 79)⟩,⟨Z1363,Z4726,Z7412,Z1363⟩,⟨Z2214,Z5339,Z2214,Z2214⟩,⟨(R u53 Z2819 53),(R Z5805 u126 126),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z715,Z4122,Z6964,Z715⟩,⟨Z1573,(R (R Z4999 u79 79) u102 102),Z7576,Z1573⟩,⟨(R u46 Z2350 46),(R Z5470 u91 91),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z2974 121),Z6034,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,Z6442,(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z4390,(R Z7123 u74 74),(R u53 Z1041 53)⟩,⟨Z1871,(R Z5130 u102 102),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5659 u102 102),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z304,Z3596,Z6749,Z304⟩,⟨(R Z1203 u32 32),Z4618,Z7269,(R Z1203 u32 32)⟩,⟨Z2083,(R Z5255 u102 102),Z2083,Z2083⟩,⟨Z2716,Z5740,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z580 68),Z3859,(R Z6888 u74 74),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),(R (R Z4925 u79 79) u102 102),Z7439,(R u96 Z1438 96)⟩,⟨Z2236,Z5383,Z2236,Z2236⟩,⟨Z2871,Z5836,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z773 14),(R Z4182 u126 126),Z6999,(R u14 Z773 14)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5016 u79 79),Z7650,(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5490 u91 91),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u57 Z3014 57),(R Z6102 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,Z6526,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z4487 u102 102),(R Z7165 u74 74),Z1093⟩,⟨Z1984,(R Z5163 u126 126),Z1984,Z1984⟩,⟨Z2602,(R Z5675 u102 102),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z347 4),Z3684,Z6776,(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z4662,Z7304,(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z5276,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2742 117),Z5763,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3884,Z6910,(R (R Z649 u78 78) u79 79)⟩,⟨Z1490,(R (R Z4950 u79 79) u126 126),Z7462,Z1490⟩,⟨Z2269,Z5411,Z2269,Z2269⟩,⟨(R u57 Z2918 57),(R Z5858 u126 126),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z895,Z4238,(R Z7041 u74 74),Z895⟩,⟨Z1729,(R Z5036 u79 79),Z7735,Z1729⟩,⟨Z2415,(R Z5522 u102 102),Z2415,Z2415⟩,⟨(R u128 Z3083 128),Z6174,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3505,Z6654,(R u68 Z167 68)⟩,⟨Z1124,Z4530,Z7196,Z1124⟩,⟨Z2020,Z5191,Z2020,Z2020⟩,⟨Z2646,(R Z5695 u102 102),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3739,Z6800,(R u1 Z398 1)⟩,⟨Z1316,Z4694,Z7357,Z1316⟩,⟨(R (R Z2184 u74 74) u110 110),Z5306,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u53 Z2759 53),Z5783,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4090 u79 79),Z6933,(R u14 Z666 14)⟩,⟨(R u14 Z1520 14),(R Z4969 u79 79),Z7503,(R u14 Z1520 14)⟩,⟨Z2291,(R (R Z5447 u91 91) u102 102),Z2291,Z2291⟩,⟨(R u121 Z2940 121),Z5966,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z950,Z4302,(R Z7066 u74 74),Z950⟩,⟨Z1789,(R Z5058 u91 91),Z7805,Z1789⟩,⟨Z2441,Z5544,Z2441,Z2441⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6270,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u96 Z3299 96) 128),Z6358,(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z4363 u91 91) u126 126),(R Z7095 u74 74),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R (R Z5090 u91 91) u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 Z2486 128),(R Z5579 u126 126),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z225,Z3577,(R Z6735 u74 74),Z225⟩,⟨Z1172,Z4588,Z7243,Z1172⟩,⟨Z2062,Z5228,Z2062,Z2062⟩,⟨Z2693,Z5721,Z2693,Z2693⟩⟩,⟨⟨Z546,Z3826,Z6850,Z546⟩,⟨Z1367,(R Z4730 u126 126),Z7418,Z1367⟩,⟨Z2220,(R Z5356 u102 102),Z2220,Z2220⟩,⟨(R u117 Z2833 117),(R Z5814 u126 126),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z719,(R Z4142 u102 102),Z6972,Z719⟩,⟨(R u96 Z1588 96),(R Z5003 u79 79),Z7586,(R u96 Z1588 96)⟩,⟨(R u46 Z2354 46),(R Z5476 u91 91),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z2981 121),Z6046,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z6462,Z35⟩,⟨(R u117 Z1058 117),Z4410,(R Z7132 u74 74),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z5135 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5663 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z328 u79 79),Z3632,Z6754,(R Z328 u79 79)⟩,⟨Z1212,Z4630,Z7280,Z1212⟩,⟨(R u57 Z2099 57),Z5260,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2725 53),(R Z5748 u126 126),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3866,(R Z6892 u74 74),(R u68 Z592 68)⟩,⟨Z1450,(R Z4930 u79 79),Z7446,Z1450⟩,⟨Z2240,(R Z5395 u126 126),Z2240,Z2240⟩,⟨(R Z2881 u64 64),(R Z5841 u126 126),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4194 u91 91),Z7006,(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5020 u79 79),Z7660,(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2402,(R Z5496 u91 91),Z2402,Z2402⟩,⟨(R u121 Z3028 121),(R Z6118 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3463,Z6546,(R u4 Z152 4)⟩,⟨Z1107,(R Z4499 u102 102),Z7179,Z1107⟩,⟨Z2000,(R Z5170 u126 126),Z2000,Z2000⟩,⟨Z2608,(R Z5680 u102 102),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z361 68),Z3706,Z6782,(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z4668 u126 126),Z7311,(R u121 Z1280 121)⟩,⟨Z2138,Z5284,Z2138,Z2138⟩,⟨(R u117 Z2747 117),Z5769,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4050 u79 79),Z6915,(R u14 Z654 14)⟩,⟨Z1498,(R (R Z4955 u79 79) u91 91),Z7469,Z1498⟩,⟨Z2273,Z5416,Z2273,Z2273⟩,⟨(R u57 Z2927 57),(R Z5862 u126 126),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z908,Z4249,(R Z7047 u74 74),Z908⟩,⟨Z1746,(R Z5042 u79 79),Z7754,Z1746⟩,⟨Z2419,(R Z5526 u102 102),Z2419,Z2419⟩,⟨(R u128 Z3089 128),Z6194,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3531,Z6682,(R u68 Z171 68)⟩,⟨Z1128,(R Z4546 u126 126),Z7206,Z1128⟩,⟨Z2025,(R Z5196 u102 102),Z2025,Z2025⟩,⟨Z2660,(R (R Z5700 u102 102) u126 126),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),Z3761,Z6809,(R u65 Z428 65)⟩,⟨(R Z1337 u74 74),(R Z4704 u126 126),Z7364,(R Z1337 u74 74)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5311,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u53 Z2763 53),Z5787,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4095 u79 79),Z6937,(R u46 (R u14 Z670 14) 46)⟩,⟨(R u96 Z1537 96),(R Z4973 u79 79),Z7513,(R u96 Z1537 96)⟩,⟨Z2295,(R (R (R Z5452 u91 91) u102 102) u126 126),Z2295,Z2295⟩,⟨(R u121 Z2944 121),Z5982,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z967 u91 91),Z4310,(R Z7071 u74 74),(R Z967 u91 91)⟩,⟨Z1805,Z5065,Z7824,Z1805⟩,⟨(R Z2451 u79 79),(R Z5549 u126 126),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3211,Z6286,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u96 Z3309 96) 128),Z6394,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z4367 u91 91),(R Z7108 u74 74),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5104,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2490 128),Z5585,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3583,(R Z6739 u74 74),(R Z275 u78 78)⟩,⟨Z1179,Z4596,Z7251,Z1179⟩,⟨Z2073,Z5234,Z2073,Z2073⟩,⟨Z2697,Z5726,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z555 4),Z3830,Z6871,(R u4 Z555 4)⟩,⟨Z1404,(R (R Z4909 u79 79) u102 102),Z7425,Z1404⟩,⟨Z2224,Z5366,Z2224,Z2224⟩,⟨(R u117 Z2843 117),Z5822,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z723,Z4152,Z6982,Z723⟩,⟨(R u96 Z1637 96),(R Z5008 u79 79),Z7618,(R u96 Z1637 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5481 u91 91),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z3000 57),Z6062,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3386,Z6471,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z4418,(R Z7140 u74 74),(R u117 Z1065 117)⟩,⟨Z1931,(R Z5146 u126 126),Z1931,Z1931⟩,⟨Z2581,(R Z5667 u102 102),Z2581,Z2581⟩⟩,⟨⟨(R Z333 u79 79),Z3641,Z6764,(R Z333 u79 79)⟩,⟨(R u96 Z1219 96),(R Z4641 u126 126),Z7290,(R u96 Z1219 96)⟩,⟨(R u121 Z2112 121),Z5267,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2732 53),Z5754,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z603 14),Z3875,(R Z6898 u74 74),(R u14 Z603 14)⟩,⟨Z1472,(R Z4936 u79 79),Z7451,Z1472⟩,⟨Z2245,(R Z5401 u126 126),Z2245,Z2245⟩,⟨(R u128 Z2896 128),Z5846,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4209,Z7013,(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R (R Z5027 u79 79) u126 126),Z7675,(R u1 Z1668 1)⟩,⟨Z2406,(R (R Z5501 u91 91) u126 126),Z2406,Z2406⟩,⟨(R Z3050 u91 91),(R Z6134 u74 74),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3488,Z6592,(R u4 Z157 4)⟩,⟨Z1114,(R (R Z4507 u102 102) u126 126),Z7186,Z1114⟩,⟨Z2004,Z5177,Z2004,Z2004⟩,⟨Z2613,(R Z5686 u102 102),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z371 68),Z3721,Z6787,(R u68 Z371 68)⟩,⟨Z1300,Z4678,Z7333,Z1300⟩,⟨(R u46 Z2147 46),Z5291,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2751 117),Z5773,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4062 u79 79) u91 91),Z6921,(R u14 Z658 14)⟩,⟨(R u14 Z1506 14),(R (R Z4959 u79 79) u91 91),Z7476,(R u14 Z1506 14)⟩,⟨Z2278,(R Z5423 u91 91),Z2278,Z2278⟩,⟨(R u121 Z2932 121),Z5867,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z915,(R Z4254 u91 91),(R Z7056 u74 74),Z915⟩,⟨Z1762,(R Z5048 u79 79),Z7782,Z1762⟩,⟨Z2428,(R (R Z5530 u102 102) u126 126),Z2428,Z2428⟩,⟨(R u128 Z3096 128),Z6222,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨Z175,Z3540,Z6718,Z175⟩,⟨Z1134,Z4556,Z7220,Z1134⟩,⟨Z2029,(R Z5206 u126 126),Z2029,Z2029⟩,⟨Z2665,(R (R Z5705 u102 102) u126 126),Z2665,Z2665⟩⟩,⟨⟨(R u14 Z459 14),Z3778,Z6820,(R u14 Z459 14)⟩,⟨Z1343,Z4708,Z7380,Z1343⟩,⟨Z2194,(R (R Z5325 u91 91) u126 126),Z2194,Z2194⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z5794 u126 126),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨Z707,(R Z4105 u79 79),Z6943,Z707⟩,⟨Z1565,(R Z4978 u79 79),Z7522,Z1565⟩,⟨Z2334,(R Z5457 u91 91),Z2334,Z2334⟩,⟨(R u57 Z2948 57),Z5994,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4322 u91 91) u102 102),(R Z7075 u74 74),(R u4 Z973 4)⟩,⟨Z1815,Z5072,Z7840,Z1815⟩,⟨(R u46 Z2455 46),(R Z5557 u126 126),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R Z3234 u64 64),Z6306,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z6414,(R u65 Z26 65)⟩,⟨Z1023,(R Z4375 u102 102),(R Z7118 u74 74),Z1023⟩,⟨(R u68 Z1860 68),(R Z5113 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 Z2500 128),(R Z5655 u102 102),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z281,Z3591,(R Z6743 u74 74),Z281⟩,⟨Z1186,Z4608,Z7259,Z1186⟩,⟨(R Z2079 u102 102),(R Z5250 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2703,Z5734,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z563 4),Z3837,(R Z6884 u74 74),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R Z4920 u79 79),Z7434,(R Z1420 u32 32)⟩,⟨Z2232,Z5375,Z2232,Z2232⟩,⟨(R u117 Z2847 117),Z5831,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z729,Z4170,Z6989,Z729⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5012 u79 79),Z7643,(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u46 Z2362 46),(R Z5485 u91 91),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z3010 57),Z6078,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3417,Z6498,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4478 u102 102),(R Z7150 u74 74),Z1076⟩,⟨(R u46 Z1942 46),Z5153,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2598,(R Z5671 u102 102),Z2598,Z2598⟩⟩,⟨⟨(R u4 Z340 4),Z3649,Z6769,(R u4 Z340 4)⟩,⟨Z1235,Z4650,Z7298,Z1235⟩,⟨(R u121 Z2121 121),Z5271,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2738 117),Z5758,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z645,Z3880,Z6905,Z645⟩,⟨Z1479,(R Z4942 u79 79),Z7456,Z1479⟩,⟨Z2256,(R Z5406 u126 126),Z2256,Z2256⟩,⟨(R u128 Z2905 128),(R Z5852 u126 126),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z885,Z4220,Z7028,Z885⟩,⟨(R u65 Z1698 65),(R Z5032 u79 79),Z7699,(R u65 Z1698 65)⟩,⟨Z2410,(R (R Z5506 u91 91) u126 126),Z2410,Z2410⟩,⟨(R Z3073 u64 64),(R Z6150 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3495,Z6630,(R u68 Z163 68)⟩,⟨Z1120,Z4518,Z7191,Z1120⟩,⟨Z2010,Z5186,Z2010,Z2010⟩,⟨Z2637,(R Z5690 u102 102),Z2637,Z2637⟩⟩,⟨⟨(R u68 Z378 68),Z3729,Z6794,(R u68 Z378 68)⟩,⟨Z1310,Z4689,Z7343,Z1310⟩,⟨(R u46 Z2154 46),(R Z5296 u126 126),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u53 Z2755 53),(R Z5777 u126 126),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4080 u79 79),Z6927,(R u46 (R u14 Z662 14) 46)⟩,⟨(R u14 Z1510 14),(R (R (R Z4964 u79 79) u91 91) u126 126),Z7486,(R u14 Z1510 14)⟩,⟨Z2282,(R Z5430 u91 91),Z2282,Z2282⟩,⟨(R u121 Z2936 121),(R Z5872 u126 126),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z938,Z4286,(R Z7061 u74 74),Z938⟩,⟨Z1770,(R Z5053 u79 79),Z7797,Z1770⟩,⟨Z2433,Z5538,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6254,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3550,Z6724,(R u65 Z206 65)⟩,⟨Z1146,Z4570,Z7228,Z1146⟩,⟨Z2035,(R Z5212 u91 91),Z2035,Z2035⟩,⟨Z2669,Z5709,Z2669,Z2669⟩⟩,⟨⟨Z514,Z3787,Z6830,Z514⟩,⟨Z1348,(R Z4722 u126 126),Z7400,Z1348⟩,⟨Z2207,Z5332,Z2207,Z2207⟩,⟨(R u53 Z2809 53),Z5798,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z711,(R (R Z4113 u79 79) u126 126),Z6952,Z711⟩,⟨Z1569,(R (R Z4994 u79 79) u102 102),Z7540,Z1569⟩,⟨(R Z2345 u110 110),(R Z5465 u91 91),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z2952 57),Z6010,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4338 u91 91),(R Z7080 u74 74),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5079,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2461,(R Z5564 u126 126),Z2461,Z2461⟩,⟨(R u128 Z3243 128),Z6318,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3295 128),Z6342,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z4358 u91 91),(R Z7087 u74 74),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5086 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2472,Z5571,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z214 65),Z3570,(R Z6732 u74 74),(R u65 Z214 65)⟩,⟨Z1161,(R Z4582 u126 126),Z7238,Z1161⟩,⟨Z2053,(R (R Z5220 u91 91) u126 126),Z2053,Z2053⟩,⟨Z2684,(R Z5715 u126 126),Z2684,Z2684⟩⟩,⟨⟨(R Z543 u91 91),Z3803,Z6843,(R Z543 u91 91)⟩,⟨Z1364,Z4727,Z7413,Z1364⟩,⟨Z2215,(R Z5352 u102 102),Z2215,Z2215⟩,⟨(R u53 Z2820 53),(R Z5809 u126 126),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z716,Z4126,Z6965,Z716⟩,⟨(R Z1574 u32 32),(R (R (R Z5000 u79 79) u102 102) u126 126),Z7578,(R Z1574 u32 32)⟩,⟨(R u46 Z2351 46),(R (R Z5471 u91 91) u126 126),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z2975 121),Z6038,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z6450,(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z4394,(R Z7126 u74 74),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z5131 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5660 u102 102),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z310,Z3606,Z6751,Z310⟩,⟨(R Z1207 u32 32),Z4620,Z7272,(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R (R Z5256 u102 102) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2717,(R Z5741 u126 126),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z581 68),Z3860,(R Z6889 u74 74),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),(R Z4926 u79 79),Z7441,(R u96 Z1439 96)⟩,⟨Z2237,Z5386,Z2237,Z2237⟩,⟨Z2875,(R Z5837 u126 126),Z2875,Z2875⟩⟩,⟨⟨(R Z783 u32 32),(R Z4184 u126 126),Z7001,(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5017 u79 79),Z7654,(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R (R Z5492 u91 91) u126 126),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u57 Z3015 57),(R Z6106 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,Z6534,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z4488 u102 102),Z7173,Z1098⟩,⟨Z1986,Z5165,Z1986,Z1986⟩,⟨Z2605,(R Z5676 u102 102),Z2605,Z2605⟩⟩,⟨⟨(R u4 Z351 4),Z3686,Z6777,(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z4665 u126 126),Z7305,(R u121 Z1270 121)⟩,⟨Z2131,Z5278,Z2131,Z2131⟩,⟨(R u117 Z2743 117),Z5765,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3885,Z6911,(R Z650 u78 78)⟩,⟨Z1495,(R Z4951 u79 79),Z7463,Z1495⟩,⟨Z2270,(R Z5413 u126 126),Z2270,Z2270⟩,⟨(R u57 Z2920 57),Z5859,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z897,Z4242,(R Z7042 u74 74),Z897⟩,⟨Z1734,(R Z5038 u79 79),Z7736,Z1734⟩,⟨Z2416,(R Z5523 u102 102),Z2416,Z2416⟩,⟨(R u128 Z3084 128),Z6178,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3527,Z6662,(R u68 Z168 68)⟩,⟨Z1125,Z4538,Z7197,Z1125⟩,⟨Z2021,(R Z5192 u126 126),Z2021,Z2021⟩,⟨Z2647,(R (R Z5696 u102 102) u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z402 1),Z3741,Z6803,(R u1 Z402 1)⟩,⟨Z1329,Z4696,Z7359,Z1329⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z5308 u126 126),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u53 Z2760 53),(R Z5784 u126 126),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4092 u79 79),Z6934,(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 Z1527 96),(R Z4970 u79 79),Z7506,(R u96 Z1527 96)⟩,⟨Z2292,(R (R Z5448 u91 91) u102 102),Z2292,Z2292⟩,⟨(R u121 Z2941 121),Z5970,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z956,(R Z4306 u126 126),(R Z7068 u74 74),Z956⟩,⟨Z1793,Z5059,Z7818,Z1793⟩,⟨Z2444,Z5545,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6274,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u96 Z3300 96) 128),Z6362,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R Z4364 u91 91) u126 126),(R Z7096 u74 74),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R (R Z5100 u91 91) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2487,(R Z5582 u126 126),Z2487,Z2487⟩⟩,⟨⟨Z228,Z3579,(R Z6736 u74 74),Z228⟩,⟨Z1176,Z4590,Z7245,Z1176⟩,⟨Z2064,Z5231,Z2064,Z2064⟩,⟨Z2694,Z5722,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z548 4),Z3827,Z6851,(R u4 Z548 4)⟩,⟨Z1394,(R Z4732 u126 126),Z7421,Z1394⟩,⟨Z2221,(R Z5359 u102 102),Z2221,Z2221⟩,⟨(R u117 Z2834 117),(R Z5816 u126 126),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z720,Z4146,Z6973,Z720⟩,⟨Z1594,(R Z5005 u79 79),Z7588,Z1594⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5478 u91 91),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 Z2982 121),Z6050,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,Z6466,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4414 u126 126),(R Z7134 u74 74),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R (R Z5136 u102 102) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2560,(R Z5664 u102 102),Z2560,Z2560⟩⟩,⟨⟨(R Z329 u79 79),Z3633,Z6755,(R Z329 u79 79)⟩,⟨(R u96 Z1213 96),Z4634,Z7281,(R u96 Z1213 96)⟩,⟨(R u57 Z2100 57),Z5261,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2726 53),(R Z5750 u126 126),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z595 u74 74),Z3868,(R Z6894 u74 74),(R Z595 u74 74)⟩,⟨Z1469,(R Z4933 u79 79),Z7447,Z1469⟩,⟨Z2241,Z5396,Z2241,Z2241⟩,⟨(R Z2883 u64 64),Z5842,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4196 u91 91),Z7007,(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5021 u79 79),Z7665,(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2403,(R (R Z5497 u91 91) u126 126),Z2403,Z2403⟩,⟨(R u121 Z3036 121),(R Z6122 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3465,Z6562,(R u4 Z153 4)⟩,⟨Z1108,(R Z4502 u102 102),Z7182,Z1108⟩,⟨Z2001,Z5173,Z2001,Z2001⟩,⟨Z2609,(R Z5683 u102 102),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z365 68),Z3716,Z6783,(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),Z4670,Z7320,(R Z1282 u91 91)⟩,⟨Z2140,Z5285,Z2140,Z2140⟩,⟨(R u117 Z2748 117),Z5770,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4054 u79 79),Z6917,(R u14 Z655 14)⟩,⟨Z1499,(R (R Z4956 u79 79) u91 91),Z7471,Z1499⟩,⟨Z2274,(R Z5417 u126 126),Z2274,Z2274⟩,⟨(R u57 Z2928 57),(R Z5864 u126 126),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z911,Z4250,(R Z7048 u74 74),Z911⟩,⟨Z1752,(R Z5044 u79 79),Z7760,Z1752⟩,⟨Z2420,(R Z5527 u102 102),Z2420,Z2420⟩,⟨(R u128 Z3090 128),Z6206,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3534,Z6702,(R u68 Z172 68)⟩,⟨Z1129,(R Z4548 u126 126),Z7212,Z1129⟩,⟨Z2026,Z5200,Z2026,Z2026⟩,⟨Z2661,(R Z5702 u102 102),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),Z3763,Z6812,(R u65 Z430 65)⟩,⟨(R Z1338 u74 74),Z4705,Z7365,(R Z1338 u74 74)⟩,⟨Z2189,(R Z5312 u126 126),Z2189,Z2189⟩,⟨(R u117 Z2780 117),(R Z5788 u126 126),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4098 u79 79),Z6939,(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z4975 u79 79),Z7516,(R (R Z1551 u78 78) u126 126)⟩,⟨(R u46 Z2299 46),(R (R Z5453 u91 91) u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2945 121),Z5985,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z968 u91 91),Z4311,(R Z7072 u74 74),(R Z968 u91 91)⟩,⟨Z1808,Z5066,Z7825,Z1808⟩,⟨(R Z2452 u79 79),Z5551,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3231,Z6294,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u96 Z3310 96) 128),Z6402,(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R Z4368 u91 91),(R Z7109 u74 74),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5108,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 Z2497 128),(R Z5586 u126 126),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3585,(R Z6740 u74 74),(R (R Z276 u78 78) u102 102)⟩,⟨Z1180,Z4598,Z7252,Z1180⟩,⟨Z2076,(R Z5247 u102 102),Z2076,Z2076⟩,⟨Z2698,Z5728,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z557 4),Z3832,Z6872,(R u4 Z557 4)⟩,⟨Z1410,(R Z4911 u79 79),Z7428,Z1410⟩,⟨Z2225,Z5367,Z2225,Z2225⟩,⟨(R u117 Z2844 117),Z5823,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z724,Z4154,Z6983,Z724⟩,⟨(R u96 Z1638 96),(R Z5009 u79 79),Z7634,(R u96 Z1638 96)⟩,⟨(R u46 Z2359 46),(R Z5482 u91 91),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 Z3001 57),Z6066,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3412,Z6474,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4470 u102 102),(R Z7142 u74 74),(R u117 Z1067 117)⟩,⟨(R u46 Z1935 46),Z5149,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2582,(R Z5668 u102 102),Z2582,Z2582⟩⟩,⟨⟨Z334,Z3642,Z6766,Z334⟩,⟨(R u96 Z1222 96),(R Z4642 u126 126),Z7295,(R u96 Z1222 96)⟩,⟨(R u121 Z2115 121),Z5268,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2735 53),Z5755,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z609 14),Z3876,Z6901,(R u14 Z609 14)⟩,⟨Z1473,(R (R Z4937 u79 79) u91 91),Z7453,Z1473⟩,⟨Z2248,Z5402,Z2248,Z2248⟩,⟨(R u128 Z2899 128),(R Z5848 u126 126),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4212,Z7019,(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5028 u79 79),Z7688,(R u65 Z1689 65)⟩,⟨Z2407,(R Z5502 u91 91),Z2407,Z2407⟩,⟨Z3052,(R Z6138 u74 74),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3489,Z6594,(R u4 Z158 4)⟩,⟨Z1116,(R (R Z4508 u102 102) u126 126),Z7188,Z1116⟩,⟨Z2007,(R Z5181 u126 126),Z2007,Z2007⟩,⟨Z2623,(R Z5687 u102 102),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z372 68),Z3724,Z6788,(R u68 Z372 68)⟩,⟨Z1302,Z4682,Z7334,Z1302⟩,⟨(R u46 Z2148 46),Z5293,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u117 Z2752 117),Z5774,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4066 u79 79),Z6922,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1507,(R (R Z4960 u79 79) u91 91),Z7477,Z1507⟩,⟨Z2279,(R Z5424 u91 91),Z2279,Z2279⟩,⟨(R u121 Z2933 121),(R Z5868 u126 126),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z916,(R Z4266 u102 102),(R Z7057 u74 74),Z916⟩,⟨(R Z1763 u102 102),(R (R Z5049 u79 79) u126 126),Z7784,(R Z1763 u102 102)⟩,⟨Z2429,(R Z5531 u102 102),Z2429,Z2429⟩,⟨(R u128 Z3097 128),Z6226,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3542,Z6719,(R u1 Z176 1)⟩,⟨Z1135,Z4558,Z7221,Z1135⟩,⟨Z2030,Z5207,Z2030,Z2030⟩,⟨Z2666,(R Z5706 u102 102),Z2666,Z2666⟩⟩,⟨⟨Z464,Z3780,Z6823,Z464⟩,⟨Z1344,(R Z4714 u126 126),Z7383,Z1344⟩,⟨Z2196,(R Z5326 u91 91),Z2196,Z2196⟩,⟨Z2806,Z5795,Z2806,Z2806⟩⟩,⟨⟨Z708,(R Z4106 u79 79),Z6944,Z708⟩,⟨Z1566,(R (R Z4991 u79 79) u102 102),Z7525,Z1566⟩,⟨Z2336,(R Z5461 u91 91),Z2336,Z2336⟩,⟨(R u57 Z2949 57),Z5998,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4328 u91 91),(R Z7076 u74 74),(R u4 Z976 4)⟩,⟨Z1816,Z5074,Z1816,Z1816⟩,⟨(R u46 Z2456 46),Z5559,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R Z3235 u64 64),Z6310,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3331,Z6425,(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4378,(R Z7119 u74 74),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5114,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2502 u110 110),(R Z5656 u102 102),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z301,Z3593,(R Z6745 u74 74),Z301⟩,⟨Z1189,Z4610,Z7260,Z1189⟩,⟨(R Z2080 u102 102),(R Z5251 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2713,(R Z5736 u126 126),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z564 4),Z3841,(R Z6885 u74 74),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R Z4921 u79 79),Z7435,(R u96 Z1431 96)⟩,⟨Z2233,Z5376,Z2233,Z2233⟩,⟨(R u117 Z2848 117),(R Z5833 u126 126),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z730,Z4174,Z6992,Z730⟩,⟨(R u96 Z1644 96),(R Z5013 u79 79),Z7645,(R u96 Z1644 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z5486 u91 91) u126 126),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 Z3011 57),Z6082,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3418,Z6501,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z4480 u102 102),(R Z7158 u74 74),Z1087⟩,⟨Z1947,Z5154,Z1947,Z1947⟩,⟨Z2599,(R Z5672 u102 102),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z341 4),Z3651,Z6770,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z4657,Z7300,(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5273,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2739 117),(R Z5759 u126 126),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3881,Z6906,(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,(R Z4945 u79 79),Z7458,Z1481⟩,⟨Z2264,Z5407,Z2264,Z2264⟩,⟨Z2908,Z5854,Z2908,Z2908⟩⟩,⟨⟨Z887,Z4226,Z7034,Z887⟩,⟨(R u65 Z1700 65),(R Z5033 u79 79),Z7703,(R u65 Z1700 65)⟩,⟨Z2411,(R Z5507 u91 91),Z2411,Z2411⟩,⟨(R Z3074 u64 64),(R Z6158 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3498,Z6634,(R u68 Z164 68)⟩,⟨Z1121,Z4520,Z7192,Z1121⟩,⟨Z2011,(R Z5188 u126 126),Z2011,Z2011⟩,⟨Z2639,(R (R Z5691 u102 102) u126 126),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z379 68),Z3730,Z6795,(R u68 Z379 68)⟩,⟨Z1311,Z4690,Z7344,Z1311⟩,⟨Z2164,Z5297,Z2164,Z2164⟩,⟨(R u53 Z2756 53),Z5778,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4082 u79 79),Z6929,(R u14 Z663 14)⟩,⟨(R u14 Z1517 14),(R (R Z4965 u79 79) u91 91),Z7492,(R u14 Z1517 14)⟩,⟨Z2284,(R (R Z5443 u91 91) u102 102),Z2284,Z2284⟩,⟨(R u121 Z2937 121),Z5954,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z940,Z4290,(R Z7062 u74 74),Z940⟩,⟨Z1782,(R (R Z5054 u79 79) u126 126),Z7798,Z1782⟩,⟨Z2435,Z5539,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6257,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3551,Z6725,(R u65 Z207 65)⟩,⟨Z1151,Z4574,Z7229,Z1151⟩,⟨Z2038,(R Z5213 u91 91),Z2038,Z2038⟩,⟨Z2671,Z5710,Z2671,Z2671⟩⟩,⟨⟨Z515,Z3789,Z6831,Z515⟩,⟨Z1349,(R Z4723 u126 126),Z7402,Z1349⟩,⟨Z2208,Z5333,Z2208,Z2208⟩,⟨(R u53 Z2810 53),(R Z5800 u126 126),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z712,(R (R Z4114 u79 79) u126 126),Z6953,Z712⟩,⟨Z1570,(R (R Z4995 u79 79) u102 102),Z7567,Z1570⟩,⟨(R Z2346 u110 110),(R Z5466 u91 91),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z2953 57),Z6018,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4342 u91 91),(R Z7083 u74 74),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z5080,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2463,Z5565,Z2463,Z2463⟩,⟨(R u128 Z3244 128),Z6322,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36285 ok36285)
