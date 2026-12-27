import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s40725 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17114783959) (lf 6789122473134578204686) (lf 90117)) (node (lf 2080595991) (lf 229381) (lf 2080595991) (lf 2080595991)) (node (lf 9224227824150619963546) (lf 16912449564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 972895731106496662) (lf 1022425976460066828) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1253521) (lf 3547567) (lf 990896381558767636) (lf 1253521)) (node (lf 10847144904496058220550) (lf 1080959577006932014) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12416589985) (lf 125355869110316) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 1022420479841370138) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3473717) (lf 1044956070164627482) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 1135020364721520718) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 7896134307331279798330) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022425979412856888) (lf 909355) (lf 909355))) (node (node (lf 3825475609) (lf 3408231) (lf 8560136023695180660784) (lf 3825475609)) (node (lf 33538930286629) (lf 1080989263820882020) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405666967695) (lf 1117019159478976596) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 5903651734897633214476) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597573) (lf 136905641238745) (lf 990900779202691086) (lf 1597573)) (node (lf 105014031999119) (lf 927828393583034398) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 6641611579735509680158) (lf 12685107373) (lf 12685107373)) (node (lf 136903762043033) (lf 1022424877082640398) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 11476770955) (lf 3326223) (lf 7305631311597431685142) (lf 11476770955)) (node (lf 3825541157) (lf 12080021511) (lf 3825541157) (lf 3825541157)) (node (lf 55531042021443) (lf 7896134300734210031662) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 1022420480244023328) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1204243) (lf 3277117) (lf 7010591498306157215776) (lf 1204243)) (node (lf 97318524510351) (lf 981902375437156438) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 9372062984415078187066) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 1044959920737026108) (lf 2056395) (lf 2056395))) (node (node (lf 32437539397651) (lf 3482023) (lf 990899682778054716) (lf 32437539397651)) (node (lf 1098979476296204436) (lf 783713199668314140) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858316945) (lf 9298239994716249522262) (lf 114912858316945) (lf 114912858316945)) (node (lf 974947) (lf 7010501415318493364236) (lf 974947) (lf 974947)))) (node (node (node (lf 1155205) (lf 14020088513050675347516) (lf 6789122476433113088020) (lf 1155205)) (node (lf 88521290481808) (lf 1134993976576671774) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819325103) (lf 119857371365406) (lf 12819325103) (lf 12819325103)) (node (lf 1126020317460381850) (lf 855765299705135124) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 81000834017446539126980612) (lf 3490077) (lf 990895282181341206) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 102263507550266) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 9372062977818008420398) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1022420480512458788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83417800140907063963435012) (lf 3457357) (lf 7969876233336327274528) (lf 83417800140907063963435012)) (node (lf 62125695688749) (lf 14630838362) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124496039062568972) (lf 963883575726997582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 1022435876628267088) (lf 16175177933) (lf 16175177933))) (node (node (lf 837756402512576650) (lf 3219847) (lf 8560262142076933308496) (lf 837756402512576650)) (node (lf 1405154423310975000) (lf 837768490630152220) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107619411) (lf 136354877866086) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 7969849200743446724620) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598021) (lf 2089213) (lf 7010555462912068419604) (lf 598021)) (node (lf 88255274378863047984037892) (lf 1080958477495304236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 783720898799976492) (lf 17114325167) (lf 17114325167)) (node (lf 8523472927) (lf 1022420479572934678) (lf 8523472927) (lf 8523472927))) (node (node (lf 96217938927759) (lf 3375405) (lf 6936768489915630878746) (lf 96217938927759)) (node (lf 24741897609229) (lf 981896877879017548) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489772093574) (lf 131953475846196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388489) (lf 1044959919260631078) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671562903) (lf 3359067) (lf 7010609514903689986084) (lf 10671562903)) (node (lf 11879686313) (lf 16107044871) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 9150666037728258162766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 990869992742436876) (lf 8523735119) (lf 8523735119))) (node (node (lf 10478020867438799962124) (lf 131950321729543) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638710399027) (lf 1026933971449659420) (lf 34638710399027) (lf 34638710399027)) (node (lf 12544308436063486509076) (lf 9372063014101892137072) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712114357) (lf 5682272792713718054926) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 155655) (lf 2023639) (lf 7674566188674247294990) (lf 155655)) (node (lf 34636696838159) (lf 125353251864604) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504365) (lf 1117018059967332380) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108003719927611542) (lf 124809334849548) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1646745) (lf 3227913) (lf 990906277163565076) (lf 1646745)) (node (lf 15503532199) (lf 1135002772669693998) (lf 15503532199) (lf 15503532199)) (node (lf 855787295642878112) (lf 138550008840236) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 134705812644005) (lf 1022424877887946778) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436219409) (lf 3211577) (lf 990882088712699936) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 117656670355540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 1144016568389894202) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 138003474743352) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805780631) (lf 3178857) (lf 7010609525898806263864) (lf 10805780631)) (node (lf 93091568025198314593337380) (lf 1135033558995271782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781587041621250719886) (lf 125358687682646) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194345) (lf 7305604284502109274124) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1204363) (lf 136904835801273) (lf 6936651393026784149524) (lf 1204363)) (node (lf 855771900802187406) (lf 963857190602063902) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685058221) (lf 8412526032412612132894) (lf 12685058221) (lf 12685058221)) (node (lf 1117012018962432152) (lf 124809334865934) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 13624270987) (lf 3277077) (lf 8560009908611962896406) (lf 13624270987)) (node (lf 7046897705) (lf 1035926877187244039) (lf 7046897705) (lf 7046897705)) (node (lf 97926090784102505085681668) (lf 11677630510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1130507970812559392) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10134659219) (lf 3547567) (lf 8560118000500578123808) (lf 10134659219)) (node (lf 96218744414351) (lf 14362402902) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893198019) (lf 117661435084876) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 124809335259198) (lf 1941613) (lf 1941613))) (node (node (lf 50031738707987) (lf 3424627) (lf 1044956072446328892) (lf 50031738707987)) (node (lf 12416508055) (lf 1026907583170199580) (lf 12416508055) (lf 12416508055)) (node (lf 132505178579089) (lf 131956025983066) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091)))) (node (node (node (lf 122887) (lf 16980549853) (lf 7969714097152671875092) (lf 122887)) (node (lf 11208532131) (lf 810742499852582956) (lf 11208532131) (lf 11208532131)) (node (lf 1564831) (lf 126454441230366) (lf 1564831) (lf 1564831)) (node (lf 138553297944780) (lf 972858890016981012) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 774698310208405636) (lf 3244321) (lf 1044956069896192022) (lf 774698310208405636)) (node (lf 3959775243) (lf 12483338298) (lf 3959775243) (lf 3959775243)) (node (lf 113812943986883) (lf 9297996781644673400884) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454227497) (lf 1022431475628900388) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 810731505810817156) (lf 3244369) (lf 990906277968871456) (lf 810731505810817156)) (node (lf 62125695672337) (lf 1117012563281772634) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793849485) (lf 8486466157483194499150) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 120960775381080) (lf 15906676909) (lf 15906676909))) (node (node (lf 981886983751221386) (lf 3441021) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289616048152) (lf 1035926877187244060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14698569923) (lf 138554572243056) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 990906276626694156) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 335897) (lf 2072825) (lf 7674674278363839266836) (lf 335897)) (node (lf 125905692565667) (lf 1135001673158066220) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819341473) (lf 9297969755648862617644) (lf 12819341473) (lf 12819341473)) (node (lf 827491) (lf 1022431474689376278) (lf 827491) (lf 827491))) (node (node (lf 113811198828687) (lf 3522861) (lf 7010591495007622332442) (lf 113811198828687)) (node (lf 33538124849165) (lf 1135019264605519877) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 8486529193584326639668) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 882802290632196144) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118208171532435) (lf 3490139) (lf 6789194543922755797030) (lf 118208171532435)) (node (lf 16174686353) (lf 16643981319) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 1117010363385823316) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 6493920523659648335884) (lf 17114734831) (lf 17114734831))) (node (node (lf 18144022454295) (lf 98959536390149) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576115739) (lf 117653516222492) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401671) (lf 1022398488668962828) (lf 5973401671) (lf 5973401671)) (node (lf 1135043461982748852) (lf 7010438366023221690382) (lf 1135043461982748852) (lf 1135043461982748852))))) (node (node (node (node (lf 286731) (lf 13872496543863466164312) (lf 6936723447322287325198) (lf 286731)) (node (lf 88521357615255) (lf 139646903238684) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 1144040757645852700) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882121) (lf 1022401787338113038) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1006739467) (lf 3195149) (lf 6936669408524805292054) (lf 1006739467)) (node (lf 15503581351) (lf 918833285130780677) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 9372062976718496792620) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 124809334964250) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14026940559) (lf 3359035) (lf 8560036935707285307424) (lf 14026940559)) (node (lf 34637904994343) (lf 688135) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 1022425979681292348) (lf 1941707) (lf 1941707))) (node (node (lf 12416393365) (lf 3391851) (lf 990910677626060856) (lf 12416393365)) (node (lf 103916265447589) (lf 1144046255673950320) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 138552827412566) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 6936696424625011425292) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1597587) (lf 1007707) (lf 5903651739295679725588) (lf 1597587)) (node (lf 18144022470673) (lf 10603446277) (lf 18144022470673) (lf 18144022470673)) (node (lf 1135011022429913260) (lf 8412553054010376405022) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6107521051) (lf 1022405086275698708) (lf 6107521051) (lf 6107521051))) (node (node (lf 1155085) (lf 3227927) (lf 7305658333195195957270) (lf 1155085)) (node (lf 15637749927) (lf 1135006071070359604) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 125356003328046) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 972865487086747680) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3342661) (lf 990895282852429856) (lf 14161207443)) (node (lf 131404458745999) (lf 1117010364258517078) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698504331) (lf 136353133035596) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 1022431477776384068) (lf 7584194605) (lf 7584194605))) (node (node (lf 85232590957989897477251082) (lf 3252619) (lf 8560181070686570725444) (lf 85232590957989897477251082)) (node (lf 104465954029718) (lf 810742494416699420) (lf 104465954029718) (lf 104465954029718)) (node (lf 1080978823360118928) (lf 8486529214475047567450) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023669) (lf 7010591487311040937996) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1171591) (lf 9335178535360133824700) (lf 6789140490831622602772) (lf 1171591)) (node (lf 1351717) (lf 918828890909671468) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 139648580960286) (lf 17114325151) (lf 17114325151)) (node (lf 8523571287) (lf 138003474448404) (lf 8523571287) (lf 8523571287))) (node (node (lf 918828891648401540) (lf 3195173) (lf 7305631313796454940698) (lf 918828891648401540)) (node (lf 11611234443) (lf 1080966172666970117) (lf 11611234443) (lf 11611234443)) (node (lf 127007486189767) (lf 963869282075836468) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205487591464) (lf 1022413883576811558) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 98966248267908) (lf 3391829) (lf 1044956070567280672) (lf 98966248267908)) (node (lf 11216124826914795094032) (lf 15301910628) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510062301325) (lf 126457662455886) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007367613317292) (lf 138004280344680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15944730714125) (lf 3359103) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 1144013269854748700) (lf 1515673) (lf 1515673)) (node (lf 48933972369429) (lf 139654889193596) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 5682263785514463297550) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1187975) (lf 3162371) (lf 7010609506107596963860) (lf 1187975)) (node (lf 125906229502117) (lf 918829990421299246) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564849) (lf 9371783753541599313964) (lf 1564849) (lf 1564849)) (node (lf 1876195) (lf 1044959918186889238) (lf 1876195) (lf 1876195))) (node (node (lf 7600842271574581174406) (lf 3522863) (lf 7969840201240773361690) (lf 7600842271574581174406)) (node (lf 97318390292621) (lf 963883578881130574) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 8855473082258443518004) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 972874283179769904) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3318163) (lf 7010609516003201613862) (lf 1253401)) (node (lf 3557187603) (lf 16912449543) (lf 3557187603) (lf 3557187603)) (node (lf 5436465167) (lf 16107044948) (lf 5436465167) (lf 5436465167)) (node (lf 16040911055) (lf 7969660049559096819724) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022421519) (lf 102258473926661) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 1035945568885194780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5839052823) (lf 1022407284762116108) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 6051225688587089690638) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130793) (lf 7674638246268285353998) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 783713205641134110) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 6641602572536254922782) (lf 68723570810909) (lf 68723570810909)) (node (lf 12691760790363645214744) (lf 1022413881966198798) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 2885902347) (lf 3162383) (lf 6493974572352735019030) (lf 2885902347)) (node (lf 3288670247) (lf 963869285229969460) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 9371756733043346669614) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 3506491) (lf 7674638256163890004000) (lf 11879587985)) (node (lf 91277957943850287122169894) (lf 131950321729620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302214723) (lf 138550948364346) (lf 5302214723) (lf 5302214723)) (node (lf 1958091) (lf 120958896332860) (lf 1958091) (lf 1958091))) (node (node (lf 14564139161) (lf 3375473) (lf 7674701321951836094524) (lf 14564139161)) (node (lf 103915996881045) (lf 1144050653854679160) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226540187664) (lf 9150611998930776129622) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974965) (lf 990879888347234316) (lf 974965) (lf 974965)))) (node (node (node (lf 106501) (lf 2056411) (lf 7969687075554907602964) (lf 106501)) (node (lf 1297054836638023696) (lf 1026907585385365534) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 113260301500446) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126020867820241098) (lf 1022413882368851988) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 42333143965709) (lf 3162395) (lf 7231970436092025864214) (lf 42333143965709)) (node (lf 12416589993) (lf 918836583665713157) (lf 12416589993) (lf 12416589993)) (node (lf 1026930679425286276) (lf 138550143057966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 1044959918857977888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46731190509587) (lf 3293511) (lf 7674701306558673305632) (lf 46731190509587)) (node (lf 8781505959783715651726) (lf 1144031962157006934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 8855464088253328293964) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1022431477910601798) (lf 8389501005) (lf 8389501005))) (node (node (lf 120407194820747) (lf 3449251) (lf 1044956072983199812) (lf 120407194820747)) (node (lf 135252682260630) (lf 1116987273641295900) (lf 135252682260630) (lf 135252682260630)) (node (lf 5839167571) (lf 136354743648356) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 7969840193544191967244) (lf 2056439) (lf 2056439)))) (node (node (node (lf 57349) (lf 14093884496544902529086) (lf 990882087907393556) (lf 57349)) (node (lf 55528357437477) (lf 981879285692973100) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911243935) (lf 9150620975343705309214) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523571231) (lf 1022407285433204758) (lf 8523571231) (lf 8523571231))) (node (node (lf 81604190059559036492267526) (lf 3162407) (lf 7010501423015074758682) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 1135009369739460666) (lf 12550758563) (lf 12550758563)) (node (lf 127008023109831) (lf 117659824472116) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1022424878693253158) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10256777027746147745798) (lf 3424599) (lf 8560081973902582349860) (lf 10256777027746147745798)) (node (lf 132503030849709) (lf 15435874311) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886822541) (lf 139651802185806) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 6789041407241773760524) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537319477269) (lf 3473791) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622837) (lf 1026932871938015260) (lf 16711622837) (lf 16711622837)) (node (lf 12544182333624451366932) (lf 9372081021903331885156) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564533) (lf 6936642382528994508814) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1187973) (lf 3326211) (lf 8560136008302017871892) (lf 1187973)) (node (lf 8412526040113556504708) (lf 981880385204600878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548473) (lf 9298086849239174463532) (lf 1548473) (lf 1548473)) (node (lf 1876069) (lf 1022408385213284378) (lf 1876069) (lf 1876069))) (node (node (lf 2214731791) (lf 3309873) (lf 990899680496353306) (lf 2214731791)) (node (lf 97318390243469) (lf 13825515598) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 9298239976024551850036) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 1044959919931719728) (lf 893003) (lf 893003))) (node (node (lf 5972893719) (lf 3424613) (lf 7231970450385677025328) (lf 5972893719)) (node (lf 1482805) (lf 17046683655) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 1035953265466703956) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 5903633720499123699724) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214846479) (lf 112155286536199) (lf 2214846479) (lf 2214846479)) (node (lf 105016045559963) (lf 15301640220) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415303) (lf 846753702403866636) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 8559982882616152113166) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 155653) (lf 2089207) (lf 6936696425724523053070) (lf 155653)) (node (lf 34636696870927) (lf 1089564) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126003273486385306) (lf 17046683676) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1108004270019068054) (lf 1022431474018287628) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1384593) (lf 3383707) (lf 8560145015501272629268) (lf 1384593)) (node (lf 10847144907794660253702) (lf 1080959577141149742) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1515697) (lf 126455380754476) (lf 1515697) (lf 1515697)) (node (lf 107598678076771388835266596) (lf 1130506870898262042) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957261) (lf 3506485) (lf 6789140497428692369440) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 1135020364855738446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 113262180548666) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1022435875017654328) (lf 811083) (lf 811083))) (node (node (lf 5972959257) (lf 3424615) (lf 990906279042613296) (lf 5972959257)) (node (lf 33538930286613) (lf 1117018060839911524) (lf 33538930286613) (lf 33538930286613)) (node (lf 113813078204559) (lf 1117024657037197396) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 6125012663782550487052) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1138823) (lf 16712016089) (lf 990906276760911886) (lf 1138823)) (node (lf 7010483411371519295630) (lf 927828393717252126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091067) (lf 95668115193886) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221000) (lf 1022425976594284558) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 13624254603) (lf 3178773) (lf 7674566193072293806102) (lf 13624254603)) (node (lf 7046766629) (lf 12080701492) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 113261375242286) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 1130506871300915232) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1543675923) (lf 3309885) (lf 7674674284960909033504) (lf 1543675923)) (node (lf 105015240155303) (lf 14362001413) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980291) (lf 9372080998813587701818) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 1022424880303865918) (lf 2056363) (lf 2056363))) (node (node (lf 32437539397643) (lf 3539313) (lf 7969885255928744820796) (lf 32437539397643)) (node (lf 1098981675319459988) (lf 810734797835190300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 132505178595529) (lf 9372062999808240975958) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 990882087370522636) (lf 974931) (lf 974931)))) (node (node (node (lf 1220741) (lf 1711436586065756220) (lf 6936696429023057936404) (lf 1220741)) (node (lf 1335331) (lf 1144001175697211422) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 8412697169198452523038) (lf 12819325087) (lf 12819325087)) (node (lf 139103053766861) (lf 1022424877485293588) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 81000834017453136398098436) (lf 3522845) (lf 8560136009401529499670) (lf 81000834017453136398098436)) (node (lf 3154485291) (lf 963872583764852794) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1022421580024102948) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 83418980732527781374738436) (lf 3490125) (lf 7674737335355692335136) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 1026940570734198874) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124497688531337228) (lf 13825114190) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177901) (lf 120960238510160) (lf 16175177901) (lf 16175177901))) (node (node (lf 981871590588432522) (lf 3375485) (lf 1044956073788506192) (lf 981871590588432522)) (node (lf 1405189058262892568) (lf 98961684070428) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 14698602707) (lf 138553901154406) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 990896381021896716) (lf 1859795) (lf 1859795)))) (node (node (node (lf 204817) (lf 2089209) (lf 7969786154746709934100) (lf 204817)) (node (lf 88255274414891845003001860) (lf 1080958476085460999) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 95669054717996) (lf 17114325151) (lf 17114325151)) (node (lf 1576309353374924830) (lf 1130506870629826582) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 113810124972175) (lf 3440941) (lf 7010555466210603302938) (lf 113810124972175)) (node (lf 33538393350181) (lf 13691297868) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 136351522422836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 1022418282294476848) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118208171548823) (lf 3391835) (lf 8560145024297365651492) (lf 118208171548823)) (node (lf 11879686289) (lf 16107233392) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 14362001492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 5682263784414951669772) (lf 8523735087) (lf 8523735087))) (node (node (lf 10478020865789331144716) (lf 94566925828124) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638710399003) (lf 1035941170838618140) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286727) (lf 2039929) (lf 7969714093854136991758) (lf 286727)) (node (lf 2080563215) (lf 131950321729564) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504349) (lf 1144039658134208540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753))) (node (node (lf 1646761) (lf 3260681) (lf 990910675210141716) (lf 1646761)) (node (lf 11745419427) (lf 1144009971790233646) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 139649520484396) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1022425977399590938) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956877) (lf 3227961) (lf 6494001599448057430048) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 119855693643860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 117660227125306) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125))) (node (node (lf 12416393367) (lf 3309929) (lf 990895284463042616) (lf 12416393367)) (node (lf 93091568025198314593337364) (lf 1144040758115811430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071971074416656526) (lf 126458199326806) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192074449) (lf 7969687071156861091852) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1335435) (lf 9187586568371679461560) (lf 7010438369321756573716) (lf 1335435)) (node (lf 855771900802154638) (lf 963857190736281630) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16980091061) (lf 9297969747952281223198) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962432152) (lf 1044959917650018318) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 11476885643) (lf 3293461) (lf 6789140491931134230550) (lf 11476885643)) (node (lf 11342766245) (lf 1080962874132037637) (lf 11342766245) (lf 11342766245)) (node (lf 97926681079912863791333380) (lf 1144009971320127534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1022424878290599968) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3195205) (lf 7010609512704666730528) (lf 10403094675)) (node (lf 105015105904783) (lf 1026938371710943318) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698537163) (lf 119860458373196) (lf 14698537163) (lf 14698537163)) (node (lf 7584194661) (lf 138003474792510) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707979) (lf 3473779) (lf 990899682912272446) (lf 50031738707979)) (node (lf 16577405079) (lf 1035914782559158300) (lf 16577405079) (lf 16577405079)) (node (lf 1080978823360118984) (lf 136354072559706) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 811059) (lf 990888684440387596) (lf 811059) (lf 811059)))) (node (node (node (lf 188423) (lf 16980549821) (lf 990879888884105236) (lf 188423)) (node (lf 11476967587) (lf 810742494416699399) (lf 11476967587) (lf 11476967587)) (node (lf 2089151) (lf 131951999451166) (lf 2089151) (lf 2089151)) (node (lf 138553297944780) (lf 1022435872601735188) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 918813498284261508) (lf 3277089) (lf 6936696432321592819738) (lf 918813498284261508)) (node (lf 11745468587) (lf 12482723847) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497987) (lf 9371783757939645825076) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738633) (lf 1022435873675477028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83572884127876) (lf 3260753) (lf 8560226086891635212320) (lf 83572884127876)) (node (lf 11215841098488869093392) (lf 1135026961791287386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510062301381) (lf 9298122896727891165262) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 124809335472216) (lf 16980484301) (lf 16980484301))) (node (node (lf 18143888236565) (lf 3473789) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 1080962874132037660) (lf 1515701) (lf 1515701)) (node (lf 14698569875) (lf 139654083887216) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 990910674673270796) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598041) (lf 2072817) (lf 7969822183543728963604) (lf 598041)) (node (lf 125906229436579) (lf 1144008872278605868) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564861) (lf 9371756731943835041836) (lf 1564861) (lf 1564861)) (node (lf 843875) (lf 1022435872735952918) (lf 843875) (lf 843875))) (node (node (lf 6420178585566483398790) (lf 3359023) (lf 990893083426488346) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 1135019265344110668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 8855464075059188760628) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 1022424879364341808) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14429642899) (lf 3539291) (lf 6936768496512700645414) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 16644104312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465227) (lf 14630469716) (lf 5436465227) (lf 5436465227)) (node (lf 16175194319) (lf 6936642381429482881036) (lf 16175194319) (lf 16175194319))) (node (node (lf 18144022454287) (lf 98964972404764) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576050203) (lf 688156) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401623) (lf 1022399588180606988) (lf 5973401623) (lf 5973401623)) (node (lf 2023543) (lf 7305586271203111387150) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 13872496543863466164280) (lf 7305658328797149446158) (lf 548875)) (node (lf 88521357615247) (lf 774706006252159006) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 1117024657037197340) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426882073) (lf 1022405085873045518) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1812045835) (lf 3244301) (lf 7010456384819777716246) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 918833288956182580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 9372080991117006307372) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 138003474497562) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715085) (lf 3391803) (lf 6789194540624220913696) (lf 10805715085)) (node (lf 26941189316623) (lf 1106004) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 126456320278586) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1022431477239513148) (lf 1941675) (lf 1941675))) (node (node (lf 14563877013) (lf 3441003) (lf 1044956072177893432) (lf 14563877013)) (node (lf 103916265447573) (lf 1144046255808168048) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434573) (lf 139652339056726) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 7010483400919983849484) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597603) (lf 1007675) (lf 6936669407425293664276) (lf 1597603)) (node (lf 10625473221738958618640) (lf 10604290078) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 1022407285298987028) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 15944059559947) (lf 3277079) (lf 6936768487716607623190) (lf 15944059559947)) (node (lf 11879653541) (lf 1135006071204577332) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 126455514972206) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1022435873407041568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3162439) (lf 8560136014899087638560) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 1135024762768031830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 138552156323916) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029))) (node (node (lf 102815008776339) (lf 3375481) (lf 7969930296323065118788) (lf 102815008776339)) (node (lf 135252682408102) (lf 11543085084) (lf 135252682408102) (lf 135252682408102)) (node (lf 1080978823360086160) (lf 9372081016405773746266) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056437) (lf 990893082486964236) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1237127) (lf 2089087) (lf 6936714443421567451156) (lf 1237127)) (node (lf 29140078338083) (lf 927836090164428844) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325103) (lf 8486529181489698734110) (lf 12819325103) (lf 12819325103)) (node (lf 6107619359) (lf 1044959918052671508) (lf 6107619359) (lf 6107619359))) (node (node (lf 1171471) (lf 3227941) (lf 7969714100451206758426) (lf 1171471)) (node (lf 11745452195) (lf 1080966174076698682) (lf 11745452195) (lf 11745452195)) (node (lf 118211393151171) (lf 12080283700) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751488355205353373736) (lf 1022418281623388198) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1237015) (lf 3424597) (lf 6789194542823244169252) (lf 1237015)) (node (lf 11216124826914660876304) (lf 15301640199) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 130306155323533) (lf 131955220676686) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 5682236762817187397644) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025429) (lf 3383707) (lf 33537051025429) (lf 33537051025429)) (node (lf 2039993) (lf 12482723868) (lf 2039993) (lf 2039993)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 5903624714399380570126) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1253511) (lf 3195139) (lf 7674692292762348781588) (lf 1253511)) (node (lf 6641602578041397330052) (lf 927837189676056622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564833) (lf 112161729380396) (lf 1564833) (lf 1564833)) (node (lf 1892579) (lf 1022405086678351898) (lf 1892579) (lf 1892579))) (node (node (lf 7600842271574514024582) (lf 3211569) (lf 990895282449776666) (lf 7600842271574514024582)) (node (lf 95119232770189) (lf 963883579015348302) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 9150620987438333214772) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 1022435874480783408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1677910037) (lf 3514795) (lf 7010591507102250238000) (lf 1677910037)) (node (lf 3959840803) (lf 16912539772) (lf 3959840803) (lf 3959840803)) (node (lf 5302214727) (lf 16643981396) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 990873291277369356) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636831121431) (lf 102263507337244) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 14630469660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511405016791359471638) (lf 1022408384273760268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 6936669404126758780942) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1138821) (lf 16712130777) (lf 7010609502809062080526) (lf 1138821)) (node (lf 87421577519247) (lf 810734797835190277) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 6862963501421172195358) (lf 68723570745373) (lf 68723570745373)) (node (lf 12691900403601495359512) (lf 1022418280012775438) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 5033385995) (lf 3211535) (lf 6789122477532624715798) (lf 5033385995)) (node (lf 3825541159) (lf 981883683739484212) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 837765193840148526) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1022413883174158368) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3522875) (lf 990888685782564896) (lf 14027071633)) (node (lf 91277957880799342247591950) (lf 131950455947348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107553867) (lf 139650460008506) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 124809335242812) (lf 1958059) (lf 1958059))) (node (node (lf 1269787) (lf 3408241) (lf 7969849227131725791292) (lf 1269787)) (node (lf 846777897163456660) (lf 1144052852743716988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12396716465226405969936) (lf 8855473100950141190230) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 8560009903114404757516) (lf 958547) (lf 958547)))) (node (node (node (lf 172037) (lf 2056379) (lf 990876590349172756) (lf 172037)) (node (lf 1297054836503805968) (lf 1035914784640122910) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216607263) (lf 10603888670) (lf 69823216607263) (lf 69823216607263)) (node (lf 1126020867820241050) (lf 1022418280415428628) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 42334217805837) (lf 3277083) (lf 7305757412386998288406) (lf 42334217805837)) (node (lf 15637815465) (lf 918836587491065914) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878448541828) (lf 139649654702126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190542357) (lf 3342663) (lf 7969849211738563002400) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 14630469637) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124497688531386436) (lf 9150611993433217990732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 1022435875957178438) (lf 8389500973) (lf 8389500973))) (node (node (lf 120409073901723) (lf 3473785) (lf 7969930297422576746566) (lf 120409073901723)) (node (lf 1515577) (lf 1144008871808172060) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 138553766936676) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 990895281510252556) (lf 2023651) (lf 2023651)))) (node (node (node (lf 139271) (lf 17114783983) (lf 8560027921910960783380) (lf 139271)) (node (lf 55528894308389) (lf 11543085061) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 9371981904228622581790) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523538511) (lf 1022408384944848918) (lf 8523538511) (lf 8523538511))) (node (node (lf 81605370651179753903570950) (lf 3211559) (lf 990882088310046746) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 927853682350473292) (lf 12550758539) (lf 12550758539)) (node (lf 7896134315035445444742) (lf 119858847760436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1022425978204897318) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10256777031044749778950) (lf 3211609) (lf 7010591500505180471332) (lf 10256777031044749778950)) (node (lf 11879702697) (lf 15436144742) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629901) (lf 9150611994532729618510) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 7010402336126691033100) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537319477261) (lf 3506559) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 1035940071326973980) (lf 16711622825) (lf 16711622825)) (node (lf 12544308436063486623764) (lf 9150666050922397696102) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 7010429358823966933006) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1253509) (lf 3416479) (lf 7231979442191768993812) (lf 1253509)) (node (lf 1368103) (lf 11678031918) (lf 1368103) (lf 1368103)) (node (lf 12685025441) (lf 11543412780) (lf 12685025441) (lf 12685025441)) (node (lf 57731139018789) (lf 1022413882771505178) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473615) (lf 3162419) (lf 990900780007997466) (lf 3288473615)) (node (lf 103915728511117) (lf 13825531982) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 9372062981116543303732) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 1022420481854636088) (lf 892971) (lf 892971))) (node (node (lf 2214797333) (lf 3457381) (lf 7305757426680649449520) (lf 2214797333)) (node (lf 31339638579237) (lf 17046757502) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300559) (lf 1080989262411497556) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 6936651388628737638412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4228128799) (lf 113258623778844) (lf 4228128799) (lf 4228128799)) (node (lf 103916399583387) (lf 15435874332) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 6051252710184853962766) (lf 16712130775) (lf 16712130775)))))) (node (node (node (node (node (lf 548869) (lf 16577781975) (lf 7010483402019495477262) (lf 548869)) (node (lf 2080595983) (lf 229383) (lf 2080595983) (lf 2080595983)) (node (lf 1126004372998013082) (lf 1035953265466703900) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076770979996205891734) (lf 1022435872064864268) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1646737) (lf 3178761) (lf 7674737328758622568468) (lf 1646737)) (node (lf 127004935774371) (lf 1116988374025961518) (lf 127004935774371) (lf 127004935774371)) (node (lf 1515681) (lf 131952938975276) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 1022421579353014298) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288604689) (lf 3522869) (lf 6936714450018637217824) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 1144027563976278094) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 9150512904345811009594) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 120958627897400) (lf 811051) (lf 811051))) (node (node (lf 5973155865) (lf 3457383) (lf 990910677089189936) (lf 5973155865)) (node (lf 31339638464533) (lf 1135032459483644004) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416656582) (lf 1144050653250650196) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510992432) (lf 6936669403027247153164) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1204359) (lf 16712016057) (lf 5903633724897170210836) (lf 1204359)) (node (lf 720663361889681550) (lf 86870344761374) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103916399665325) (lf 6862999530218191224862) (lf 103916399665325) (lf 103916399665325)) (node (lf 119311374549144) (lf 1022431474152505358) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 10403045515) (lf 3195157) (lf 7969714098252183502870) (lf 10403045515)) (node (lf 3825606697) (lf 1026919680013271092) (lf 3825606697) (lf 3825606697)) (node (lf 55531042054213) (lf 9150512897748741242926) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 855771896774901792) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3162431) (lf 7969822190140798730272) (lf 1812111379)) (node (lf 97318524477583) (lf 14362386518) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698520779) (lf 113263388508236) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 1022431477373730878) (lf 1663147) (lf 1663147))) (node (node (lf 50031738724379) (lf 3359091) (lf 990900782289698876) (lf 50031738724379)) (node (lf 12819308711) (lf 837756396002066460) (lf 12819308711) (lf 12819308711)) (node (lf 132505178595473) (lf 125358956118106) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 6936768482219049484300) (lf 974899) (lf 974899)))) (node (node (node (lf 1351813) (lf 1711436586065690684) (lf 7010483405318030360596) (lf 1351813)) (node (lf 2617548835) (lf 1144001175831429150) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 9298140884738121613342) (lf 17114325179) (lf 17114325179)) (node (lf 14832845004) (lf 1022425976996937748) (lf 14832845004) (lf 14832845004))) (node (node (lf 112711552835723) (lf 3178785) (lf 990896381692985366) (lf 112711552835723)) (node (lf 3959791659) (lf 981886982274367546) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 102266661453876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 1022424878559035428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840616371656237060) (lf 3539277) (lf 990900780410650656) (lf 83418980840616371656237060)) (node (lf 62125695688721) (lf 1035947769988956250) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510062301387) (lf 117661569302606) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 124809335406672) (lf 16980484325) (lf 16980484325))) (node (node (lf 981886983952621714) (lf 3391869) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511308765289616048152) (lf 12080021532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14430134467) (lf 139653412798566) (lf 14430134467) (lf 14430134467)) (node (lf 1126035163149254866) (lf 8560145011103226118156) (lf 1126035163149254866) (lf 1126035163149254866)))) (node (node (node (lf 335889) (lf 2089201) (lf 990888684977258516) (lf 335889)) (node (lf 88255274414894044227608580) (lf 1116987274514333740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551768223) (lf 6862999537914772619308) (lf 140200551768223) (lf 140200551768223)) (node (lf 1576329144852660254) (lf 1022424877619511318) (lf 1576329144852660254) (lf 1576329144852660254))) (node (node (lf 96217938911371) (lf 3457325) (lf 990888685379911706) (lf 96217938911371)) (node (lf 26941055082509) (lf 1026932874152804428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 138550545711156) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 846773493613166640) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429659287) (lf 3440987) (lf 8560172045895129923620) (lf 14429659287)) (node (lf 16174686381) (lf 16643981317) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 1026938369496236116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 5903624713299868942348) (lf 7449731119) (lf 7449731119))) (node (node (lf 10478020867438799912972) (lf 95666437472284) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 33539064487963) (lf 1080977167783411740) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401683) (lf 127558583541864) (lf 5973401683) (lf 5973401683)) (node (lf 16980549813) (lf 6789077437138304417806) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548871) (lf 66528440164409) (lf 990879888481452046) (lf 548871)) (node (lf 4228112407) (lf 136347495137287) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860085) (lf 1080990361923141660) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882133) (lf 1022398488803180558) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 7379454317793767374980) (lf 3293449) (lf 1044956069761974292) (lf 7379454317793767374980)) (node (lf 127005338427555) (lf 837768490630152197) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 8855473077860397006892) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022431474957811738) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715087) (lf 3277113) (lf 6789149504627947126816) (lf 10805715087)) (node (lf 1433647) (lf 688133) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 119859250413626) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1022421581634715708) (lf 1941731) (lf 1941731))) (node (node (lf 14563877015) (lf 3342697) (lf 7969849224932702535736) (lf 14563877015)) (node (lf 93091568025196665124454420) (lf 1135039056419192944) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1071971074416623758) (lf 131955757547606) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057856721) (lf 990876589812301836) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597579) (lf 1024123) (lf 7969669061156398088212) (lf 1597579)) (node (lf 855771350710796430) (lf 981871589111578654) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 136354006106264) (lf 1022399588717477908) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 13624369291) (lf 3162391) (lf 6936714444521079078934) (lf 13624369291)) (node (lf 11879653543) (lf 1080962875541815348) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115941660810297348) (lf 117659421818926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1022425977802244128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3260741) (lf 7674692299359418548256) (lf 14161191059)) (node (lf 105015105872015) (lf 1035945570965700694) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197963) (lf 126457528238156) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 1044959920871243838) (lf 8389533805) (lf 8389533805))) (node (node (lf 85232590831888008332066826) (lf 3506547) (lf 990910678028714046) (lf 85232590831888008332066826)) (node (lf 16577454231) (lf 1116979577059786780) (lf 16577454231) (lf 16577454231)) (node (lf 941365585509941392) (lf 138553095848026) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987)))) (node (node (node (lf 319495) (lf 16980484285) (lf 8560009907512451268628) (lf 319495)) (node (lf 11476983971) (lf 837764097616855084) (lf 11476983971) (lf 11476983971)) (node (lf 12819226783) (lf 136350046027806) (lf 12819226783) (lf 12819226783)) (node (lf 16913244364) (lf 120956211978260) (lf 16913244364) (lf 16913244364))) (node (node (lf 7527046280383705464964) (lf 3326241) (lf 7010483408616565243930) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 12483354682) (lf 11611234467) (lf 11611234467)) (node (lf 127007083520195) (lf 112162266251316) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 124809335046180) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 810731505810817156) (lf 3342673) (lf 990910676015448096) (lf 810731505810817156)) (node (lf 91882494582086001678942224) (lf 1135026961925505114) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724033677) (lf 119860592590926) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 1044959922616074328) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143888236557) (lf 3506557) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 1116991671687872540) (lf 16711622837) (lf 16711622837)) (node (lf 981902380672499858) (lf 138555109113976) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 1044956069225103372) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 598057) (lf 2040049) (lf 990893083023835156) (lf 598057)) (node (lf 99517413531813) (lf 810743599364210734) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819308721) (lf 102266124582956) (lf 12819308721) (lf 12819308721)) (node (lf 811075) (lf 124809334931478) (lf 811075) (lf 811075))) (node (node (lf 7600770206283894702214) (lf 3408175) (lf 7010609509406131847194) (lf 7600770206283894702214)) (node (lf 90673421238059478307651596) (lf 1144026464464650316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 9150611980239078457396) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 1022425978875985968) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708439) (lf 3162463) (lf 8560081975002093977638) (lf 14429708439)) (node (lf 3959857203) (lf 16912449541) (lf 3959857203) (lf 3959857203)) (node (lf 5436465223) (lf 15301640276) (lf 5436465223) (lf 5436465223)) (node (lf 16175194287) (lf 7010429357724455305228) (lf 16175194287) (lf 16175194287))) (node (node (lf 34636831121435) (lf 98959536390151) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665770) (lf 14362001436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106488855) (lf 1022401787203895308) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 990874390923231246) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 286739) (lf 13872496543863466033208) (lf 6936768483318561112078) (lf 286739)) (node (lf 105014166282395) (lf 774706006386376734) (lf 105014166282395) (lf 105014166282395)) (node (lf 33538661785629) (lf 1144050653250650140) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526426865737) (lf 1022407284896333838) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 5033271307) (lf 3260685) (lf 990876590483390486) (lf 5033271307)) (node (lf 1384489) (lf 927840488210939956) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 6862999539014284247086) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1044959918455324698) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456909) (lf 3440955) (lf 6936768493214165762080) (lf 11879456909)) (node (lf 34637904994319) (lf 125353251864660) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 131953878499386) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 972880880249536572) (lf 1958115) (lf 1958115))) (node (node (lf 12416458905) (lf 3457387) (lf 7231979464182001549372) (lf 12416458905)) (node (lf 101716973625493) (lf 1135043454599921784) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396576851988690042896) (lf 8486529212276024311894) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16174948529) (lf 7674566187574735667212) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 7158066364012550996100) (lf 2072827) (lf 7010456383720266088468) (lf 7158066364012550996100)) (node (lf 10625473221738958618640) (lf 10603446279) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576082975) (lf 112160789856286) (lf 34638576082975) (lf 34638576082975)) (node (lf 121510733439131) (lf 1022408384810631188) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 24740957888523) (lf 3293463) (lf 6936804516513626652694) (lf 24740957888523)) (node (lf 12416524453) (lf 1144013270325116980) (lf 12416524453) (lf 12416524453)) (node (lf 918844288368394372) (lf 131953073193006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 124809335013408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 945840594210685075) (lf 3211591) (lf 7231979448788838760480) (lf 945840594210685075)) (node (lf 8781505959783715651750) (lf 1135024762902249558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921869) (lf 139651667968076) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 124809335308356) (lf 7315693645) (lf 7315693645))) (node (node (lf 120407194820755) (lf 3408249) (lf 8560226106682844512324) (lf 120407194820755)) (node (lf 135252682408086) (lf 1035922479140667420) (lf 135252682408086) (lf 135252682408086)) (node (lf 1080978823225868432) (lf 126459138850916) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 7010609501709550452748) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1368199) (lf 8523800639) (lf 7010501419716539875348) (lf 1368199)) (node (lf 55528894275619) (lf 94566926155820) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 9150611968144450551838) (lf 12819325087) (lf 12819325087)) (node (lf 8523571279) (lf 1022401787874983958) (lf 8523571279) (lf 8523571279))) (node (node (lf 43433863553039) (lf 3260709) (lf 990879889286758426) (lf 43433863553039)) (node (lf 12550791339) (lf 1080966174210916410) (lf 12550791339) (lf 12550791339)) (node (lf 127007486173379) (lf 1026919677798547508) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 1022420480646676518) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10256524826167014998022) (lf 3490133) (lf 6936768495413189017636) (lf 10256524826167014998022)) (node (lf 97318524526761) (lf 15301927012) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306960629957) (lf 136353267253326) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 5903597691702104670220) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537051025421) (lf 3408255) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 1144016568389681180) (lf 16711622825) (lf 16711622825)) (node (lf 48933972254741) (lf 9371981942711529554020) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 6493920524759159963662) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384583) (lf 3227907) (lf 7969840197942238478356) (lf 1384583)) (node (lf 8412490009117514285188) (lf 95666437783598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685090993) (lf 8855355984270085161004) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 1130491477735243802) (lf 1859779) (lf 1859779))) (node (node (lf 1187857) (lf 3244337) (lf 7969849208440028119066) (lf 1187857)) (node (lf 103915460059277) (lf 981897977390645326) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973352521) (lf 9371981916323250487348) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 124809335144496) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2214797335) (lf 3375461) (lf 8560118009296671146032) (lf 2214797335)) (node (lf 3959840787) (lf 17046683653) (lf 3959840787) (lf 3959840787)) (node (lf 7449731143) (lf 16912449620) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 8559955859918876213260) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214846487) (lf 112155286536197) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124557991190806554) (lf 1135026961187029020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748167) (lf 1022413881831981068) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 7010456380421731205134) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1204357) (lf 16712114409) (lf 990895281644470286) (lf 1204357)) (node (lf 105014032031895) (lf 837756401169678366) (lf 105014032031895) (lf 105014032031895)) (node (lf 11658900734476825231388) (lf 94568603549726) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 12691900403601361141784) (lf 1022420479036063758) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 9597722763) (lf 3244303) (lf 6936696430122569564182) (lf 9597722763)) (node (lf 7046766631) (lf 12080021509) (lf 7046766631) (lf 7046766631)) (node (lf 46734143692867) (lf 102266258800686) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 1022418281220735008) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3195197) (lf 8560081971703559094304) (lf 14027202705)) (node (lf 91277957943850287122169870) (lf 136348368306260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 9150666026733141884986) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 120958896529468) (lf 1859787) (lf 1859787))) (node (node (lf 32437673631771) (lf 3441009) (lf 990896384243122236) (lf 32437673631771)) (node (lf 1098981675520925860) (lf 1144052852877934716) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 114912858317001) (lf 9150621006130030886998) (lf 114912858317001) (lf 114912858317001)) (node (lf 958515) (lf 6493992581253686394892) (lf 958515) (lf 958515)))) (node (node (node (lf 303109) (lf 2072701) (lf 6051252713483388846100) (lf 303109)) (node (lf 10805829785) (lf 1080950780913909790) (lf 10805829785) (lf 10805829785)) (node (lf 1432179320012783646) (lf 117658348077086) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1126020867820175514) (lf 846758100450377748) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 80999653353768227677749252) (lf 3391773) (lf 7674692293861860409366) (lf 80999653353768227677749252)) (node (lf 15637881001) (lf 927843786745823290) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878649892996) (lf 8486529190285791756334) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273498697) (lf 1022413883442593828) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801155093) (lf 3244363) (lf 990896382364074016) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 14630821978) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12248998395249496195084) (lf 9150621000632472748108) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 124809335324742) (lf 7315497005) (lf 7315497005))) (node (node (lf 120409073868947) (lf 3506553) (lf 1044956073117417542) (lf 120409073868947)) (node (lf 66524279119913) (lf 11677319196) (lf 66524279119913) (lf 66524279119913)) (node (lf 5704933443) (lf 139653278580836) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 8560136003903971360780) (lf 2023635) (lf 2023635)))) (node (node (node (lf 204807) (lf 1148555360443678910) (lf 6789194534027151147028) (lf 204807)) (node (lf 55528894341157) (lf 11543814188) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 9298239963929923944478) (lf 140200551866527) (lf 140200551866527)) (node (lf 5839118367) (lf 1022413882503069718) (lf 5839118367) (lf 5839118367))) (node (node (lf 81605370723237347941498886) (lf 3260711) (lf 990883187821690906) (lf 81605370723237347941498886)) (node (lf 6862972516324592599178) (lf 112159112200268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 125356405981236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 1022431475763118118) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893331) (lf 3227993) (lf 990893084097576996) (lf 10268893331)) (node (lf 11879702673) (lf 16107044869) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 9150621001731984375886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 7674485122781442850828) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537050976269) (lf 3539327) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 1117004865827602460) (lf 16711622809) (lf 16711622809)) (node (lf 102762974708232082422267924) (lf 9372063008604333998182) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980582645) (lf 7969660050658608447502) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1384581) (lf 3449251) (lf 7674701299961603538964) (lf 1384581)) (node (lf 10846892702916925472774) (lf 1026916381478387758) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1548465) (lf 117659287601196) (lf 1548465) (lf 1548465)) (node (lf 64328208785445) (lf 1022418280818081818) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5435957263) (lf 3375413) (lf 990906277566218266) (lf 5435957263)) (node (lf 103915460010125) (lf 1026933973664432206) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 9372080995515052818484) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 855785090914435128) (lf 909411) (lf 909411))) (node (node (lf 3825410069) (lf 3506533) (lf 7674692308155511570480) (lf 3825410069)) (node (lf 31339638579221) (lf 1035953267547095140) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405666967751) (lf 1117018059967332436) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 7010438364923710062604) (lf 1974385) (lf 1974385))) (node (node (lf 17044242358287) (lf 8926167068) (lf 17044242358287) (lf 17044242358287)) (node (lf 1126004373065261226) (lf 16107044892) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 118211661586583) (lf 1022421578413490188) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 6125039686479826386958) (lf 2040055) (lf 2040055)))))) (node (node (node (node (node (lf 90119) (lf 2023655) (lf 7305631307199385174030) (lf 90119)) (node (lf 4228112411) (lf 1105948) (lf 4228112411) (lf 4228112411)) (node (lf 1548349) (lf 1080989262411497500) (lf 1548349) (lf 1548349)) (node (lf 1108004270018969750) (lf 120955675107340) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 1384601) (lf 3211529) (lf 990900779605344276) (lf 1384601)) (node (lf 11745435815) (lf 1135002772535476270) (lf 11745435815) (lf 11745435815)) (node (lf 1450145) (lf 136350985551916) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 1130507970409906202) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5436088337) (lf 3178809) (lf 7010501426313609642016) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 1144027564110495822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 12482936890) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 124809335210040) (lf 614443) (lf 614443))) (node (node (lf 10268893333) (lf 3506535) (lf 1044956071641022512) (lf 10268893333)) (node (lf 33538661720085) (lf 1080990363332509798) (lf 33538661720085) (lf 33538661720085)) (node (lf 936862535504150670) (lf 119861129461846) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510795824) (lf 7010456379322219577356) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1335431) (lf 16711884985) (lf 6789077440436839301140) (lf 1335431)) (node (lf 855771900802187414) (lf 86870478979102) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100906021045) (lf 98966650126366) (lf 139100906021045) (lf 139100906021045)) (node (lf 136354006220952) (lf 1022435872199081998) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 11476787339) (lf 3227925) (lf 990879889018322966) (lf 11476787339)) (node (lf 7046832169) (lf 1026919677798285319) (lf 7046832169) (lf 7046832169)) (node (lf 55531042086981) (lf 9371873826633658515502) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1022421579755667488) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3350935) (lf 990893083829141536) (lf 1812127763)) (node (lf 105015240155279) (lf 14362001415) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 13690896460) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 972881979761164350) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 50031738740763) (lf 3391859) (lf 990910677894496316) (lf 50031738740763)) (node (lf 12819308695) (lf 10603446300) (lf 12819308695) (lf 12819308695)) (node (lf 132505178579145) (lf 126458467762266) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007667) (lf 7010555458514021908492) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1613957) (lf 14020088513050675347516) (lf 7674566191972782178324) (lf 1613957)) (node (lf 3422855203) (lf 783720902088310828) (lf 3422855203) (lf 3422855203)) (node (lf 1564847) (lf 125354929586206) (lf 1564847) (lf 1564847)) (node (lf 16913244378) (lf 1022431474555158548) (lf 16913244378) (lf 16913244378))) (node (node (lf 112711552868493) (lf 3211553) (lf 990900779739562006) (lf 112711552868493)) (node (lf 3959808043) (lf 12482723845) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 8855274923874838855732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 1022425978070679588) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516071190675) (lf 3178833) (lf 7969930276531855818784) (lf 99516071190675)) (node (lf 62125695672361) (lf 1080983766262743130) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 8412679181188222074958) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1044959922079203408) (lf 15906676941) (lf 15906676941))) (node (node (lf 981886983952621706) (lf 3416479) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1405189058262794264) (lf 1026919677798285340) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14430134419) (lf 136355548954736) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 990900779068473356) (lf 2007157) (lf 2007157)))) (node (node (node (lf 598033) (lf 16980582641) (lf 7010591491709087449108) (lf 598033)) (node (lf 99517413499043) (lf 1135001673023848492) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341489) (lf 98967589650476) (lf 12819341489) (lf 12819341489)) (node (lf 1859683) (lf 1022425977131155478) (lf 1859683) (lf 1859683))) (node (node (lf 113810124955787) (lf 3506477) (lf 8560081968405024210970) (lf 113810124955787)) (node (lf 33538393350157) (lf 1080976069681348684) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 139650057355316) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 1022420481317765168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546515) (lf 3473755) (lf 1044956070835716132) (lf 10671546515)) (node (lf 16174686377) (lf 16644087928) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898083468) (lf 1035945568885194836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 6051198665889813790732) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302559) (lf 95666571690012) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 1117005965339246620) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106587207) (lf 1022395190134030348) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 6936651389728249266190) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 155659) (lf 66527500640313) (lf 8560009904213916385294) (lf 155659)) (node (lf 4228112399) (lf 138547391594524) (lf 4228112399) (lf 4228112399)) (node (lf 33539064438813) (lf 1117019159478976540) (lf 33539064438813) (lf 33539064438813)) (node (lf 48934106603545) (lf 1022399588314824718) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1138699) (lf 3326217) (lf 5903651740395191353366) (lf 1138699)) (node (lf 15503515811) (lf 837768495663366196) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 9150620983040286703660) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1022435873004388378) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456911) (lf 3309881) (lf 7010510433512864399392) (lf 11879456911)) (node (lf 26941189349415) (lf 1089620) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 9298140900131284402234) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429))) (node (node (lf 10805780629) (lf 3359083) (lf 8560145035292481929272) (lf 10805780629)) (node (lf 93091568025198314593222676) (lf 1135039056553410672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071970524325265550) (lf 136353804124246) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175145169) (lf 6493974566855176880140) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1335443) (lf 1040507) (lf 990874391325884436) (lf 1335443)) (node (lf 1318945) (lf 981871589245796382) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 102265185058846) (lf 139100905971885) (lf 139100905971885)) (node (lf 1794139) (lf 1022401787740766228) (lf 1794139) (lf 1794139))) (node (node (lf 7453250302387237781643) (lf 3211543) (lf 6936723451720333836310) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 1116991672560844852) (lf 12416524455) (lf 12416524455)) (node (lf 112713432342723) (lf 119858445107246) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394310) (lf 1022431475360464928) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3293509) (lf 7969840204539308245024) (lf 10403111059)) (node (lf 131403384938639) (lf 1080981567239487574) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698504387) (lf 131955086458956) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 1022425980218163268) (lf 7584194637) (lf 7584194637))) (node (node (lf 85232590957989897477251090) (lf 3539315) (lf 7674737355146901635140) (lf 85232590957989897477251090)) (node (lf 16577257623) (lf 1144001175226662940) (lf 16577257623) (lf 16577257623)) (node (lf 8855378520966094717072) (lf 139652607492186) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111830139851395718072385586) (lf 6936804511016068513804) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 581639) (lf 16980353213) (lf 6493992585651732906004) (lf 581639)) (node (lf 1017906985415508131) (lf 918828887084204037) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 17114325167) (lf 138549069316126) (lf 17114325167) (lf 17114325167)) (node (lf 6107619407) (lf 124809334915092) (lf 6107619407) (lf 6107619407))) (node (node (lf 918828891447050372) (lf 3178789) (lf 7231844337501482516506) (lf 918828891447050372)) (node (lf 12550774955) (lf 1026922978548154426) (lf 12550774955) (lf 12550774955)) (node (lf 118211393167559) (lf 113261777895476) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 1044959919126413348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 98966046916740) (lf 3375445) (lf 8560262115688654241824) (lf 98966046916740)) (node (lf 11216124826914795126800) (lf 1144034161046044762) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306960662733) (lf 125358150811726) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 127558584336488) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537319477275) (lf 3539325) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515689) (lf 1135006070465789980) (lf 1515689) (lf 1515689)) (node (lf 48933972369477) (lf 139654620758136) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131061) (lf 5534689832924518449166) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 79791760605869320014184452) (lf 139654890193136) (lf 8560117993903508357140) (lf 79791760605869320014184452)) (node (lf 125906229469349) (lf 837765197128482862) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564857) (lf 9297996777246626889772) (lf 1564857) (lf 1564857)) (node (lf 811043) (lf 138003474464790) (lf 811043) (lf 811043))) (node (node (lf 7600842263877932630150) (lf 3457327) (lf 7674692296060883664922) (lf 7600842263877932630150)) (node (lf 90673421238057828838834188) (lf 113258623828046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 9371972909123995729972) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 1022431476434206768) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 8560118003799113007142) (lf 7895918115861830975622)) (node (lf 3557187619) (lf 16912523388) (lf 3557187619) (lf 3557187619)) (node (lf 44535523106831) (lf 15435874388) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214846491) (lf 98965106622492) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665754) (lf 1026938369496236060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5839151175) (lf 1022405085738827788) (lf 5839151175) (lf 5839151175)) (node (lf 8121147495) (lf 5903651735997144842254) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 548883) (lf 13872496542763149099064) (lf 7010555459613533536270) (lf 548883)) (node (lf 88521357582479) (lf 783713205506916382) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 1144052852273938460) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526426865689) (lf 1022408384407977998) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1812062219) (lf 3293453) (lf 8559982887014198624278) (lf 1812062219)) (node (lf 2751782949) (lf 98964972666932) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 98967723868206) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1022407286104293408) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3473723) (lf 7010555469509138186272) (lf 14026940557)) (node (lf 34637770711055) (lf 126452763508820) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 136351925076026) (lf 5167996939) (lf 5167996939)) (node (lf 2056431) (lf 1022435875286089788) (lf 2056431) (lf 2056431))) (node (node (lf 14563942553) (lf 3285391) (lf 7305766440476973973564) (lf 14563942553)) (node (lf 134702591025301) (lf 1144050653720461432) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901283135817486237712) (lf 8855464093750886432854) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 7969714092754625363980) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1089541) (lf 2089211) (lf 7305604288900155785236) (lf 1089541)) (node (lf 1297054836638056472) (lf 10604306462) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 69823216705583) (lf 7896134291938117009438) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 792714904921833492) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 24740957921293) (lf 3326231) (lf 7010609507207108591638) (lf 24740957921293)) (node (lf 15637749925) (lf 1144013269854748679) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 136351119769646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 138003474546720) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3260743) (lf 7305766425083811184672) (lf 1220629)) (node (lf 8781442908838841073806) (lf 1144031962022789206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1044959921273897028) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008776331) (lf 3424633) (lf 8560262135479863541828) (lf 102815008776331)) (node (lf 135252279607446) (lf 1080958476085461020) (lf 135252279607446) (lf 135252279607446)) (node (lf 1728595) (lf 131956697071716) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7674692288364302270476) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1630343) (lf 8523735103) (lf 7231862348601457147924) (lf 1630343)) (node (lf 29140078370853) (lf 963864887183458348) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 9298185920734395400222) (lf 17114325179) (lf 17114325179)) (node (lf 6107553823) (lf 1022405086409916438) (lf 6107553823) (lf 6107553823))) (node (node (lf 43433863667727) (lf 3309861) (lf 8560009910810986151962) (lf 43433863667727)) (node (lf 11745452171) (lf 1135009369605242938) (lf 11745452171) (lf 11745452171)) (node (lf 127008023044291) (lf 1144013269855010868) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 1022421580158320678) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84023517438318590189256710) (lf 3539285) (lf 7010555471708161441828) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 15436128358) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 138552290541646) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 6493893502061884063756) (lf 8523751535) (lf 8523751535))) (node (node (lf 18143888187405) (lf 3441023) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 13690830876) (lf 16711622809) (lf 16711622809)) (node (lf 12544308436063486623812) (lf 9372063007504822370404) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 6789068429939049660430) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1646727) (lf 3260675) (lf 990895282047123476) (lf 1646727)) (node (lf 8412526037914533249156) (lf 963865986695086126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685090977) (lf 113261241024556) (lf 12685090977) (lf 12685090977)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747))) (node (node (lf 1140973581) (lf 3260721) (lf 990896381961420826) (lf 1140973581)) (node (lf 103915728511141) (lf 981897977524863054) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047094345) (lf 9150666023434607001652) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 138003474677808) (lf 909421) (lf 909421))) (node (node (lf 3825410071) (lf 3391845) (lf 7010609521500759752752) (lf 3825410071)) (node (lf 11289668610479358230546) (lf 17046741118) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5302181903) (lf 17046683732) (lf 5302181903) (lf 5302181903)) (node (lf 17114718383) (lf 5682272791614206427148) (lf 17114718383) (lf 17114718383))) (node (node (lf 34636831121423) (lf 112159112134684) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559979) (lf 1144034160575987740) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441748119) (lf 1022418279878557708) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 990876589946519566) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1335429) (lf 16712114393) (lf 7969849201842958352398) (lf 1335429)) (node (lf 105014032031887) (lf 918821194328277022) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107381) (lf 9297933719155262193694) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043081) (lf 1022421578547707918) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 10403029131) (lf 3260687) (lf 7010483406417541988374) (lf 10403029131)) (node (lf 3288670245) (lf 12080685108) (lf 3288670245) (lf 3288670245)) (node (lf 55530505150531) (lf 112161863598126) (lf 55530505150531) (lf 55530505150531)) (node (lf 108202919607636519910162470) (lf 846764697520144416) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 7674638256168252850316) (lf 3244349) (lf 6936804522011184791584) (lf 7674638256168252850316)) (node (lf 91277957943849737030778894) (lf 139646433132551) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99739700883462732043010058) (lf 9298239979323086733370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859755) (lf 138003474776124) (lf 1859755) (lf 1859755))) (node (node (lf 50029859676187) (lf 3457393) (lf 8560145037491505184828) (lf 50029859676187)) (node (lf 1098981675520925844) (lf 774706000279355420) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 132505178595533) (lf 9150666042126304673878) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007735) (lf 6936714439023520940044) (lf 1007735) (lf 1007735)))) (node (node (node (lf 565253) (lf 1711436586065756268) (lf 6493974571253223391252) (lf 565253)) (node (lf 10805829777) (lf 1080950781048127518) (lf 10805829777) (lf 10805829777)) (node (lf 1564859) (lf 8412679154799943008286) (lf 1564859) (lf 1564859)) (node (lf 9224362949183415074970) (lf 1022420479438716948) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 81000833945388945089052676) (lf 3440925) (lf 7969840199041750106134) (lf 81000833945388945089052676)) (node (lf 8560118009301034123428) (lf 102260219002885) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 9150666020136072118318) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 1022418281489170468) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801187861) (lf 3440973) (lf 8560145022098342395936) (lf 46732801187861)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386380) (lf 9372062994310682837068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 1044959921408114758) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073868939) (lf 3187075) (lf 990910679236673616) (lf 120409073868939)) (node (lf 66524279119897) (lf 1080959575597105180) (lf 66524279119897) (lf 66524279119897)) (node (lf 5704933395) (lf 131956831289446) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 7674701295563557027852) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598023) (lf 17114833137) (lf 6936768486617095995412) (lf 598023)) (node (lf 88253503491431971867082756) (lf 1026915281966759980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9372062969021915398174) (lf 12819226783) (lf 12819226783)) (node (lf 8523538463) (lf 1022418280549646358) (lf 8523538463) (lf 8523538463))) (node (node (lf 81605370723245044590043142) (lf 3309863) (lf 8560036932408750424090) (lf 81605370723245044590043142)) (node (lf 1417261) (lf 963882479369502796) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 126455917625396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 124809335062566) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118207768879251) (lf 3277145) (lf 8560118002699601379364) (lf 118207768879251)) (node (lf 16174686383) (lf 16107217008) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 9371981930616901648462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 7969633027961332547596) (lf 7449927759) (lf 7449927759))) (node (node (lf 10478020867438799962132) (lf 95666437472263) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1531963) (lf 13825064988) (lf 1531963) (lf 1531963)) (node (lf 12544308434414017740820) (lf 9372081023002843512934) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114405) (lf 990873291411587086) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1646725) (lf 3514795) (lf 7969849205141493235732) (lf 1646725)) (node (lf 88859811084653856798556166) (lf 1035923580733145134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548449) (lf 119858310889516) (lf 1548449) (lf 1548449)) (node (lf 107598678076773038304280644) (lf 846761398985261082) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731789) (lf 3424565) (lf 990910675612794906) (lf 2214731789)) (node (lf 130304812884109) (lf 1035941172919189582) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 112162668904506) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1022424879901212728) (lf 909387) (lf 909387))) (node (node (lf 5972893717) (lf 3359079) (lf 990895283926171696) (lf 5972893717)) (node (lf 29140480991253) (lf 1035953267681312868) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858267791) (lf 1080990361923141716) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856913489) (lf 990874390789013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 34636696870935) (lf 119855693643804) (lf 34636696870935) (lf 34636696870935)) (node (lf 1126004373065261210) (lf 16643981340) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108004270019068102) (lf 1022424876948422668) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783975) (lf 6493974567954688507918) (lf 17114783975) (lf 17114783975)))))))
set_option maxRecDepth 524288 in
private def p40725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c36f868ca66f26844bd533587a60e82999c75d0d3522264d8888900dd23364a68235124e23322ccc59926034c0403753318fa21ccc33483a1073e0944203868110824cbe4bc89b913910c8e1918292915b26fc456530f832a4c3a4d3c9c7134e1eba996c23526274c4c458495b8c3a050c4ad88a593822292995c40d18d91876278861ca6534c444435327919208ea992c18124c54c8e0918156a6434c846ac864f1b254c8632886551a894c7e6a6865b1b0d4c7641c88372637374492acdad0ca23642448d25511214c66029805507714c5e3ec89a9937226a43d7495d9362257298ac8c5113326fc44c531393622322988c9c111214c3e08c808ca61b014c02a83b6a61710442068a48a613046c04653078936175a982c94f0bb52d565a88b5501194c0e4c28900911701bc445895ea60322244d88948a5ff014419e48d39362234a97ec1110119071e0cc808c838b071c01481c486d30da41b3808ca5f70b1420883f0a5f30d6497bc76d06714bd61dc83b3025e062c0b752f3853e097a978c91b125225aa4acc9b912b14bbe08e808ca5db24a448d52eb86ae0cd2974c357067126164d0898493a327444888859905e21643d283eca5cf48344e152e58f0a0cfc19a527d8cd649f2971c291066d4b8608780eca5bf1c743e1863ea5bb0b5494c52db89821a6a1fec2d51076110421183fca5b3167c2c452d78a0e02328e4c83b2392100a45cc9bf11714b5646592d3911601ba8e4c83b0e4a0b6416d91c8a5a32324485c9b11215243e4b8890ea59f1aac37852cd82c202324cac9950e1127162e4803490f721ec4e248839106270c42052cb85aa1c9a964c0e90b1525864e98960a58f02140448240a58b13648a551dd90764772930c06f24c20f22961c12f03854b0616d81b725294afe3a1886ea4ef20ec93b52bd87760cfc244462788860ffe41d83fe8c47188c044862688bb20ec22e885ca52b20ec94a52bb82da089a95cc71b256f20ec22b86eca50320ec94052b5901205b41dc460782da180630387bd0c014ace3b58726a56314b42948034907f20bc41f88f1255f20bc3f9875d10b14ab615d86f08d4719ac35152ab8ce61dc426c88050d694aa62909238a54f0ac4155868ea54b19cc33b8292931f220c4c78708908f211c4b4c7091386274c4c7487f90fe25a24b1c9c712c54a8e05681bd0a5e00d2950c2cf23e320ec8f845238a4e148c01a529f8062070a94ec6b90d394a6e33a867700694a6621f92979076101294ac44308094a4e4e5894193422502948c7310b26144c05d853ea51f1e14946c9c5138e266a945c2a90546456a4ccd1cb133123ae39883190f0a23ac4e98998a4731d3c91c52898eae4a1e4178858a50b03a416a845906714a0e404816d07694a060dd91d091e349ac4e84881910223c293fc42324f1260e4dc898286330b0c1a0831893232644384527d89821a8a93dc70912ce26844ca52798e361c5c8f8527788aa0ff293ac72d24e720b441f52718b8620240b68608a4df066c10883f1080e1222936c96124d7274c4e148ef934223ba934c0f301e200a4040816ea4cf04a40a652658ffa0f4c4155263878e01bc930c90d1117265c445525f8f8a04c41da525d891e137292dc0450556092413b40c980820bec064525982f604940a0823724af229492ac9c1118d06c62e1863a835f06c400781aea4a703fc11951c5825a1f128a7c80902dd452e40391c4a23b452c88982a92239452e15282a72251451e8a5914f09ee451a8a5c4f909ea452a8a1c4eb09ea450a928c6730d5a1c9a927c24904ea09cc926c7e7073d492e1248274a493015c24a852109b5491e02a82cb059a0a4a922d13709da44fa921c2ad05560c0a920cead09d23aba91fc24d05b948f627d84fd0ab948ee15382a322260be4881523990760b3c39352378ee21484393523580aa0abc046414982560522919c2a5078148c60958191029148be165874f245b1494393522b8f1e16d2914c0570a020232913c2fd243d489690f80cb0e9e0c0a911c3f90381488628588250f1e1bca90fc041019123464e088d080030044000825f0e6e098a009c013000e000403784c3110a24ce4df8932a43b097420a887c87bb0f6c1ee808ca437142c0465219935226e448a5217837648562219206a3d704a40a7493f907247aa43ec4a70fae02ec334868312f221f4471893f23c21c1c2a0521381021892908c7790b1d483e0da81b90069474e2e1883923a6190429784dca41b274c488520b850e0d6c19d45b1847a058411545ab8b5602142d8520982da08b28e3d1c70c81481e41d82cf084210028f0c73d23c148163a6842d060d476e33487d90e6e476a901c16d0c054806338868ca3ff22c44d8889ca3fb20243e251fb9072149431f51f9906a1d2c29288510f6e18fa8fbc82f0872067420782c507e147d620a825d027e414a8f9c3d9073d47c621f83fca3df12c401a51ed9072170c8f5c52b0c7147a641c91d2a3cf1f5439d84171081479641d83fca3c72754489c9c71225478605d82eea3bf0db41f651dd85aa0ff28edc25d0d05476628386f2a3af1adc40951d5913226fc4a351d38a5647462e186409323271c4c851cf891e13ec3ef84b8a39b20c40d383f0a397274c4e851c98c7e471e2e485cb00694716339877305221ad2376c80310b91bae375808b0dd9) (ReplayFast.packedGroup 6 0xe729c3d26d10814e1639d8840a70722b443c53818fc648029bfc0a501d94df609781c0a6e70d741ad808ca6c725544be53518e7249ca9a4c2c708262104999d2e707e14cc608880f0a647046c1204847905a0b1c2098846a63b0a94931530f85761bba97dc36306c2023297ac88711f20d4a979c5c30c714b6e253867ea4df0aec3795269821e03c292cc2c31319161e38c8586a49f123c26f523b8c1a2042912c83324dd030e01c80c2a44720b499840a980a202a2901c67126c5477e98c92f491d70d0447551d3839649628e3c839238d274e022924e938f010491249c18fee4b6a4dfc2a9247526e602b91d290fb1cf443e49b78cd64dca4d8c8092405101641d84049223076448849af9066477a4d6c04b264526ae3359332934b1d0c9a849a18e864d22191c0550645267e15c930e932f20d498e499590664bea4c9c03d25e50c663ad831892ff014c9344977813e488a2d8c4490b611a8633586a08d3f19ac34f43f190660fc233fc6690cfd050601d81408d3719ac34d4261807a0982131c03d04c5097e01e825e895700fc25544a9807e12a2256c03f0959030601c80c0817b00e405e40bf807202fa0acc04b02b1055e025815682b7012c0ad41558096055206cc04901b1037602480dc81b7012406d40df8092037a13fc04d04fd0a06026828084fb013413e414580760512132c03d04c90a0e0268282828700ec0a144c5809e1312263c04f098d130e02784c28d3b19ac34e48bd938e22f24a8c9c712a125ce4e38976911b274c446494b93a625fa43bc99710ed24b64cb892c91bb265c46e48d5932e235244ac997112923de4cb88f6913f265c44f4937932e252a494c997126d21d64d88874916326c445848a79362229a482c929120923a649488e8918724a4461495592e625524a1c973128523064b988c0931b26844ca498b9342267a4bcc9b9136d23fe4dc88fe92a726e44a94931937225e2493c927126125c6493898c929b249c4a6493b924e24ea4b6c9711315248e4b8892291f325c447c48df92e2237a46bc97111ad21ce4e0887292572704495491d938224721bbc9bf06ed21c64df8870927b26fc4b64925937e249246cc9bf11b11ebe4d787ae91f726b43d7488f93561eba446c9a50f5d1c264c987088a3f24f428f437791f60dda037c88f00dd221e446806e910b221c0374879910a01ba00cc879003121de43b801890eb21d400c487390e600629bdc4a70e6a1f5c2a080b106120944341529d8eaa19ac94e43ed90660fb21fac83307e90fbe41983ee87e720cc1f94845905a2112905c447241518ce41886328d0319a434046838cd21a0a90ec73d2439125602b8494a5c3014497053598b3e4d6297cc2cb25f1453e029914e8193045406452a78ce24a9a933c04324cd497602b925ca50b1de494251d1907247420d8c8390361492e155924aa463010c918414980860522910c2bd24410a4e02a829289bf015c26f44e380ae138a26ec05709b9136e02b84da89c3015c270485d906e2172376c8370dd909d602282748c7b20e431e463b907218ea320c8390c8118e641c86388c7f20e431f51f98c8647e2067c041019d032e02080ca849f19dc12744998cea12620a7c043029d052e021814a81df014407740f380a203ca35ac6730d6947ae02191ea82df014c0b740f180a203c2075c05101d503b602880ec819b010406640d1808203420a6c0430299054602181508d1f19c434746938ce21a4a359c6730d651ac633986b08d5f19cc3574273808a09ca13bc04504ed09e60228278896f011c25b44b5808e12d225dc047097512e602384b8897b011c25e440190761002201c83b0805479e41691e68d2319c434846958ce21a52428c83510a14dc60289370a6db20b49b64db3905a36ca4bdc04512f51a3639f868ca6871d0c9a152df90724b7a952c0552549473e02391ce90e321c400c40a981d6029c0548726892f137c33a84970f894dd63e2813526e94de638f82db05b21f149bbc5c50b8e00d29bac71f26e9256e0bf803f12b54dd638e80af25354dce3ae869ca6e304442bd9370892b125426e5371815203b29b7c2d508a60ce29b6c8311066343a9b5c73704ba0baa9b4c45525694d9e6d68659189d36ce418882f1b654d7e9af936580ae18029b1c6770e3e09dc18253619aae196c6c8535782ca4d5a9afc7fb0c02180c24b84dca6bb3f0c84081d722794d6e0e581d71f194d663b585210b154d5e3108600a6ab4c64017812f05260ee29a9c7fd26320ee41d992f502ca0f54046497b80ea009c13b43d78ffa0f5c0b083b49237246c494897a910720b444146df8ffa1b7a9a7c437269d4c2e0208045080e4d449858a8f082e29329a8c36506154d3e3b1926b905a49aa9a6c17d24c54d2e3e88733108320b4420534986ca0b3c18248e5934223929a3c1d11ce5210e4168842a3bf0b1c8ef526b9082274693589d0a32b467c33d91949f8b420c7e281d7227d3e164888f9103a2432a488c1cb03ae3e12441c8831221256e2ea895aa68b17d43e2497b93ba4aba480c97b134224029a1c041008a0d641658304a68325e44dc88e2a66b1f8499a533fa0020e147e95219a4321eba99ac043008a4cd299ec2971dc14ca6994806e880b0c841938404818701bc99480c2a6770f4c21f83b2a67304f493146df87a611241d9468d8ce2)) (q (ReplayFast.packedGroup 6 0x159c388855ea9f3156c2a48726919b041c4668594a9ef0b6420154f582820f04a79c90f115553c60c7814a91af235c49754ef865e5352a76c69904fd53ae08388c9129208d42ca81e70ad252a2a74c8ad11b2055413e81e7061a03aaa73c039020621e2354c6a90bf2137aa72c50b0b6a1e343c587268287075c0a154e3824a072c0a154e18fce1a522c6c93b116d161e2c3858ca9bf1dbc42e434d910e23e41a654dd823a16d2a6dc0810c5553662a885b4a9af045c2d954d58e9e5052a69c08b010616ca947c72d251d53462768888a99f201c3b982910d61533638887250605532e3a694c98fca2142a63c2a1007a012c0bb92d2a95f05fc09185ed02b149164c2888e8db3139436c913f248a13dc27994af22715316272862c8d131a2413b54c380d6019c036825f11ae22ac44b94c18282003c05e544180d6019c0088015288152e6414862ca96f178c31251378256052a36cd13722761b6427288230c59510605e9441028552d62a584b492df227c4b7513789e244d42759137091e13d489c84e52969443e04f80ca9d4f02ac0e146d98db244ec278913509d644dc24784e5096a1b6489d84f1226a13d4a5b46d980da13940cc81932242411475386d9297244e427484ef09ee44dc89a913f249e13543558697221e12e433c868b220e0e1412282630502236446754bd91ae22aaa5cd4b91d4e52f2a5fc8ad02b152f64118622a977123c92786d7097152e6272913f248a13cca57d135091e52d236ccea709ca52bc89c94b9226a13cc273913f226e138404086d90b6552e675394af2272020427285ad1d4e52bca5b54578282515c0ab54b5a96a12d2a58c30d01dd52be27284e909de44dc9d891349d4f02042728ea7295e16b489c84e909de44dc89a848f09693a9ea5891351d4e52de89c94b58a9644f2753d4b1226a13947538ea909d213dc89b913f0bea17e424794ab0f8952c63108081010e139427984e709de44fc89b9139296252ce3c785b2a96313642cf86f2a95f1394a5894af245644e2a57c4e509d213bca579136a963139489f924509e652be26984b5226952b604880dc8db31b6431154ab8d0e12e2141c8df050552a604e810b01d921668e5920d10b1529e3dd83b6a94b20cc3d5898d122e276442c47ab8f421eaca51d2872943478c1f6549f8a561902a4ec2b304ed4a3e9479272a9370ad413a54998ffa0eca96bc04725ad005e969806f116624ec0ac80170985525e27a81070b3152562e18602a92725e440954918ca23692a47c6f7250d523640a948b911a26caa44d32f0cfd521e07d80f92231521604b80daa907041c07e8ffea90317545e1547f900e1ad2a3ec763058e49aaa3dc4f51e8d51e61228280a7e34fc406f496d91ae221a369c88712da1b4aa3bc5eb1cd151d66e786bb1b7951cea398cfb0fb63612a39c7cd0f9e335aa38d3770c054ece3ea93b2a49f13ec927546f89721582a36c24504bd51ae17c8274a8d3394c1c38ecea8cf1f4441f54658e762112a31c83b23f951860c98150a8bf0b3c200436f83da078a129c36f04a60e32a2ec11301a1516e3b8828f0d6951660a09457914a22baa2ac09f0385514e05281c2a8a307f4802544f85464b4aa26c7f724f9512e2119449887e0ffaa23c41b288b1f4c9c2544388ae0ffaa06c7352819510644a88a8a87f14542a0543d8ec632d2a1dcce11b6e0974642543985220ee2a1bc12f02dd50d69aa82930056070a8e6c2c7239950ce040814aa8630944340542f8ee2201426c86aea85b09743ec8680a49b0f2c926542b881a26baa14c81d0d5d4f3621093cca84f1f4c42154258fde26a2a11c6fb07e5508637d8844a83f1bec420541d879a0e72a0dc2cb060d50661658338a82f1f9c3e2541585961c9aa09c1a707e5504624283b498eb1ce463a540f8eee116c42e540d894e1a0aa05d37923c94e263f39388a81320143e253bf8ee24efaa03c7e72401501604e8034a7bb1ddc9ee53fb88824fea9d4c7d52751500e138868e98eb1cec63a52598eca4962a00c2db08014ffe35b86b0a7fb0b0c4c753fb85aa4ef29fcc41927ef1f54421431d81ae1d9418e53f5923e229c0a053f3911a270a96ad2d504654fc6444889ca7df022c9f6c0870c5947ce3f091f29a3f1c941834cf982261582663ccc719f2102c68f4cc78832104c66353eb8106021c12053e98d6e1a3a9f3c085096d4f9626a8034a7c702042da53e1833a0fba9efc47110b94f76227885ca77310649dc53db914a22129ecc2710e921a529ebc0810c594f5637c9272a7a70db41f953d18ef21c9a9e7c47910554f3616791e4a603254c4bc89a90bb60df440a4597a602165a9e5c9d510f649ca9e4c7330fa249ca9e3c0a701e54f1616793bca787028490f53c1939a23040f053bf89b21612410c7710f6e1ec426c86af104217fa9dec41f23c9477622091dca7774cdc33f53b9827e077a9dbc8f110814ed63b986aea76704fc20c85df108225544e653b1891e136a9d7c19d26914eb6097914ea75712fc2c253a9883221029d3c7d326a1249e254892700dd4e964e088112747252c4d953a18e8e12cc900539f934e27529cec3bb07394e063a29380a73702940755399857a1bba9cbc7cb0d76204a9cac2bd0de54e4e47c8886a72306440a6538f814a03ca9c6c88711f20d429c5c6bb25b71cd496d538984e2) (q (ReplayFast.packedGroup 6 0x3c447308f0f1e2e17b42ea8d651ad152060ec8c071e6e3d34a34948099a31f0c3da87bb0c0a0e8c7508e311d5a3a5c72b95e31d6617b41c38cd0ac6700ec01f8e42ac63301c3118beb17da2ffc3068f4cac4f587c6fd81d71c7d587e0ec962692473b4433996231daa248c7228e531c721a643c08dbe92470134083803b02f6248c60384f703b23b9c3c092f4924705ec01d81071e7e587c2748923110d58be0118071019535063dd87c30bfe1c5438e85851c623abc7568eb32bc635021cac3952b6158b6afc814aac571d3438f842d09060c0cb10c3cb2b613b5676a8ee12c4238d2b14c09d01dd589e0ed8de8ac4b451cb1184f709ea3d321a6c78106993b467688ef905323b82768c2a7053a3b42b0fd61f1e412d4e0838e4b1ca638e4b12818316a61e0447a8b5d111158960838e531c721e041a956239e263d1c723962183b2301ab0fc1d9083958760cc961b89fe18b2b0cceab03963a229ccc7932731585e0e5895b824a256ab0ac98d122e0fcab09c3131c5536767a287811de9366e33886731b2a36743628d9aa73b1cac9ce4c078ce219cc603561182ea05ec73591eb1c9535062b685e91a81583e10a8211076958360c78150ac17230448c4d818ce219cc6c18d7d9afa1ae46c04c0f8256053a603cc0f180e301636086c5180958266798ced19ef1ae467b5605839a5812b03c67b19d9581607f809303d202f4b01c8910469580646288ad02a9499e338867724b609dc0439267294d56c633886772b6157fe338867317f61aec5fc55fd9e0e203c7a555fbabf636d43628dbeabf71aec3608db691fb483447e55f98052032aafbc57f09b957d65e486bb178d57ce33d8eaaabe3496ca5355ef82ea055a496c92d116557b608292f49acf013c0258e669acb19c43398d670d763592606c7bb0f86180a603c6710ce6303435d8c06abd7038c2c555e987e61c1c31955bd8f7656f2af3c6710cee579615b8276abc73aac2ea8eb2abc319c433a84b8abbf01e40418117023a480a1a6c313069927be4f589ef0119279e4f289e7011957762a58503096d576e15883b2a61b1eec98655ab808656aaaecc7bb0ce619dc1da83b708be0a4aaebcecf1ca60e147854c0f8ce219cc604cc0918261ae460755d58322054215fc287057d574e338867317962f2435c8bc6aba356bc5e155cf8a06045c2a685b4ab9b275448983eeab9719c4339807700ea1bbaae4c437123626baae3ce0903ae393aae2d5a91055570e5fd86b917f95706044815096a719c43398b5316b21ae45b054d9822e5362ac4c8892b114e4e9c9834aab7f496c19a55bd82d60edaaddc1170b5956e632d8c38ab6f06e40da929aab6b19846a255b38f761c5438e87c300a6014402b86090b1e2ca432d8afaab630ad413b531f90a64c8498f55af9d3a3a5c1c28e30ab5b0ab414955ab8256027c94d55a98ce219ccad3c089010e1bbaad2c63f1b55508e4e589c313164834a118782ab47142c3c995a1823a16caacfc7e310a156763ab87ed250d500e3f39402ab37194468552cf8a024b3a445c88b0c315666443890f2465565e385871306715656494895eab27496cac395918e924802ac7c41f0c4d4b3e15892ceab1b123c25c558b8a56162aac4c8c90471453e8a787c4ab0f0924139516b822a487a74fc31722d539fe40383b49c7b0b648f24df99cfe37e40e881cd1c7a3a7c0c7814cab0b1a5415b9200ab071d3c184558183260522a8fc7cb2a3d50a63fc94290f8933e608d8cf8aaff04349cd557d99461984611557b80a601441165579888655d2abbc72505b2271431c5575837655ce94b95718e4a0b6416d91c6a56f1da495b556f8a42167c9df556d8a4a18e2ab5d137073d55a63fe83b4938319ac4e05567831205ba22ec77508b9559634d9563902212fc30585fea74b1d6433586c1274955863ba86ecaabf252c4e1555d9396262c3c1555b8b8617faaacc4d9100a17fa993c889264d555e3fe9546aaab1adc3c15553a50206ec3929296aaa31cb49e5554f813e1002aa6c1bb07fd552e21191f0aa930a3c01a52378ce648daaa3c83b0f89551697689dd250d550e29291d0aa830b3c21091f0aa7f1f9c138953d88520e72a9dc293076554e626c8606aa6f224c05e5535a50e1c041f645d191fe25e44d4838b0ba22052a99c81312f22672a98c80f0bad54be4c6888eaa5b4cdc4b3437d86fa2232a95c6d7105554a641b952790061f12a92c2c507d9548e35b833f0f09543e40387c4a73b1d5c3f686c52a1e4a1a1b1c30306120d8c0654c9b93b2275c99b89790d02204c128939c98c31cb4630884524e6104c3e98c9aaa43545c4ec4c618e5a31842038844a5430e8c1ce819102953186396884524e6106c3e992a118c125ce4b9899aa927524c4eb551d8d8a1a04a8e8812aa3f1b1433f551d92e626d29ddd3bb137550c699b9430aa371d1c2ae85652402045c37386e501195466185830704ce0b4401a551793161e12a8ac7bd1055544e3fe83cd076954463ea840d1081500e3a49402a81720eca05550f93321e0aa86c7d324e5542e2d585b50222163a0afc02f0052057ca385509a38a53c2a83c0f903d608caa82c38504bd540e097816f043a201c14783b2aa0304c43e254ff813a042c90f80cb295203aca6ac5210ef25352a7ec773066953eea7488788acf1c2c38c85608abf) (ReplayFast.packedGroup 6 0x588c76a9625020e01345a9817b111225242ca856909ba181449196312c8207646c08efa954f021c03a871f12da4bec181485f8cea19c43da842d123e12e44df8265045e58ac33b8aa700a6015c0399137073e18b413b8cd110be56cc5bd4aa78ce21d343da842d2c561c7c33b962d154e020408a956a954f1d34216962b2c5a19d433887b510a2247c25c89bf04ca1c7c4b682df107a02346cb82f9013e443cad5929b0aa2048455395f52c3e520478593f51ca52a9e17c87b5073a56ac5538efb2c763c42553d10f0aa256ac0ec8aa71ca613dc7234f119e223c826cbc1710e9a10b4b1586750ce21ed448f84b9137e099438f896d0cee0b7c184827706f20e7c09581932536023c0528d972c9a58dc7908f0f1bf63c5c70e84f9055200fc07f9642ac6f076c7058dff1c0a379c27c82a92c6d593677d81db1bed365e6cb964d1e423c5c4078bfe92db01140208308923f26fc132962b0e9a1ed421688510e3e19c433b883d00ee01fc04280890116139448f962d12da57d4ab5c3092ad609dab26c83d083a248444a92671c1603fc05e4d979b2e3c2aafac7b505be0be404f95ab073a4a6c090961f154e4fd47858ebf070e57d29fac17b2c764fd420e561f8f6a0e747908efb2c7657d24b6d62d05be587c7908efb05520604b2682f9013e443cad58ec12536155c2a896332c7604bc7878f131cc219ec083804b12d9593689b9626ac87203c0249260ac3f58b40ec8aa7226e587ab1bc03f101e012407c9260954f19c43da82df05f2443cad5839d1c66155c2a896331ca638ec7238e4305420e0433d8181020e2a9c4b6562d8e3e19c433b87b5060e0c0cad59642923f13940448085137e0994b15874d0f6a10b4428871f05be247c71696490302593418396372ca2073c74a8e7b1d120aa4082803f2c5a1544b1e8e8d2ca63952b28c18109ca021403f80771e423b9c78782a9020a00fcb2880cb253615440948f131cc2594e3c0804b25e95946044964f8052052ab1cd2d3101e58e2b26c42d04ca247c7168089137e58ac3a687b510a2592c74081cd1bf60be41ce8150ac97592471686710cea1ed40ed81cf1bda3a5417c8d65073a39dc7449461070219ec747880f19d9592677d81cf1cf9247e04589bf2c56247cb1ad2ad178310b44df82652c560b7c41e92670e3e100c33886771e423a54b1a82771d9e0e045e0847107c63cb2b1acf210ce219dc3da8379073a1074a3589211c162254b03c0ff27db024c05e491f8e3e10b404589bf04ca58ac3a686710cee0b7c41e830304ee0de4956818110d6301c7908ef9083a247c4859232a55b3c2c933c86b180d26fe33886732c69235e46b82a51dce073c73d48d7830226fc0e78ee711ae3c3a4dfc1811cf63a2446bc03f2bd90996338867311ae4fb4956962b0e9a1ed4216926727da1c7c46b8bdb073e527418484871d3a38c40be95af1d2e19d433896471d560b7c75c89bf0cf657d41328cd50c4618b446781390bc6063445681591cad5276338867729394fb6338874d0f6a10b493388d717b658ac1cf871f0cee0c0c9f6827697b7064c31648d78cea19c43a687b5085a499cb23962b0e3e19dc04280890116235c5ed83070606032c13b8029223b052c1cf4bdb8a1213fc28684e50116022404286710cee0b7c2438e9d1d423aac75c8eaf1d5a0aa4027911d28d62f6c6f781030a7258f40a58e57025605dc73981d5018544767508e9d0e3e1ed4184839d1d2e443ca3083811ce638c40e995f491af499c28484ff0a1a139404586750ce21d343da842d2c8e58ac38e871f0cee14cc2b0911d073e09dc18184871d563ab4ad78e97091a3ae416f89bf0cf6099446b84aaa23b19d4338874d0f6a10b493396470e3a14242b084ff0a1a13940458089010a58ac33b82df28c258f41ce946b223a3a74aec8240a23b1eec6b383b508e63aac75c8e9b223a3abc72b803f02121e04b0356478a0a12e2933c74d0f6a10b442892672c6e11c433a867124ce12ec33a86710e9a1ed4216885124ce12e4045962b0f761c7c33b8557061209dcb22d609073d590e1cf8276ac6f1c7c33886751aca0c1a933d267090e11cc38f842d0e9a0c0c338962b0f6a58dc1cf925b2c7d360633986710dd60e0c7908f0f101e17546c056419e063c5c1c18e4aac7f1eec1d95637ac561eecb04d63d0769581e0bb92f4a4cf19cc338842d10d61bacb1586771d3a3acc7558eb9007e13c44079607008a3604af18e3124ce58dc1bc960905f21224b1e94a7088e0a4ab1ec1870252052ab04c6730ce21bac74e8ea11d7237bc0c282a9101e301c0ea8e730256052c03981872536395c052804b1c2603dc9304cf78ce219cc407960899e733dc679563bac7638fc1c08e32ac770e0c1c28ec0ac7324341e256079d423a7433887b51d2e0e741c09606ac6f021c1368150ac6b21ac37555ff8aa2032aafac6710ce657d45e654c185460a7475d496d92da0992a40c4f709e63cc2788c6710ce6338c66e86bb19bd38b671681d9039e38ba716ce3f03963a026cdc0ff020e380a6cbd5ff17fd35a6444888511262f7645294c097b719c43398ea11d7237bc7188eaf1d56077429c8bdd17b61aec5ec4d658aae12ea668c7bb0f8618143388cd11aca39147298e2d1c86392c71985ed0cf6366c6cc86c11b2d35963e187b50f7618141d194811e42)))) (q (q (ReplayFast.packedGroup 6 0x1aa635490bb09da430c27490bd09d642fc272971727ad5c763fd8608a7af48ac41193d6ae2f1aa485d84e92e2e42f2b8dc11101dd5c562b4857f2e2a3f9a90dc2bb24355c6605680ab0e4d1aa6b8c86a8ad5f079c0fc8fe70afe4dfaa55c11b0b6949be3c9926ea68b045cb5740dd80ce01b42728313012e09fc06e86970ad21372354c48f09ca42f427a90bf09ee430ca5586a92976188a354c4f5217e139427b90c30d52398c7309344ae335a0cb8bc54b21815c5610280daa96b07340eb909120524304b3390bf09e213ac27a90b9217642f424794b4ae2704442d657118ed61484b87c7410e4d5c368e381bd00694c260c49308ae17144c29d5709a51a1e1ab83c6750ce61f0c3dd85ff2e0b13f426e5703913222b406d800f02a9536e04294da86770cec38d8332ae0319ac3aa898eadff1b5ca6756fd9976452c6e256fb8a4a1d2c31c87b710a1567e3a2959eadf347943f2871310a15bde16583572b2e0c1ab7ac44707695bce20f91f28aa720e42a9809f25be595a2afc55f0ab95bc623983b4addf10445e956eda536473c3e256eb887e5b4ab74c6750ce2022425c56e7821a4dfab72c7bd07695b8e1e583b4adc300b401885c9038218fab6fc77d10dd5b762438796adb7044cb6cc09f243d5b5e3fb860d27495b56429886eada70f4c1da56d18e5a5442057c0c505a202bab67d3611ba1157e3a7921f0abd5b363de87b72d97121441556c9a5a6257c30d56c78b0e493cb4192490ee2162a141c28312715b160438624ad8704cc3e256c1812203dc05f56bf8e8e1a3ab5ec8b302b15aee122827cad73009400e81930a120232b01d603017d5ade27f808caca7025cb29430b8072041c0ba81e900960c2ab5ac04f264d5ace0f78234ad6313f42bf84daa97f52fc45156af8a9a032aaffc1172bfd5ab640f881b2a015aae0e581e904695aa63c686f4ad4f0e14b0f56a58a1a5a6a185d2d311660552180c3010e260c2ab51c50d0c595a860488143118e08d20a1c1d700ce4c4445280bf0946050ab4fc5e302b15a760ac94af8b1a131a496c56d098512b62ea848d295e24b4256569b832e58daa87c02f2a1e0a4ab4cc21329fd5a5eaf79313a62608e2b4ac1d12cfd5a4e28384b8ad23140426f568fac3a1822b46c5330c995646139959104ed5a2e2ab80caad13009400e850326115a1e08980caa4af050492b8232ad0b044c90f43ab8f620eac1cf5683891e13ec25a56818a0a1892b3fc093017d59f640094caa65b05d40f4932d02ad59ee0bb82a902aa0f1cb3cc90f116959de1089436aceb0244b39c0f701b559c6a80816e875b0eb43e2566f89fe136ab36c8c7047559ae04e810b01952916094822102dd290e5228a43011959a604f89c6accf04acb0054d1809e5342b32c01d004a023200dc01b00460232a79d1c502952f769888bdc828b53cc0a256638102021431656618ff61fe426f4927809e1234493522b8a1648aab2fc2bd0de159760fa95eeacb71dc4358565985e65392a71c17b29c5595e05080a30e4d59562b881f901b5561e1559586aca715bc06d565183fa5212b25c21729fd592624686990989590e10f939aac830634a1b563b8216487ab1bc041022602322bdc57b0b021c9a49ac5090b6912a6273848d098612a44958934a9971dd442e442f885e532ab1ac5ed02ad58ce0928385028158c617280c0ac570134b12c8872c47243c1e0428191be0a025e0c1751781587e15083c0ac03064c0a55213810a484aafac293005603aaae1c297048a098a002c92925a600142615589820a5622ad9c7410ac90c86053832101dd486e08e921aaad700fc27892d2a96b140ca5a4f63812e03621cbc3972ba924464888f63039e3daa5d0cbaf174a10dc5d055078fca1f8c13b49239246076c0e78deca98317b47385481a4860c8c1da43c383020f0a9fac0a525354cf6ae18bf8a55b3c840e78e949b2f1c7c6cb5267ac763afc77d83871c753c4607c8e2484cb21a41324d97861252741834d798f023aba69ec3cd2b6133b6718817f1d6533ae3608d7899d30e0c0be814099a305cc091815496a71eec10c821707712a9e35c8d3c924319c43398ce919da1b04675491fa9023cdc2778f46923b530499e8ece91af005412f485f870e51b220ec7910dd50d860c1817b1c95099621682df107a58ac13289bf123e217c553836111ae4ab40c08b5324ce3be474a82a5020a33447388d97083a248448e88f7118e0d2ca838233061a38ac0f38ed5821602740754d9786f20e0c6c0d1eb1ca533460c08bc1824e07a4b00823296a7499c79048d78e9a10b433a86710f6a214425c82df1c5a5924b1e8bc1039e3c847878e6116a613cc02594d90efa235a5e0ce951d12395473d84f30096235c3be878129b23a325a9cf211dce398478994810f02012c46b4361954e10b442f86750ce21d343da8851123e12e44df82652c560be41ce83611c5a5924b2594611e423b047878f170cf6203c6dc4361ac56217c4df92ad06c22f02553c85f137e0994b15874d0f6a10b4428871f06120c1c15996352c96248e74081cd1bf5217e216871f0e9a217c491830905660c1a491c74d0e3e10b442f9243052a021c04180750cea19c43da8851123e12e44df8265045e58ac4b687bb0e2a1f0c33982df107a027c88795ab253614cc2a89633025e18b455382b30f2e) (q (ReplayFast.packedGroup 6 0xa4435b92e4ad7b1db416583590e860cd492d8302ad5f4edc37bc9c30e021bdab55c5c313615a9616587430e4d5a868a594cf0a02136ab2cc02b005e070aaa7c82f0ec60b1c21b898d122e259c1fa87ad0c6554cea99878486c700ac16683628143033c050954eacab105c161834123ce4dacb29c8e9139d4ede9db9286ac935444973942aa7c30db420593e0aa4b0db4204952499d71b146755225843a4892a8dc7df2a35000e0258002800b13ac002563b8542588a493c4e7124d55de16d9576a85319cca14562d8e1a58b2a7ac17d29e94e963fb93a4a92f060ca4b537990764de224bc057092d122e27a848a86a313e41a8532d824e4cb2b0fc1752c3d543e952950e895b13ac256430b824e0c2ab1ac1752d551eaeacd8d0c82bf01ec0af46fd8dfa1eaa901c70d240523ae3ad88eaa3a700ec8e949d38556274a00bc4eb002d4c260299308aa7b0f2ca9e56338c865beab18c17d2c65154e2a88552ac5303f4b295611820258c2b03c0fd2ca958162799648a82f19c4a0b55df82f258d2ad1c52f2dc1217e14b885eab2b060cb08558d82ea5812a76c29d29d954161509504a977141ca5d53978fde4e5a344c5050c51128e15b84a2884f109cb7c4527856e1a22057c527015d29160c38a44a8db0a5ca3655498e1a577aa8fc72b2a3d365e3868d96aa7f0734b0354e3879a52624e0c75f1381516e403945aa95b03dca56546b856651aaa43c0fd290d520e084948298eb1cb463a49b78fe626da4d6c173135926ae3f989aa86470ab4191533b8ffa4ceaa6fc09d2c7553160c791368643043c19044fb89f65632a5cc10b2c5152d62319560a9631414af047ff8ffe537a9ecc7e727b14ec627d93b0a4bb13ec92e524b808a492aa20c77901d20cf2a0dc27b076549be1ac941aa1734bb44e788428def48341f64333a9620ccc6ba872d1ae2494c1998d750e5a35c41b2926f1ada1bdcaa08d0721725104a5a90bd0fda21b46b954b5886610dc654876d05960cd2a20c36d2176334a85cc41317d50cce923872924de35b43f1842d10a221ac6b8872f1a4e2fac3218d6b10d235cc4308d770fda1bdc85d8cd306da102c85e8433087210dc32a8c3b1952350c85c82cb01d20cca937c72b0e6635c4861c86b1ae91bde8618d750dee35b439594408def52c437b9247aa82341a37bc6f7218635d4a588beb24de35dc4348d730fda42ec1488cd319520db4205843721791bde8618d750e521f8ca58842d10a221ac6b8872f1a4e190c6b5926f1aee21a46b987ed254e19c441a827b0dee35bc92386c10d3a260c4eb92af0caa350c29095410e4e341c3bc8437195152c68618d7518f61cc4a20c86b1ae149be86188611ae9430e3968d712186494e4328d76a1871ccc6b686710e72349c39d8c7b0e5a35c439495411a0e21b46b987ed2176334c1b6840d217a10cc21c8437187632a43b682cb25f203a46a186551ad620e491650bd8dee1beca5150bb879654fa85cc35706be31ec3988d70838f0ae40e350af856609ca1cbc191072d398e25a96bf0971398608b80d0872f0e5ca79492d843624b43bc939a925b086c9bf489b8bd2005caca8618802f17a44964005809e17b4001c017000a000cb5e4895809605e4444478d84e6501c13a46e98fbe1a3a354c0552a9115e62b8820b01bd128e3458276891715c42ca43518552061444442438e861e5a0a1c14b02a200a4b32826d243d033608a96d880db043c9cd406b8e361c942c7406184863dec0a180cd00c2424435490b909e242fc27390bb09e6430c27790bd00d6019c03684e50c5a188c0408197213a5abc92988c5118e232c44c931111ee122c85984a30b5a16cc299877d2d8202fc1a88fe7011e52c2251c6a92172139c85d84ef217a019c2b4857f1fce024406d449da882530a245d5a309b249ba121c6a9217213bc85e8061048642420a1c06121221aa485c84f1217e13bc85e8143032e4274a5a8f7b048703748604143819a1aa485c84f1298a42fa06ec1170aa2443a066c6a9217213cc86184f1104642fa030c6a92172018481484f1217e13cc86184e510462f6a030c061024a066c35490b909de42f403580670236045c088909d1ef63e147f381eb2d41018635490b909e6430c27790bd09ca0184451889929661aa485c84e7217613bc85e80670afe5c5404b8fe680c3037484e81cb0d5242e427390bb09e6430c27790bd09ca398c73090c1091642b40308f7b29b215443c5878d0b5a595c2bc96590199018635490b909e6430c06e909d0396122c85682b7024a01ac0a0837929c6127425184e7217613bc85e806700c2017c03684e501265a540a18893113623cc43a97150486568c2d9827321661df4b8f448b8d5242e427890bf00d6122cb1981992169037606e97211fcd037686086a9217213c485f819709ce42ec02b84f3218613bc85e806709ca025c06e808d2d4a01147bd90ad03a2122c45188a911322254b8a80bf0a6616b2245c6a9217213c485f84f3218601ac2729633297242d206ec1250d5242e427890bf09ce42ec27990c309de42f403584e5056e0af415882bb215a42d485790b3070a091406e88a9028207447bd862d0dd2536206ec09700c2017c46e889f10ee122c06e57218d5242e427390bb09e6430c27790bd09ca15fca59571f85be0d4ab8bc1eb1ec54f5e385871b0605) (ReplayFast.packedGroup 6 0x30bac2ac59f0a421582c29c4630dd9614668c93c91a21613e13d97eca8b3048c0b99458abd3258c48995e8a7074e0c0ab57b1ae325ec27c0c1dd1f0161362319282ae6b5cd4bdc584b8d6e1b04a678db4af5f5a8c28697aea9171fc4a45923aa82b1d341329414b093141425e584790021192c22c7450d295da602380450d29141ebb48506b08720042ff44658eee119442e48178f9a254c4bc8817102a1adc3d19307a60e4802c20c46302da08aac1fc25107195e762dc979cb07b5d24951c28b254560ee2928562b07319ac3af851b131960de0b585c7026954c696d84a72a6160d640383b2b0671b54a6754258cd65092c18c60d247660342eb582f908660b648289ceb05714843b587410c1a5d8c91d85d70bb60eec35b849b026e090c2b082fb05f20e6ac14c7bb08aa4a540db931903664a6abd2c5210ed61d042c2935909f65e942b0537990124de2bd2c0c5018e03aaa1fc9c312c25ddc2dd89c912a6272c4a097a5287d501e39f940687f302ec7dd83f91f85609e38e87c4b04b13e4b6458238fee4a72c10c7710d5d607e3e9882d0b725e8ac0ed7212d41548e35b981897ef069c0ce8bf6851b0a34a91581ba4960e82c0cc7fd0fc20f3441558178cf612aab9fc7df2e7d54563db9514b02b07447cc5813827e2ad2c08c7790b15603e0dd9294b01b1adc24d9200b0171fe435758099386210ac03c1a52f35601640885cf2a3d600e0ce90f6afd7204425f97eab00348344b085bb034a5f0abffc1cb0bb55fae30597eaaffb015402b86b4aff71c9418248dd84fa237445957f98d8248eabefd7df2f355fde24d8690afeb1ce428a853eafe706ec2ac57f184f61a8abf7c24905255fb63aa86c10fde1a72bf5c8012ab55fa698a8234ac07024c07f81cd2c055166a2c8154afcf00ec01f85deafcb33442f957e38d821fbc40957e18e8e1a42befc19b0ab15f7622b9746af4719acbd157dba38a053abecc251049d5f5e295863cafab0b5c1698034afa72504b85c5932e151dfe29592c88a77129c3eb86690a2a1cbc99b8941131a4b6c3bf853aa83b1f84a0e57d188be50e2be7c6ff0c654b36070811e9e0b08a411380e12599174678285d093a7274c1cd57cd8b861f12be5c75f131d54e63059538af930eec94157c7806612c4b9f523b8f9a48eabe2d58725695f0e319870707e15d8e3e69762af831c1c1f957bf8ef214ac39357bd894e547abddc09f03915ee614883b2af6f0694bbb57b585ae00d2b9ad4cf2e6a452a91dc7f124755ece083932ca3b31a3c34a82bb2d06452c8ec57b1ad860722bd7c0870de95eb682f97711ed55eae8bf97711f754d8e9b185de92e71d64362872b094e164ca8f89730f055ea68c595d520ed5e9e38189a8af4b07442ef57a38fee26a29ffc27b27fd5e8613d979f87760ecabcec60d0bb517463e685d0896b141425a579b8b76146c319527b8a2a49eab8ac2cd2e295e660228041060111863bb84610dd92fd60ce81a717e9141ea7085070d1d5e5e01680310381405e0fc9016a8074f64a0185078a0e12d2bcac5210ac548b63a0922caf2723040f15791a9be08a2bc7c0bb0e7a0bb293dd27b2eed5e3683b8fbb03ae44c2bc5c73d13195e26801820b21395e1e0ee9130af0b403410590a6af0707d40fc8fe69fcb3f9484d820b20013f960fa81f91fc95e06812820b1fa55dfe0c89136aefb0b5420052b9aae2100a8f7c7e723dd156622b92b9252d151e2a385590e4d5dee2c8898b0f0d5dde2dd9776aef343ac89381cd1f655476395951c9eeb07640ed8f74aeef14543195775acae032abb9c52125915dc608a80d0aedf1c2c38c855c8923124425d552d8fae1cac36285bb094e145433f952d0c655db63ad8784aed71fe435851ef8e8e48048f7868eaed309ac01a529f805a4a7abb3d65722d55d96037894d0b295d8e3f8860d10295d8688d906503964392bafc05709ae00d2baed28326d25d6e1578292aeb3045cb6c4ddf8d72377ababc18d02dd53f614894fca873201ca1c56fbadf618e26eac6c11ba95d56183966b06755d4e2dd8632aea30c1cb359418ae9f014c028822aae9b5a0c90085012b095d2e94b87250c79271641d92970f8a5b0c0df89c4ae930cd4970833cab0b56143799200a54f4a9c1495747a3ca1c6c37657458e620bb2ba1c8310b76269aaedc68f23b21a529cac68f0d2a141c8ec93952bb55b5e3e696d6ae8303a411451ef84d647bab9fc6952b0a09cab9ed2dd0b8606fc2e491df051600d2b9dc7410ed614849ac858529be13ec2b052c98ef24b22b9cc2d508b24a5ab9bc5210e824d64a6f8562a863027c06752a18d8a1f2c39595212b3a0cfc4ec94310605447688e812b0746526c1cf511da54209d404382b522395cd615e85010de95cce133824eae63062c0b7572f8522201ca6783b30d6e0eec40955238ee60cd4a9186b0ae5b038c2c3572b825205ba127c2d30516093ab94c7330fa21a02b93c5250c795c9631d863d0b9614c401a5723851e093ab90c5c90a5e18e2b8fc74f0ac948e62929238ae2b099c12756fb8f861c9ab7cd5212b3a0d0c1a289d92df223bc0268049063d5be6ace89d9266e547c4eb89792a421b143f696bf10220614ab5890d24655b863a182cf060553deb2c94f6ad7f1b14a49d4932b3958564199614aa431d5c395959d0d8a5482972c773299e))) (q (ReplayFast.packedGroup 6 0x1184bcf98530ea66174c3397ed0d8248ec9478cd9195a0c44c4258678f9a337c6c59863827e5e72c2ecce11b1a36fcc2dc36d303d5e7e3e68413108627244a9985d321e04fc396979d32255a3e5fe8bdf17da5b5c3ff8bfaa6db25ac18788030f9a202c2e1846131821ffc432870b0e361c648e8819b31da27244e18979241a4db41dd83cf090611e49aa946f02da0704c87809f2fc60c1cc86546fad1e180a9b6c7cd10060ecc3ff827b31da270c90689cb130a066c40183b5309a05ac0e0990f0056027cbf68293321a0aac156830492d7200c18794cb11f625ac43287ff30cd25ae40187cd10ca25ac20988432dc658f43ff880307960ecc13d89c912f2272c4c294cb08c209bcc4895fb247509be3f3826f0741407e152959892d7202c311880329962ff45ef8bed07965b8cb6b860d07662fec148876f177a614c5d3897f203d23ee40194cb106e170c23098c131fe505c3ff886507965b8c3858719076605ac97991d10c9a5e5c0e0802b013e0a4c04594d328dd0c3e401936d061e36b468c8c010b760694bcf8ce5081604fc40698072996355a406c36d0f9a25944b5887f12a623fc97685db07160fcc406870511f55e7e1878dad1a3230040d2880310ca3724323880b07960eccbcf86231b22183487f81c5296a615e3ff98fcaf3f09ec6d68d1918020694323967d31fe355c0e28c4f300e43dc4b38435130a32e4bf682911b850c3e432936d0f9a63b44e589c9138626144a998632f3e34346628d1517a616ec09f872d0bb61834685967d08c2340cc2b8c9d0eb21dbc68997ed0d8261bc187928eaf3f1ffc9b6880310ca618cc2d87cd31da270c4b089cb130a2724c8394cb12f263e4c84827b2f3e63eac2dc7ff2cfa1f34c7689c312c2272c4c289c908c2616cc7c827b256963e63e698eb0b7663e4bf6942506da3382c7ccbfb300e3542c2dd85b321e1cb4c8098f8b0c71f34401886531da0f2cc3183b304f6646ac76d27331da1cb468a591b8ffe64664e5898531d6532cc8497ed1b16193c6a858eda4e6210c396841317f9618eb3e98ff31da618c61758edb1fe200c1e583b32dc658f4432846131da10a41cd826d04ce1ffc14958ed90060ecc13d87cd13a6101c42189cb1386261490687ff31da63aac8bc41310856456180874904ed644e66c8c3d31ee32b2c88c7cd0b7218343f88f151351643e6708c4b196a10d4c4252bd8d825f8c95e8784b21b320c6598c49086a265280fc43501ae407ac85c411288962162069884b213354c3278d8cb20f1f346868da91b0e369c66d872d0b721fc4335990586da4fcca885903997253f6165835729f9640690682c73202333c61c84352855640632b986f189163fe401816d2dc563f66e48d571b225b5c6e158fb8f9a5d8cbf18d8aa8274834a09585bb0b6308ac7ccd0d188232bc66d98f7886a5922c7ac10d01d963ce63f98eb19b6557c8f358f1855a0daac77c7b50ce2492c1ce58edb1da5fb465991cd189163b665a91cd189563ae6d497ed1b4d473621a91ccb1d3309c09f8ba6b1cf327416597beb1cb20e416597bf0cb6333ac71c13f180563866018ba731bf197c5f658dda9520c1ac6dc7250a5e14c44b68034b1b3176c4aa88e6b13362646c558d797ae129c5fc52e7a5ce2652c6ac7ed310e4edac69cdd1189e63463308d568a0f5da4283585db0ba309ac33d8671a2962466a28d8b31223622c67c60d1f71633632691eca25f31b467f8bd301763ee406880cf28625174040802921e244bc0a581cb20e9632e41c85c310126312c64c04500860e8ac63c7610a265292c62c7e50f89630e3bb98c190022172c5fc5c3101205b494192712c3a180ab95c1872e5562f660794311ee562ee067943105b64a52137c26f04d60a4a904c45f241162e61ba837310e2233c12f58b78b6e1eb42dc83ed1b0e4bb440489dd0f8a4abc3398da6b16b210cc0089c2b167197c6c356bd88be5af2c58c1bb2e7162be3a092cab15b0b3cb8858ab8c862142c54c76b0b3e1e5a37ec82f0df9629e29281bb0c8618f2c52c8071a25628e65a86c5196162863b19286b13f1d8c65c589d93aa4a1ac4dc7ed1392270c4bc91cb255e4a1c6c58763313332b422f972eab730aac14955b5ab6a197cadc55b5ab6a30f2c43c763310d625e33887e32a8d625660093c917f162463f7875f3121624e3f197c6a45f20e43b6922e8dfb1bf43d789a925da275ca9a46fd8e0a1bf2c48c6bb0d39623e32c8ba6b11b3714b7e84d930fb61f4c4686610cb23532c46cdaf0cae3562c45d59d1b5d62261158227014a03bac43c7611945621685c89aeb107336c6738655199d6206a928c26b0ff146c92c587d98a2310432a8c38a5971db4965587b9a1a346c32a8d02b0f3322c60e865918fd61de68698759a36196461756a58eda5a92c39c5050c5961c630186010b8a1372c37c66b0a365f2ac36c1652d455f5630186010f821f0c2e385c500ae5f52c35c8370eee4b2ac34c1bf037a4a6ac33cd0b1a065b5c6895865906e1ddc91757b5a6320ecc1da828b2c7a0e8492586710e4e497cbda582b8b3e60aac31cd0d0cae340abd2c59f2f4961861fd8726ae6f167cb9b585f9016188c1ef8647188207145d38c3d034a183487f585d99b21974667585b995e195c65158579a1a615c68157d5afaa1c9ac2cc7410b3e5e52c2bc65730a6) (q (ReplayFast.packedGroup 6 0x202c1e58429282e5b8c9fe8dbd2c7a0594326873326f60e6c3a782512e521a0c362849b1b960d942448cf904811a8640485c31072202c162899507e610d43d2836d19765cbc6738dc50796505c1d9947504f6558c35056af86ae0c1ca549418a7fb079c8f6919d086a21bc65d83650e864be416598dca7ab19acbe5537b8e221444392852526f634d28a6c7f10c1a16e43e689792f4626a491d8dc51e4e1adc21a94cf19750e5e1cb843f072e20b418787cd1016453432393d50b765abc3f6931f0ca219645f68c3d2a8231f439d94470836270cc4d88572f82336409f960908f239344038d8b0cd631f4437847d2e6e4a146948cad0a2a4ff2bf5c6bb28595f0620f93bd07fe3c64160819b10de49ecb9b8d28ad5f202c311882d0f9a300c6c995410c1a1fc46458f49288e106c4e491a72602107c67353d59016188c41687cd1b5e2fcc6c395410fda16e43068c7f1e92511c20d89c9234e4c0420f8cdaa29b0e5c18787cd1016202498c8647229a16ec9ea87ed0caa1964b57936902da4a0c13d946f0f6e55044e997c1080e502c52e841b14055f061dd87ed0f9a210c4e589c9130a25e440a88130c161adc30084bf2e8e5ea4be0813f08f25822be0cbdf285e2feabd4d883285e337aba3c75d0d455abe4168ba72a82274cc3c8c27288e106c09f89c32c1211e4726c3b5076658f4ac38e4d20da41641bd888cac130ffcacccc0f20ed4f564048c032a82274c6458ce7288e106c09f89c3139a258446093d52b3231429eac19f0cae078cbbb8d59016234d4c2c886ea29b20243e68daf17e655044e98c7f19b6511c20d813f139a23048a693d51882566694183bb08f25ea29eac43b195e4db696e819b230b07ec0ef514d97e6550463f841b0e76467441f90811b4e11e4b1e8e7e872f0c3c1cb91cd0f9a46143f6914d0cb24c7c328985f16522c945f68413034a210c4e1896130025edcba984371a52144465692c90ef203a42d0859d232316c4905808ca29b191c4058623105a1f3459d8b3f17e6361c20985b90c1a210c8d38f49139211e423e847f12a625e4980914d23214616323830f072e473440586230f9a36bc5bc8b75180658246c985bb082606941bc83cb0c1a210c9ea9191234e27244da847d08fe254c8a6d23b230a45342eb82a9020a06042799598a39b1eac68d4fd588220b1439d934e97ef194461e4397861e1f3432383970866111c2249877038a3f54b578bf70cb22e9c20998b497ef31446018bf7082611ac8794397861e1f34ba38fd502da47342dd839730f6346c6628bd30fda4fe409f89cb139226144a985db0c16180425f84d91a264ad43ae97f0872f47342dd830f2e8e3f540b687cd101658243f686552f824db41cb8bc53106104cc0489612eee3334befd35910dd5f060cd81a5045a2f7c5e280e9081a0db45de84370df95826b0481a51805473618797471faa1f346868cdb17e610341b693f9027e272447f97c907153f563e698771faa47345d38c27034a4db2ba3c647061e1f3440583cb250661dc0e297472f8219645d3987d0826069442190f3138610a443789612e6e5edc61a57c198a2300c5fb841321ee43cc23f81fb21a95d1e6d78c4117e610e4c0156af9b5e32bc3f68763250e275443d93c93216369485d8c7e872f4f544ea936d310603a41cb8c96ac13346c9b68ce6a7ab258c43d93d52ea54db6206836d1086270c4b0920d2f825d4a999c357091147363e68fd50b7620b432c8ce7081a0db442189c91386509490691cd31193f566d78c4119b61fb44b5c439081a0db485e96af2a2115666118397886e6282187c803061e115c4b58865072e532c4e98c0119ca04fcc2b880308ae274ca658d5710ca3724aa08c8908c2554c2ac97471972313c9c78c0f08fa3f521cbc96b061e115c40188371016191c6928c0119ca04fc99986231b2218347a5908b072e5822999c96b061e55046448c011a4a339409f86471b5a20c422b88651b921cc4b3e8d570a365f7c4b384610ab232e460792599c9a49624b5c30f08ae200c3e6896b29965504432936d13a611842ac97470dda1ffc0dd91df080e1d4c13d8843139627244e1898512a64cccbf6986717f55e7e1a0968f81ae0c6aa21d1dd1c7a0a4a4e9d541083e0f2cb7183b32c7a274a9b6c45710062194aa094cb0f9a1184c6095530ab25d1c3ff8753037a4e3c203841f08f211f40a783b304f6210c4e589c3130a4cccbf68cdf17f635446598c83189204fc7eac34101ae3f52999c82d1aa6321465a8dbf0e760b0c33587ef0d4615cc4c7496b861e115c4b597470ffe4cca9aad355025e0f3c1da5333900621943e6840708f2210c1d9827b3231349622b841f2e8d25ae187845710061f34b3e86472a8221944b584610ab25d1c37687ff0336101c23c870b0e32210c1d9984d138609eca1a896131e6020ca6997772f365b642b18d2492d7115c401841f2dc663fc9de944302d63a9a187c44b061d23ee9998842861f200c3e6830f299625ac4328dc930ae200ca658d570eb2300468c8461318223ec3ff8cb90e3233946e182c723a2102c1b687ef0d82066c1f98917122a26144bc97eb0d3525ae3e6896b26da33145e9841910ca210c68a89cb139226144bc88030ffe344cbf697a12fc54db63ff87cd1006532c4b5936d10ca5a3c2098843139225e44a989cb130a) (ReplayFast.packedGroup 6 0x5ed26a7d7210c7a18e40dc81b50f7a00d414583b2931f5f5cc0e8d8b284a16dc31d493d9392254c2ed4231a602272209dc0b501661f3409d893d046210ecaa08665139227344a988c1131e2ef46569863192d263e8ee92dd080e066c32f8cd917da04fc8c24231927a04ec05a80b30fda1f34aa082310cc924f609d878ba78a274c20f83cb27f64ef43d888071c7a0ffc88e8713073e4a9cb1e83b0827702d405987ed0f9a1e2c32f813a8f1702cc05a878b0872197c685478b816602d43f687cd046249cc421873b0b7e104cc6f45bf8b7e6142359d0bb176516fe85d8c6c8463270c11891cb250e1d8c32f8cac84631fb44e489c312f2472cb9792af0cbe362a09dcd0b12d6336205ac0b30fda0e5c31787cd0bc6202409d82312aa62e9caa089d3183a1994613841b1392273409f897911821a0c05a8c390cc647a449e819b0d6502d605987cd101208c409d83972aa6274caa0866513861fb45d38c1d0836309c09f89cd11821cec4e489790aea1a0c3c58c23058623fc12989cb146a28cc51893190b8620b4405898f0c9a1494320819b037e06f40ef81e3253603fc05a954704721fa446488cb0b7e31246a783bb102a204c1c78615289d353e40483b3051e1aa44cad75f096212622dfc66b27aa146443a85bf06e226a24c7d74b0c72303c28892588f170f7c18692dd087a066c49286b383be078c46280ff04711a0e3e68617077e20522bac7ed107e4edc62487632e5e308a118c3970276202405987ed0f9a202c11898bf174e30bc613851f08264fe409f836d086e272c4e48c23130a254c47f8979071a0e2c12885748b7b0d5c182457587761fb43e6972f0766312413d836f136e5fb462386b7101e312c2f0873f2fed147e5d38c2f184e104c9fc836d1386472c90695348463170c41c87cd10120f2c941851f185d04ee40480b3072e20e418787cd101608c498c85750b7a10ec34191ed23d219340df81bd2a8219944e589cd266e23043598bbd192e29ec20c813f253604ec1fd971110dd1ace8f481bd037e202c96286a10ce24a6c52e8a9f16a22d5c39d97ea8d430b5440485c31072551cbdf87470fd11a0e21d87cd2a8219944e688c10cc2333c5ef8ca3083204fc9b645bd872e02cc3f682310aea202498c88390f9a550433289c30b7a472c29591ed23d24a1cace92af0c9a06fc0de87630d0632d4ab78cb28d074b145ab8dbf253662ba332d27310861cec6338419176516f63f689c9138625e48e58661250e4abc17045759012274c118439b84f60dba118c3970b8602cc3f688390f9a08c45e98575198a10649fc813f138627348e588c10cc2340c8f4819b03be07eca47839a8aeb20243f683cb282e0ecc688985104f61ccc4e589c9138626144bc91cb06de0e6c689843b2e5e3272118c0b30fda1f3421c896b04622f14209819d1086270c8e5920d250e1c041f8423183ce20241cb85c310720c3c40583cb2dc6505c1d9816b046247b48f4864d03820294bef4231816610e43e682310cc22f7c6a78c7708261ccc41f98d529fa35422acc413033a0fc228fc7ed0796505c1d98c4704f64f244e589c9138626144bc91cb06de3124b978558873720fc94386611a261d8c68184d9229632721b7c6bb136d0b863f698872e5e3542118c7ed08221cec9db98d50eba1d841488d5081670c3c3e680b31a3655046458c03288e27244a989790462364c2dc860d2ec6176c1dd8137027e339c20f89d30f620e7a118c30f072e02cc68d8c032a82322ca2389cd1182106c404955313a63144673813f027611e41cb830f0166346c60195411916106ca2389cd118220244e9955318a2339c09f813b139223fc3e682530b8625e44e5898511de4cdc4e1873b16ea2de441c862f105a0ed41d9963d02d609ecac3839b071a09746de867106de193429985250e8e550c0cd83fb03c61c9c05a82e505c21d4c2ba87a30f5216f42df8231131e21d465d968f0a3d15d609f8953105a1f342ed93b3284a182c24d8dc50bfe1aac348436fa10211f423f906520960b941b7439b9012274caa083b32b0e0ed40b58c031916106ca2389cd1182554c6288ce7027e04ec2e189c912a6270c39d8b7716f620e441687cd10161eb43d285db27663934305849b0c9a14948e8819b037e0fec0f1929b0bfe02c4aa387e90e8e1a4492887270ac20ac4280878b0de508c62928b7716f620e496e972f037e371494d97eb2fda36f46e58747259504ee1ff819b181e077c0fd907081670c3c5ba8b79072e18bc41687cd10160e6c3118d930b7218343f88c030826210c4e589c9139a23bc4a9895912f223042ed85d72ec648ec09f813b02721adc27982a90782241c48688ad127a4b4c05981550be6199425f84c10aea15dcb7e8dc5058e201c35986af04f61d9c18d83451b9502ce3e685b90c1a254c2ed813b16f22dd44bc976324760aa42eb84f3027e0f0448692d31212339c09c819d229a08c41b981e1016e02cc6458873217612846de439b861e0e5c40588090736314493896ab02da58741da439b8f9a0c3c60184131086273446089c3241a27244bc88ff139626141cb880b033a1a84645839b19ce0db49f0813f07e610d41c681e3058232ec12880b106ae4afc182439b861e1f341cb8c030826210c4e58985139225e44e1920d033a1a8464581e712824cdc40485c31072))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb441787cd101602d44ec89d711de300409f8231063e188c6c885b90c1a3c9c980431faa8232246728c01082a37445b98b6f10120f9465c876305860fd4607907108f211fc1d9904504f607e418f43f5aa82322465c82c310120ffc8f48d5701ae0c7c23c941a87cb170c404883b23ba4b740df81bd2536551c43784790fd21cfc1d992a325950dd6059813b19ca0c3c6e887ed0f9a202c1b683751802102c37e85bb1b5a62fc62780b523c64f821bac0b3027633941b6830f1ba21fb441787cd1016188c6c885b90c1a1bf47938409135232244eb9287255e1d8cc818dc2816b374494380b5313d04ee18780b31ba21fb43e68379180204ec219843f088e112468c8cb9189e1d8c1638231250e275448991f7191242ec6dd96f91b920dd41cdc65f1b210dd61ba98d2827702cc1e5830f1ba22dcc5b7878b1a3204ec21c8437189e32e49418d91072e4d84295877901d24b246a7920b0b1e16c492c864c872f19446d6413b81661e2c68c8c0107960c3c6e887ed105e1f34405813b189e4a0c3118d910b721834793886f072e32e43b182c7250e275c4ea895312f226a4489923b073643d41f8840f191242ec1b28dbb244a1aecb7188071b850e6ebff83e5227611fc8cd4397901602cc1e5813b189e4a0c3118d910c1a0e5c187886f0b7237443f687cd0736275c4a989792e5e48ec6e186b70d7636ec3f3873f260d0e6e95793611b861dfc3c794ce872f191c8d6413b81661e2c68c8c0106f20c3c6e887ed0f9a079c0ce8231027632e43b182c7250e27644eb89d5266e254c4bc891323ee0fd464487ad217636ecb7c8dc90cc2355c1ba8d912ec660aca988d3286eb47b4bd2864c827702cc1878dd10f1634641188c0107961fb43e680b513b2275c4ea898512f2244cb9791f71b86322409d90bb1b2236ec35d923a846319646d6413b9072170c404941707660e6c6dd40b583ce374495798d30cbe370c9628d90816702cc21f80b308660c3c3e68231016a1fb409d84490a3d04ee05a8433088e04ec4e1837517a64fe4662437592d6645c5e2437390ee232a164c71b060d08c60598433061e1f3405a8231088e11246118ba7185e1d8c163841313a2645a118c7cd061e02cc05a87ed0866111c09d89c3046216fc5e942318f9a0dd209dd1cb241a4a1c3808763177a156464e40b58866346c60184470892104cc8b8cbb18a2270c163819d241a0fc2059c3970f9a02d409d80b30f1608c42dc860d05920dccc0781bb059e19944e489530bb604fc54f8aa32ae10dce61398e9127a4fe2164ca03140e55d45d3423196522c94aba8c3c816704ec05983970f9a0b242dc860d04620dcc2558bd3198a4fe409f893c89571f3421b84ab26a2642cc8b8bd717662f145de840d2a224d2c3968bf917fa19c491744ab8c1a16e43f687cd1392254c4ac89792ec648ec32d86b70552176c0be98e9095604fc64b8ccf078203a42958907242222b425f97e489572f145de836d299e607c5fd4373859204ec059837317a616fc1bc860d0b721fb43e689cb139226144a9895912f2175c2ed97632476196c24d84f302fa1adc15483c1120e24cc4568cd10be61234b0284c52fda0dbc68a94071a210dce11882c9027602cc3e6837306eb642cc8b8bb3217662521b9c3790c1a16e43f6882d0f9a272c4e4898512a625644bc97632476196c15497e70bae176c279817d0782241c4848933115a24ac66885f310ae013c2469605098a0dbc335981f09560f9c1ba83730e7221c428b898c85c31cfc9004231859218342dc880b016a188c05987ed105a1f3479382e10aea2f4c662823127f115d617082c90b7202cc3f687cd0aea645c5e2840d06da1bf22bac0b30fda04ec170851f10160c3c164860d016a188c4378f270b720e5c41687cd1392270c4bc89a923965d8c1b6865b250e4abc1dd8ccf0ec6224464b42e190160c3c164860d016a188c437813b01660e5c3e683cb0aea0b845e986b30b7f511c2df46b38fda27244e189792396196c94392af1a061d8c4488c9c85c31f34170990b10864f2420986b317f10b86059880b016a188c09d82c90c1a0c3c2ba83cb10de16e43f683970f9a27244e1895312f2472c906865b250e4abc380876305c222445de84130bb6466c1f881cb08fe44ea448c52b2e5e03a45ad8b5726b219346a745758f9a2e9c61784131086466c4e4842912f2307439d8574859304ec05a80b30fda0e5c416830f0f9a202c6858bed187a104c42189cb1392270c4e688ff12f24834460989b086e32b47268cd9027e0db4341838d04a2453416485330c9a263c0cd8c0f03c60fcc83b80b1058210c4437847d0e860c12164cd290a4a19040cd81df03c60fcc07f82c9058a08e444880c0a29b25e42db94253131393621b8cad12f22fb42098b2516521fb441683cb313219ac3ae914d1c9a19346a787110a22263416283e718fa263c2149733036a636a726c437195a26145928b29164e2c8c3f68839101614947268641033656dc8c28c7d058a0fcc2b98d4501d21de43bf85b12422482c92cc4fd0b4202328c2d6a510dd15ce3ae866b086e26141f3837506e615cc4c6514d8e761ccc63e90bb1b1115ce28e85190ae621ccba389ab11b60a7413e4e4d8a4a0f2c59288390f6e1ef42e496e32c8a0eccb1e842904f60a2c14383a12fda09d46c687470eda) (q (ReplayFast.packedGroup 6 0x2184b1e86810bbe36bc4ba8caf239610dcace45bf86e613146d286c50e562fcc05987cd18fe103c2df8cdb027e0db4359c25d285a24041c645bf9b4a1b1439587e5079610ac1cf839d2c7a09449258681076e0ec44ba88030866472cc4544c597e62cf45a080b310161f8c2628d0d2a9610fca2595410f16108c9bc8c0f18fe336c6c38623027e10543069074898b0dcc25e8daf0eae1fb405987450fc619c45f98b3d16821df441a880b098a42ec2168cdb10a2102c1b686451122263c6578c41088e53f41ab82cb29aa369c18183071a9a09a406285572dae4804ac28d870a1a1404404816d26ee1812262c4bd1b5e2fcc63f840f06e61d5c3f685bf19b60db44c78c41112232bc3598373097a36bc3f68bf318fe103c2df8cdb06da22446578447098a1d5c4c78c41027e0b1441780b30e8a1f8c3be87cd101611fc2f98d870c4616e4306923b0bba26d448a8951134e0fccbff8eb08d67111c1b98bf319b604fc25e8daf0fda20bc059877d10161acc4ac8d868d671d143f185f382da202495a94392b0e4e522dfc3730e620b145f9840f097a36bc3ab80b30e8a1f8c41a87cd0856493409b963d0bbe32bc21b83412b3a62dc2df45df87960dcc3be84c5088e50e4b7183b1101209ec6c398eb274648ea25ec86101650dce05985f30d66177c1b984bd2a8221ac68a4b5b88764a1a25ec373016612f44358d1517fa3214697843f0f164874670496b98da487467f487d8876309a25ec3730cf202cc7268d1517fa3214aa5843f0f16108cc5382d505b23384a1d8c4b196a09e420a843b22c10dce3f6882f0cf202cc3e683730e9a10b47268bfd10fa338409f840b06da2d6c69784a712d620242e184bd04ca20d442487c4897b468483b95c109792d6e670836d17fa102c3f686791016190c8fc8851181e1ec44488cb5088e5cd46df86eb0d7641e243ec42d04ca1f941e5842f2a7a632c1cf864304a2363409b8d2f281a16e4253936286e702cc3e68e4d16c22d745fe8c85081e21f4670813f06e6487447e85b71a5e066c29286430c7d21f63f283cb08560e74128887d1a5e25163a598aa91fb0db4162825d07e623f41c648e984f21ebe12e841520a517ce059880b0be6101c211842d08561acc41787ed0bbe393468a8bfd1b6e321467087e30e8a04fc1b688e91a5e02ec3d78c4b16b63634311860d0d9a213c7a448e9858a1d143f185250c864bcc6c685dd122a0fcc32d819b2fae354a3d7c19d23ee173eb0581e284af02ec09f873d0f9a185430b8257128a1ebc2e7854284af02ec46188e903ca4784bc782572b11177e2ef80b28d6702cc3598e4d90d602ca332c67118e5177630685b90f9a254c4bc86650bb936d61b687ed112310dc3b182c729451996c06923a8be702cc44885df0cca190c2f980b3101619c43f1886b1a2a2ff4697843f2a821e2c69980a1190a33846c6862301761054c674d338b86518a448c0b30d96177c33286430be620cc3f680b3106a19c43f1886b17fa34bc4488ce1027e102c1b6896b18e72024be64b73ae3207025adc4492d5649c40b696832e9a587490086ab0761263e0ce84392b9a4a1a4b5c80b1b1a256631189378c1a24ae78a86cc912302cc3f1886b17fa19c43e683cb21764934c65839d190a04dc6c68251081e0b142dc860d31b24782366c7cd0b72183444693048d9721ac359c8611b951a86362872b0eae27642ac898b18ce325c1a087848cdf51bc94145598d8a1cac3f687cd13b2275c2ac933712f21a041bd88128cdb4a0c0b6946e8ccb567c2f9c86b1b6d177e4358da88baf1b143f687cd2b3a5afca90939d13b2275c2ac82a502124cdc4bc836d2a3e5ef440884f1030a0f0432a890d126e16521c4c44925050dce2048388846f3624bfc8db483530db42dd86590fda20bc3e6959d13ae27544bc89a912c61a0c381866d0cde3a943198237035206ac1b945bf93b2275c4c589530f0a60342ef45758e621cbc63945598d8a19a43f6882f0f9a27644eb933712f260144d4451f81d21de428bd2c90e4a0ce2262c6b70d82533c6d343bf905e19ac3ae952e87130db416287ed105e19a439b825d111e1ebc99b88e5120a4bb4a16936b05de0e241f686cd0d9604041df8437271912ae92583b087eb0db4673431f87960eca187c27b05225fb46e24231b1821c64979413b83f2406a096c9d51226549205ac41125ce5112059c30f016637443f6813b19ca04b4219843f0892346462780b513aa244c9f08c00825b02cc5b98b6f063e313c09682312aea3462118c12d016604ec6728c01027e0c7c6278231061e37445b98b6f10160f7c21b840b317e32e43118d910c1a4d843bc80e90a561dfc90885b109fa05449b99075283210c2096c0b302763394600813f063e313c1878dd10fda20bc4058dad0c8e0f9468c883b2a82322420a960908f24a0c3118d910c1a422c607963d02a2053c96e83b50762021c09687b12a1d0f962dd813f0f9a0db40d2840b101a18cc383870324320fca1bac35f06750c7e11880b302760c3c6e884390876346465c831f07362dcc96e81bd16de06fc94d880b31a21a84c66431f83ce4d9c6e84231816604ec6728b7316de0dd468c9541191208c46278c01027e1054aba8647233a420423c8c0f2c7a05440a792dd1cfe0ec4043802f052508c605983751a3204ec672830f1ba2) (ReplayFast.packedGroup 6 0x176c4eb895712aa567448289bd086e48ec35b868f04a2185c205866586da0e3230bd8e5192d18563f68cd908160db44488cad29fa0d5c16597551b160c0c13d82512fda4c0c1c645df90160ef431185750fda20cc12b80b321761f8c132874d06e61f345e28bed06da16e430686150c2e10ccace86fd0bbe275a30bc60d0b7220cc059825704ca1d342628373106a1f3430b8437177a53f416597bf17f65b5c5ef46178fda5674793939e8c2b183405988350d9a19ac7248bfb100e5f6a1dec25701660ef426245df8706205a2bac8330166095c216886121761314405861719ce04fc205836d11c60ef63f182650bbd095e26280b304ae0ef45fc8c811a22218421f944b084647741a38dbd0376303c6588cdd188e04fc20a843b20e10ef626283730166202c3f187452ed20ef42ba88530c2a188c3328683084631b46858cc50c1a04fc32d8d030cbe14ac6178423159a11ac23c847d109e18f46078d4f20c60d0464e46839016185431180b32b3e190c341813f014231b463e843f2896477430681bb181e318c60e843b20fd028609f880b0c4602cc20a80a10c1a44bc83a8c0f289502866858d29087e512c05d80a1181e3daa341c80b0c4602cc6628c6719b2333421f944b23ba183405d80a10376325c43e8fc08ccb02cc5e9944b0376638230ac0b30fc619c42efc83518e515d61de80b3098a185c2ba88610ba3202c31180b319ce346c6458d93027e1054a2584230c1a303c83a45758fc619c469983bf90c2346a1dec0b30e8a1f8c33884c506e61f341e5842b249a632c09b8861068e346c68585b90c1a17742ed89d712aa56744de84332476591436098a4868f10fc3c54257898a0dcc3e6880b1066177c12b8bf91902337420782c506da12f46de87ed0eae22444c78cb1188e612c22398bf0c4636242dc860d247626d44898951134e0fccbff8f1508fe3ac212bc0b3068e213c40580b3106a13143f18347080e24ac3f683bd0ba21994311883308d611fc12b8c6718fa04fc1b6860d0e11095e1b985750eae1fb405987450fc620cc26287cd058a185409f836d131e224412b85b90bba267449b865b0a221c942958ca3077e4b946a84257827e202c311877d1a522c9c59180bb317a5f5c2d58d450b263d0c12b91be8c2b202c3118ccd19b202ec306865f1f96185461345d1877a24ac3f68347080e02cc3a287e30ce2131441a85250c8611ac23c92f30ba2319c63e813f06da1774448893718c6196c16097bf18ed174605984c50fda0dcc3ab92f30e8a1f8c41987cd058a174409f836d131e224449b85dd187a453431c45d199b2197c613837301661f8c3a29769098a17444eb897924761adc360868f19be561cc1a45d19546567421b8d4f192d0ef6495834701661f8c262883510162ecc5e282c50cca188c5f6884f0c1a16e41b68a0514020dcc3f68407106613143e6847908fa11fc1de89370cb614ac5ef43bd92f226a42e8868324763ac477883bd0d9e04149934937922a0fcc0cd863c92570d1c05987e3098a20d430b86651016188c4198861109e339c6c9813f06da18343f887099e921b3230bc0b310c2300a1a3c0b30fc620cc2628373106a202cacf864310c224ac3f687090cca188c1a38c6718fa04fc205836d126d0d1e1a38433089256744ea891323ee62021a3c40f1016188c1a3813f199a336405d860d0cbe3ee4c74945d0c2b537ca188228868f103c40586230fda20cc1a3860d1e2a466c83a86cd181e0fa48784347881e202c31187570fda02cc3a287e30efa33646948b2716460db46da80bb131e32b41a395d52c1a053c244802f215e47621a3d0751ed65eb430a861728ba0d1cac490428e130dcc26280b310c224ac3ab87ed2b3e190c2ba87e310661df441a880b17662f14162836d081222445de84470cca188c5f6860d3222197c78a8915174e1c241f9865b0a22066c5ef97410ef203a4964823f0b1e13f42da492b81661f8c41988351016322c6018ce7081e04fc1b6866511c7188c6c9860d0fe224aa2efc4c501661f941e5842b073e0e74b1e85df2496529c1d898cb0892112c6c48c470cbe36f22efc0b308561f941e5839d04a20e7cb1e8137098a0dcc3e686710e8a567cc65864310c216fc2ef88e3081e31f42dc860d0bba176c4eb89552b3a26f4219923b2dc61b044038c8291c702cc3f2842b07960e7c09b839d04a21d1443085bf0bbe202c311963d0efa238c63e860d0bba42fc4eb959d086617c4b7191a3100e5d32471c7570b7e02cc21587450fca0f2c1ce8251073e04dc16288e30866567442c89d711c217748f08d2891c716fc059842b0e8a1f941e5839d04a20e7cb1e81372dc60ec4403827b16ba478447189830bba5fb46c54b5d8f9a34a469685b90c1a5fb44acc5db12a226022efcc8b1b2634d420782c50bba238c8f045bf816610ac43087450fca0f2c1cf963d026e1f346018bed0fda16e430685dd0bb6275c4aa959d137a10cc40896e30d82201c5fd44c581662fcc2628da50b7e3434aa5843f289655043c5842305b2303c63f8cdb04f247d22dfc373098a36943628bf30efa02cc40585bf0e9a10b42ef8cdb027e102c1b688611b5e1fb42ac88912b3a32bc2198901a9fa0d5c16586eb060641e492d95d523d60ec22efc0b30b7e10b41b984c51b4a1b1439587cd0fca0f2ca9e839f04a2))) (q (ReplayFast.packedGroup 6 0x91c21784c58cb22fda217cd930ca631421b9c0b308561f941e5839f2c7a0e7411b862f106a5b8c1d887bb100e0aac124829306e619e4925842f05960d5c3229205091253e4063818f298a0cbc116824086e7091c18783cb016610ac3f2839f2c7a0ec413d96e3100e04dc43582370f9a0dcc0d284c50eae19446c48d8b21765fb463e8981130626142078731117a26744dd81df045e4af2262c2370ca236321b9c0b310d62ff42df8bf8861f02cc21587e507960e7cb1e96e3100604dc435839d046e16ec3e68d931b960c3c3068958848f02cc3f282370c5e20d440482470cf20f2c215839f073a6324b228373088e0edc02a82ab24960924952874d085e63148e2864508e217149bb80c52a3110f62cf973a86e758f41d3839e848f202405987e5046e20d412383cb08560e7c1ce886b2c8a58f42198449088e0edc1558249254a0a4ca79819306e656744ea8963311e0694bcd86591872136430043738cb2312a123c8090fca0f7c31783cb08561b2cb228449088e112c0e28c51197636f4601819d2176322c238840f0682438211bc0b306e608dc2ba85dd0d9e13142ac8757105e1b1439586690f9a16e4306923b0c2e26ec4da89b3266e262c4a891cb2f7a547c34087850f06567432d84a5048e04242ca865f1292251c4698925087a0d044c9837f0bb5156633c8bed1a163364aa5944b2a82108c09f82d9181e23a463e44c58d9e0dcc2ee8757105e15d411b84c501661a0c66c86a10ab210ccace46838d8a1cac334923b0c2e26ec1b6933713165ef4a8f8783199a126c2c8874b0a4a1a0a350c2370cd20dcc36285750bba1b3c35087ed0e5619e43be80b30f9a202c66c836d027e102c44886b3195a31f43a6842d12011b3e1b985dd0fda15d411b86c50e5602cc3e687e5079610ac1cf839d193658f4128959d0d0210cc4ba93372c8a0ec44a589bb100e09ec91d929d1b1517762ba80b30bba1b3c2e8c8611806346caa085d08d9f1f941e5842b068e0e7c68d963d1006112c1da45dd8bba20cc2ba8373046e1b1433480b30d9a0db430b88611b25185e3e686168d9b218467346a190661f345e28bed06da185e2dc948a8bbb15d41b982370d8a1cac05987cd0fca0f2c215839f073a58f4128868112ea4cdc4a589bb061e112c91d8d92861f0f2cb7183b11006201c12482ab061e0a4a2bac373046e19e426280b31016185c36685750d9e1a8409f85592b3a10cc2ee98bf0cf230bca259541084638f460788e91839177621988350cc210ec384874d04ca55042ee4709827e1c24a258c0f084619e48ee8e3d11d2318a384c96b1a06190c8f646a181660dcc26282370cf21b342ba8617198a552c21f954105aa554c64b86a1184e10ecace46cf81660dcc26282370cf21b342ba861717a62f14aa5843f0ab20b54aa9959d177a10ec5d346cd8c2e08dc33c84c5016615d436786cd027e1c24c748449102d1c261b9823701661f3421c87090f16319a40bc4c5101662fa367c0b3098a08dc33c85750c2e0dcc3e686cd0d9e10cc223959d0ab21a843c5c74d085a1e2a367c6790aea1d5c3f686c50efa202c367874d085a205c205836d1122263c48098bf1845205e33c85750d9e10b43a6880b0f1610dc21c8c97184e0d5c16596ab24e205b4181961d24b60ec23c5c75725420b0416596f9192d1b3e3ab87ed0d8a1cac40586cf18ce62fc6138709887247dc8f1959c8d9f102c1b686b3131e62fc60e46cd8166131411b86790aea0dcc30b880b178a1564ace8433087262fc5d34617846e19e426280b30c2e15d44308d1b1806339caa5944b2a82108c09f82d9181e23a4645461786e608dc362872b0cf219a426280b30f9a2184601857519ce04fc205836d0d66322c3a68617086611242238c51197606749f082c70eb6245cb0a933713161444bde951f0f0634d424d85910d07190c2ae46178166131443087cd046e0dcc39586c50cf215d46738c03027e102c1b686b3191610b413288090efa20d440598bf18a2185cbed907920e21bac21a94fd1975185e05988490166131443087cd046e0dcc39586c50cf215d46738c03027e102c1b686b3191610b48f68d5912e634d4acc91f88aeb20243f283cb0856632c1cf839d04ca58f41ded24b076d095e9a0936a846f0dcc05987cd1016095caa0842d077a2fe468885750c4636242dc860d0fe221846de823719ba04fc205836d0dfa41d444884332baa58349998cb0846f36243f8860d0b72550468880b3085a1df43e6880b0fca0f2c1cf81370bb6253c4aa91cb137a567411b8811086610dc4039735314515d612b9541077a34445fc80b304ca13141b9880b31963374205836d10c236f43f687571122263c6588c47088e62fa1dec257016610b4aa0874d098a0dcc3e687e32176567c32188610aea2f4c6628d1b027e1fb41de8d0b0b7218342ed89550cb626f468188110d6e1b049008d132d06177e40398208bbb639c681457584ae02cc85d87e30e9a0dcc3e68575077a177c2ee8433089256744eb89d512a625e448986170b7260c230bccd927c230f22eec5df10160ef4311857504ae02cc21684c52b3e190c85d82650e9a177409f8cd90c1a185c21b919b03b207740e9913b1f8243d430ac09f2d0d17762ef83bd0aea095c059842d098a567c32190bb0fc609943a683730f9a18542dc860d0bba) (q (ReplayFast.packedGroup 6 0x422ca3886070156133c19c899f0769422e0cb808d09fe14242c3507f88be4ad228bc0e90ef2046c08c8516a0eb04fcc1f5063805600bc0e440d9812203627e0c2fb01993d263e296c30c6a07227a1c505008e014408781c69e4f07c407c9635262a3d8a78ad3970d764eea77ec18f02913bc6290859f0ab9226e275889a9d630b549e84ea5ae524cbc9e44e4da65254fa724c98b122d390628a898c9b6b20ec9654da58fa6645a6a7c4f3302d35360eb97869a5b1d1cbe34cff90725efa666c8392459122e07e848a8af303f42bc415f80e6057a64dc8390bb931de22394fc98e71f5ca064c638fe65d1a5fbc74130a92f6638f982896bb1f5c96d47378e6e50b2566c04d29f52a8e02b96ec938300f4b1549bd8816103c63549b5833623f24d9c7712b15269e0c69888932b190c4b3c74b12cd264e3a2976892e71b54348496b81d248424b3c42b2991259622887fe92c7048ca2b43ed858e0fb2474c80511d125661ac879692af475ca1749518c9a5f5a4a7c7570f0506a63b081a892971ce43998bd8929307648174709906a1c2249bc0e9089a0d5c495c77928312496165876d06b20cd2482c4bf1355240636089c091e3182caac48e989b21822471c8050ee61ac245ed79709b921f61128227089a52e240bd3770a46265401a480d882a1f3616183412f1d141e39f87e70a0d1e2e85e93b68e131de4a0a470385ce076c5d945dd8ce61772367c1a518811b3647893c8871704fc205838a8d07220c1f642478e5a20b43e692730d06272c4e4933712f2091a35ad75f0d691b2e3e6979c8d671ddc97446a181020daa341c66927e64f22337c4d3093119b60ca82408c2f035c80d45f38c5a1812096c12d2b3917762e194088baf1edc31c45598b22150a25ec5bb0b72361a217c02f03810c3e2e18641061e06c2146c2d305190f960b196a2861f149432642478f9a1b14c0242378a4a190c97941a98a265e2a059c7cd2715028611b81a90142112421f844b30e9028611b81a90c5e02cc18783e5085e552ca25954108460d1c38982db05b202843d888510c8a194432c8b29164a156461e8d8903665f1c01a40a1885e02ccaa582d905b61c4c1a384232a82512c1f2830f048e06a411b9319097a06cc2eb8651164a156463e80351b12624c05045d7885e0d1c1f2830f0b7e08da25ec42f068e02cca25954b0e3e0f941878237035218bc41a8ea72d861f8c32885591b1110be1f2830f046e06a4acd43e5848e08dc31780b31016202421783e52a9649fca2595410846477438982db05b2303c98c84bd02da4da40d992832eba561c1e885d1008e2a7c52e83bf027e1ebc5a845d1a6ee5d7c30296a30d5d12f64048ea702d6171ca3783b487cb02cc404842f061e1fb411b8247035216ec3e68cc5027e195432c8d03185e05b44358d150eae0f944b38965130a254c2ed860b0c0212fc26c8d130d821a6a1f2c30f035208dc32c8c2f0aea0c3c0d480b3046e18bc40486551a061964617816d10160f944358d15048e10bc662813f106a17440cd8c0f2eee33fc3a584bd18da0994b6181c901560294062822b090e481225ec4151c7e5b0c0e49719014a1de411584bd193917460b682270b3b121494144bd882a0d04243905e87cb05b440487b70cdd0efe3f197c50d290c3e0d480b3077e0c3c2e843bf848e02cc404842f0d9a04fc1df954b10c2550421182db05b22ddc5bd8c8b26ee625c1f28dbc877f02cc0d483be885f1f941e5842b2c890f961ff8e3d181e23a2123c1a9046e02cc5e988611806091c3288bec848f2184601954b05b20b6c21f8a071406202c40493770cb219b45d341a9846e10bc0d48247106212f42ce87ed07ca16fe3288cd88b3b20c46c98ce70fe20f92217c1a917da08dc059886106e7194460141a9848e08dc41881a9085e112422583730fda0f9432c8c26885f08dc0d48247106202cc25e83730fda0f94217886b19c110be1238237106206a425e83730fda0f942178cdd034a02cc3e6880b0bae1b14a968659086e33346138c970e9616744b289792f92204a2cec16d153e20242dd979b0c66333c288877901d24b24bea85b10b3a18b2217c247046e20c40d484bd06e61fb41f2842f0cb2309c2bac479250510be05987450fc608dc41881a9048e12f41b987ed07ca06942dd862f106a1f34405959f10d619146708659184e10bc4eb89d512f2258c31985750e0626a41f092830776524cbf186b72f5110be6708757250e10dcc41842f192d15d62dd8659184e33843ab81a52f36333c2178c97086e5514be1442f8ce253542f94373834a16ec4188ce706da102c1f295e906e61fbc4cd979b2f6e18cc6e28d591a6a1be428886ff285e4efcab786b70b221e0c6e54373834a16ec418813f101906a611b81a90892112c5d38659180506a60598861180606a45fc8247178a0db411b85bb0f9a20c43f68669111a25d4ba1899b016619545ef886b17fa1d5c2eb872b0d8a5ef432c84370f062f5c5d38bbd0b225dca0d4c0b3106a19c440482470fc65f6c3a28237178a21846018a0514020f7c317886b17fa06a432c8437174e19545de816d17be0dcc3bc97b086e702cc1238bc5140a280411b886b17fa06a421b8bbd0caa08b40748bde83531d5c3f6836d0b7620c43e686fd250e06a44eb8485135239041c18efc848f08dc1b984490896) (ReplayFast.packedGroup 6 0x1684af551bf835246fa137c1a907964a8418f96452c7a10a4137981aa37f614c38a9528914f104cc0048758eb61cb493989cb11de0d0418c93ff251d148e22596e2887b229c43a805d02810dbe14f834b11ea234c444800b04bd06a60d480a106de10f44328d70887b10f48df836e887b10f40d492bd0d8a1ccc416866924ae49bc3ac85231396262c3c18ca9058e15ac4c645238a4610f2937cd4306de1ec4a65844b06dd495e1a38d06908f1d9428d8846a44b0eec9cb52058a0213728f1c1fb03c146563a1926e9bc706741f94b5d8fde5592366c6cd16b9378621a93ae9bb702846bb49b185824a521b7c36f136235da6d1c2132dcd3476b1e92a099230d049474c13ad5649c427f89b896b750bc474986d2ab1274e21c8411276d0dbe1b789b1814206a23f3c43310251b3699793a686df10f41b781a9257a0d1c6548d070fda1d8c3668437250d1f963b18b5a887b1f946ba436f8fca35d41b78447244a35bc21e92ae86df10cc29189c9244a0dbc6b747e1886e54823d9c2ef02020baa2cfc1552c4622d22acc525241e474229dc7c70f6e4a0c1dd88150c1626c2248c4d30b0910f64eb836f92f2260c0d492bd0f620dbcbd0939685bb4b441e0424f921a23dc1a54243886a0fc20d4c7e11a3a373c0d4824f0f6a1ecc3f0824309223554b8885210b3e1d043f387b10a760b74224843c85bb1ec43f087e70e821ed43d997110b3e148429d876b063e0b7427d92cf17ee5d9c3cb42dd8f620c7c1268589014e274c16e453b8ed60d7c2238797063e4b3c194858889231f84330865b189a360c6c7424398261f8429d824285e7104c5ff42438fc2093c60992bd0e6606a421483650e821f1c121830705820b3c1658d17269e32da121c7e1049e304c0d48d730852090c3da87b305e62ffcb888d550caa36ac9178cb713a23242121c3650e820c0cb7082cb1a2e2ffc4e88cb683534af46098733049e1f843e38d731a62129c0d4849106ca368c28c88410d6e272c99b894118e609444d293d7016215641214da38fc2304c29dcbff08263242248c1a90fc2321c6b992bd1a62129c60987330fce1f943e387b717fe193420d944701763eec8d0943f28621244ad241a98fc235cc95e8d31094e304c399882d0cd21f943e387b7083e10a46d18d17190e2ffc4e5943f058a06a429d8daa9b47101c4204d9f8a2219026c2c19b0c7d358626c88e9277e516c0b592b09a7f1c94c0745838e4a160c19e4d218ca6363a21ed7a508793476432824e884b0b3c2129276998346548b04ca58f6e1ec43044c598d72316229dc53b1aa91a7e20f91f48a2f1cac253869f274d093e12787e10fca5b52127c517049e1f84626424f849e1f84648c3471a2d093e95e8c13049e10d439987c7275e1f845ff424f849e1f8462fc461196d304e3f087e51b992e6635c91b48d3f4a4cb85453b8c9a24fa291d3c92579093e3f0824f23c63482127c7e10fca378c60987e1257a3784395851718be1f946f187c7049e330421a93af1829093e3f08c5f0fc21f1c95e8d850fca378c39592251bba1ae428c8d3f0eaa2e645cb87b70f6221044e589c3266e2614906867f2e52126c12884472dc60c7c127827b253a1a7c3d287f7097e368c0b58523093200d416b853b058a324421480c52b0514ee1f9819d182914665ae932f1081145e3f087e51b9a14646b087e11b5614ec6e387b108a2532c95e87332792272c99b898b194a145a682c12502f6495a28bd2bd0fc21f943e387b110ba1ffc38587190ea6357435c867f0f06126c2c88516994b4af49e489cb0e6620b433487e10f62146c3ac898d05824f749de8cb7058e345a29dc7e11b561ec422894cb0fc235cc95e87330fc21ec4698853b094e217438d93c9277a272c68e97d31a0914ee95e8733105a1f843d88d3127ba4f244e58dc71282129c29d970b058e32926b0c7e11b9d32fe3b8828f0b16161407393e49827104c60a45198fc2481495e87e10f6e1ec422894cb0ffe4f7442e871b0e321d4c9de864103364f244e589c3130a483428c8c131a3a35846ed8cbf08260b1c1f987a507960c7c1c4827b24fa367a28cd2bd2792270c90689cb13164cdc0cd87330cd21f841bc87c71a2e4b6c6e08cb716ca2da45ff86b9058e211c20997290f0a0fcc28e8519053e0d04c5c52dba792270c90689cb131626143998ca517ce35749a482c708261ae41f987850f4a4b2e188929ca57f244c43d941f07e14af63f087e7257a36e2409c9c912f2272c4c287ef0f8e1ec434e97a110254af63f380a11ad94a8e3b68ccca3c71ec48f152a188925b8a912c3cb088e4892936c72d2a1949662928640a49b158432643e5a85e55641f288e8a45b5ddc93693a6a44b1ec4bdc49d18ec60b1c21b841313a2369290cc04f009a318a902c7e510dd47e601d803f0bc147d6221954ca3c710fc4e951d9930a1a6a8ebc41f07fd47163b6835f0f2d46fe3d893dca3371cb4bf6955f24e5360e1e583889aff24341e04ca78eb21d6c6534d7d8212407a6bdcd7b1b061aec6bf4ceb99d635f28c2d41b2fd945363ba8584a27702949be512f8b0a43d627f84dea1e302940e050e18ff620aa85fc52b12d509be13783b2a15f05841e883b4a0ff1264281950a933f0b4c67f460788a259f228bc6470ab9133e0b688090ef203a422f92090456145c83f828b050e)))) (q (q (ReplayFast.packedGroup 6 0xf844c38dcf1a42046468b82f307cf18c483a879d139a0f9c4208dcc87cf0f9c473c8611b9d0f9e692897d190e046468b83e70c6241d41b68ce30352239c21c8c4d08560f2c6c1839d1b1e09441778bff0ca202ec6d596331a6125f631890750232345c1b68ce303521e746e3897d10c2373c21b953d217632dc1288db918ee1a0435c8dc0a0eb046468b836d19c6371c398872b190e3ec685d8db89a4b261c6e789cd0c62371c3ce89951a4321846e649958e5a21024c3c7a50c62371c4ed9288924b1f6c83a47eb8232345c6d28d728ecb21043ce83f28c63276c48c81191a2e21944358dcf1b9a18c465b843731421e9417983ec8c6318c464388651b9e276c4c381191a2e31dc2238dc1124a1d743f992af04f610e43518c4d097e24dc6aa865509821d7e6d592711b1d18c64358dcd139a046468b990b1ae512c6626921b1b551176c038bfe87f30b2c724411982320fe4a2443fd856e09d216cc2d9252d0fe621f841f19c6108c6e69541190e479c4e191cb02320ff41fc87eb252e0b5465b98a11006373a1fcc41f19c6108c6e69541190e479c4e191cb139623945ff840702320ff422e8cb708fa11e423f83f91b8e21946e78763250e1e841d983b50962561c8f590e921b20e1481a43f985860d04ba283f921c512c6aa08c8705861cec416811916d62d9c3b1898d0c624a64ab88daa88bb046496e43f9839a445a08cc43f17fe0ff4aa08c870962181c671841508ba48c408c92e920e1046621183f90962181c22e9231023208bc5ff83fd2a8250c4326935c88bb2ffcaa08c870962181c671841503360ff43af84231b9a11746989431017642f47d88fa1139a0e14bc9445d8ebe0fe62118dcd07f60fe46d58bff2a82321c258860719c6105408c845d1b9e2d9c5b581bd037e4a6c0dd8c4d03360ff46b98c0f288e04fc4e69055118209740f18db905ca19840fc874720c235547ed8cff00d91d7e1fc8dab17fe550464384b10c0e338c20a81bd07fa45848c48385029e41c2303c1a90796107c1ce44b1868e09445ff9541190e338c25883bb079e09cc125954b1b9a35cc3ea8415288e04fc4e488ff071d12c6aa0958708ba373c1fc8dab037631341d988090cbe363a08cc11908fe1d9208ccd212a82321c1fc8dab17fe1d7c4ca87652db606ec9f581bd037e0ff45b58b671c7a477401a8607068e338c139916104ba0b946dc9177096204645fb836a9a43550464383f91b562ffc3af89950eca5b6c1fe8fb517fe066caa08c87080e108c20f8dcd19c64f048f3475f97fe066caa08c871a6202ec69084070846107c6e6875f19c53486aa08c8717fe34c405d943107fa3ed420a834719c51d965ff83fd2a82321c3b283f91b562ffc1fe9541190e34848958995883610546e6899519c534865ff83fd083e338c6b98c0f027e41123b2cd31286202ec7c9475fa78242f230bc8c11399181e65b8c4d1aaa4e3c30b445d90ca0fe46d58bff037631341fe9541190e371c2308cb710c2373420d8d2519c6200ca658d55271e4b9c06b83fb2035109e32b88011a410fe61fc8dcf0c5e066caa08c87107611144308dcd084e107c671875f23ce272c4e1896108ba1ec43de952688bb21846e69541190e1cec22288310cae3134303845d0c66146c6aa442790c23734aa08c8717fe106c22283fd0c8e46721fcc6590ca231346c783f9084e2d9c5b581b3036e4a6c2118443109238f49bb9462884f0fe432c8c4d17fe0ff4aa08c870886109c6718415084646721fccbff0caa3554429862f2a82321c6e6841b0c8e0fe4b9b886e87f32ffc1fe9541190e34c4a1883f88ebf338c1fe9541190e19dc33882791b72097476145d18ebe49f21fec43316d62d9c1fe8ce303524ef420f93fb196e1744626843b1b9e200c1e593792dc65cac1cf45d187fa338c219869f1b564ef40d48b6b16ce34949bc92d087fb174462687651b9e10ec65b8bff25ba066c1fe8dcd2a82321c20b91e7139a23040fd81df25d304fc6b9476588661d94ab08d548ecb21943b285d107fa37342198dc725cf550464391e523ce1d6462689cb11de2614973827b25d232dcc6182911b1e51346e052e98eb20b0cbcf52e7900611e41d947658ad2174462683fd1b9a5504643841708660b0416a93c7196e1d9406b880310ca371c1a091e7139623bc18d827b076611e42419014a4ff14bc24c46078b82363c3d498470c0e32dcc3f8d548ba30ff421983791b9a5504643841717fe35cc09f85d116d62d9caba927f1b1e4b6e23c8388a4ff36ac3278d55296a47d63288dce8ba347d4323960887fb10cc5b58b670846218471e8dcf07fa32dc21d8c4d24fe51248fa81b703664b6c0b688092eba42bc2e852db9b564b466e786511b1d4af63ed813f071942f639c93a89c931ddc97549a38c9e52d46aa46578cae532c6aa4991813e00d2476c73328cd220641c97cc8f3f111c19a937302ca0f441d843198e361fcc6e087f51b1e1fac5b38319196e452c14882d305ae5d7c0b583b886331fcc6e087f51b1e1cc43ab82c50fd61e7c3d084370682392413d831911d623b444086b71322268ca1787870ad63552724c731063e1ac467186b72a4a39243c246f7a17a1e2c37b8840a5271ddc3765273844e0294115521b900e1dc4bfe829108be03a43bf97d10676058490d526f8352011402183a08b43) (q (ReplayFast.packedGroup 6 0x164c13846fd97fe0f946d580b51b9a35cc3598dcf07c2255408c8d1710b2631ca5289751aaa14443848cb707ce338c1b687db027e224421387a30fe6363c2ed8dc10b8623c21f3cd73035254f485d825118e636e218cc72f0d66373c3ab80b51b9a2ffc08c8d17058a103c05d8859318e23846aa974523c20d041288cb70632338c0d4842b07cd0c6608c8d170d66373c22380b51b9a0f946d5952504ba4bb46dc89dd0ce21d14944831919fd1ace05a8d208caf13f426f456b86da1f5434142f3867e0cea05acbff0232345c32b8c870d6632dc1798c4d033a10d405a42f38cae321c5ff82f3288e35ca179c2f30d6632dc32b8c870e76046468b82c51066272c4e1898b296a614c6aa87530ede1da46e08dc727aa0d042b587868d670bcc3bb98530232345c5ff8c4d033a1acc32b8c870232345c21980b5816a35ca359d29305e517463fb85d08caf0bcc62f8bff0232345c20986fd0cae34c442289c305e620cc163873d189a52d4c298d550ede1da42898dc12e02371a32bc2f317fe046468b841307ca36ac32b876f0eee370465b82c70e7a31346b98da51392270c906880308c609bc671836d07e6607c0cd95431b1d195e3a782f307ca36ac32b8cb730ca0b2c22783570ce21eec3598e4929961194a5496af060a10a492d465785e6195c39ecbff0232345c209819d04864bb44e787ea8dfb0bcc39688651b8d195ec298c4c88bb20e4c138640884f16e43fa86fc87cb109c6e786571b1e046468b83e517fe102c32c8ce31b0631321f2cd73084e373c1f0887f0232345c32c8c4d07ca0b1c1628cb7190e24dc22e8d5487cb046468b84271b9e19646268d730cae363c404816d2542338c1b687db17fe35cc2dd81191a2e20cc1f0887f034a0fcc31989152f4e109c6e786551aaa196462686571b1e2dac5b387f31b821364a2d877107ca4ddc394c52d01ce163a32bc42723e914fe4b38ce28a37102c0d293d2884f109c69044b18cd21ccc4b4934a884f046468b851b0962338c20687d506da109c6268bff034a42e41f0887f0232345c1f986fb0e0e0b1c29f8633196e373c2e098471b1d109e08c8d170a3612c4671840d06da069c32b89c3241a19641f78dcf0866109a32bc1191a2e146c2588ce3081a4fda28dcc870a362ffa2a1c88307e5146e2a18dc705e61cec08c8d1708220b141f0887f034a200c2258657189a52d46aa851b0eb218cc3d487ad2c29150e43282f28a7f0f8443f81191a2e18cc32a87a90cb23554aa78c4d126e32da258c2f309622ffc7d881191a2e19a439987d1296a268c6aa8d8f108e611c65b44b197fe046468b81a5082610a441e862f038a191c8794243858e090a138c3e1128602c4299853d0936129c6dc827107c2250c0588bff0a7a129c6dc849b10fe046468b97b71b5614cc394959f096237349ec87390a8614fc08b8513221e5f5c6aa472987c2250c0588bff0a7a129c6dc849b10fe046468b97b71b56230429984070e5214fc28885131aaa1cf43a493d905fa338c34a813f0f6e36140f1473da8625f5a394c7290e721cf46e68c870fc60bf434a42718c9a1f8c3a29381109e1a5431884b104e2150a318c1172455150e5ff8ce3027e046468b840b096218c4065808102a241ca29ec5430df214f2318cbff0232345c01680292806053c671840b027e41ca258cbff0232345c64380d128ba39840679431081e0204896802921de052c0e5907287db19cc33886f087cf0f2c1ce42f397fe373c17987391a621ccc6dc873b190e19c41f68dc707ce32dc9178dab0cb2195462689371aa90f9e08c8d171b9e27446b942f38232345c17983ed1b8e373c08c8d1707ce10cc21b8cb70962370431888410fa635ca318c1191a2e10dc65b876d06be10e462684331396270c4c2920d0c620b0419c833501d209ec6aa8c630caa196c25f875e8c631d7433581191a2e10dc65b876d087231344198b6b16ce263431885111aaa4b2407485a30b4a4642258cc773066201ca678291190e36e435b831f2696338c4e593370e6d0f9e6e783e70ec235543ae8dc10ec632dc5b394cf258a363c328865f09610f9e6e781191a2e1e7c16382c5196e321c1f389c323964abc63b8dc08f3f49ac3cf879d29411e7e943879924d518c63f981191a2e10e4626844710662da45b286550ae636ac1f9819b0d490fb641e96de87cf1fac5ff43e18232345c1f08dcd05e60f9c64383e11b9a18c46e389cd0232345c9a596d11b7242ec67143e787c237344e694451ae50f865ff81191a2e0fb4671840b10c2373c1f38439189a10dc65b843307c224644718dab0d4a1e7c0cd842d07e60b1464348e38232345c4308dcf07ce10e46268437196e2dac5b386511b1e133c32a8d548f3f2ffc08c8d1707da338c20588611b9e0f9c21c8c4d086e32dc21983e112062464352819b07e60b041628c870e9a0d5c18189251ae51a965b58b6712fa363cb55927123a213fc4dc829111c61a94392879e92fb2d9c32d8d550a561de496480e912d65d04905822d09fa4c221f6c8611b9e046468b83e70872313421b8cb7086606a421583cb073e360c6c7865b1aaa03a42d8963d226e08b21f3cbff10c2373c3188dc713b64a2495787f51b82363c33983e719c6632c6d58d830cb231321f3c3e11232046468b840b2a4a0fb46438c77196d0f8608c8d1707ce) (ReplayFast.packedGroup 6 0x96e3388dbc849f182c68b883d1b961ed43e889af10de202c1e9926518be47ac6739267049e101cb94932f1329093e62f91eb0c161eec12d825d24ce11f4235847f076656bc15892a52b2a0c3440a8e3b1c720f1c082824e98bf1eec1da94a7088e317a4d7c7bb0ce219dc12895e72b6209e492d97291e6e3c2caa083b3076e25d46438433088e47ac9068e5319ae34246558383135d345e6e587b50d6e49945ea4ce39e163b3c3dd8cd72bae0e048f58f21196f11ac1da4c878f76175472991eb02a257541da94a7010e111c9524c739e723cbc29c8e0098c738e42ea8eea98bf0ac49524c5d8ce219cc626c08501061bba5ffc6730cea48125ecc7d1251d2f563398bd50d8a1ae46ee4bd58ce219cc6ea8dd697771eec193832507650bde338867705ee2e36159827496d71c5438f845f2bb2085c19c4b699b3a3d3a5b2ceb91af23a6a5b1cecd0cf63cd2558c71d0ce21c3433a85030ac7158c25d4a8b9d5637fc74480ff02f63932532d5ad0765294e09793f4942311ac1d94a0f821a0ce24ffc71f0ce21c3433b8303248609dcb1e91f293bb584c77049db882e10345dd954117a926e6b3189b58a1216ca4d1cddb0169261ec098a1092fb142c1f64815902a35da4b5c1a93192502a4abc76d26dd25169608455250625144ab81b30aea2f649b4828f1012115498c937728c605b4baf8ca492d3142497e4957a6d2115494182af08f2510a08cc0a102312056c718ce68aeb11541df857523b90efe00f936908aa4a0c15783bb2aa60a4c3ff954107a6360c40a8a6d14f22a2c5428a4712ae0efc54349578fda1f3c8f38655139229cc4bc89569297028458748159b06115494183d32a82007c9b482af05261ffc1dd95531296296453589e3149229943e787ed077e299c20c8843139219544bc8a532a7220524a5cd8308aa4a0c9b482af00f601e403f894b12aa0efc50784151561255620b841b13dd252e1618d8308aa007c9b49283055e0a4c3ff92a512aa066caa983bf1b6625f45a78ab51736479c4e1896112d2518c4a585b72f9d25a60b6896a877f360c22a9541008e552c38983bf25060f4c00f9369055e0a4c03c807f02da21ac24286f512d125f63b1882f05861154941936902da252c4b5c01f055e0a4c03c8485194a1364c44494b88aa4a0c242847908aa25540cd955324ee1c4c39297690c8e010c02080472f1a159478c8a0f13fe27f44fb894b24f525a6a17988892ab1154941894582da0ffc23b822692871ce43e486c12aba4d42492c5c32ad9246640085c311c1240e3ba85210b1d23f603b80730c4923c63b5805700a2148496c48e789fe14242c248e3a592195c4b54883ae42483cb92487f8832265242cc41927f260b41c647eb9b1a19446d4475f8ebe34543f5887f1b9621646d08b8d171e197cabc8c5c90b3108c44181bb10b1220e5af8b63257121fe6e585c310fe47a40de81bf16be2d8c6e48d712536028405a87dd2aad21fe43f8d3f250121fe62586611aa50d8e3a4826906c51fae68a875f0fd6220c43f48e180a6015c30448839896372c3308b5f16c6354c8f481bd037e2ff494d888319c235c40a780a1027e02d43308d5323d22ff4670841916c606fc5af81bd2536066c69987df1b6e1ccc9d489cd1182550421f933b03be50ecac381fb20a920864108d32910706a4699487f8ebe1fac6e588599b1a197c6254847ae5647ca3f5cd150fd606ecabd8b5f2ae91fae22a8d148f53129c9d94769a9be5b1a3afcd710142218c05a474580ae5ada39ec74d10a11bf68e8871931811ace3ba86a588961bb22ebd1a120ee17548d345cf88220b1421b853f8ec61e7a29ec7bd084f112485743e793aa1e7495f43e5876608741db43e183ae3ed218cc0eb27365002138c5cf07e502d605a8dcd11ce04666b981191a2e0c641f28dab0872313421b8cb708661a941f38319016a37341f28dab07c2190c4b38ce317fe04fc3ed81191a2e0db41388c87081e0b1421b8cb7087231345b58b67033623f41f98db9122a34b447f920f2fb20e321f3c0b51b9a0f946d583e10c86259c6718bff027e1f6c08c8d1704e2321c20787b70fc647ec4da8db887c335cc1388c871a622ffc05d81191a2e103c18c8437196e10e46268433016a37341f089431182109c2158ce3027e078c0f2819b045e5d041f38d54884f2ffc6988271190e02ec08c8d17081e0c6421b8cb70872313421980b51b9a0f946d583e112862dac5b384271aaa14ac3bc877f01d225ac2d885911cc2482c27e96830a7a3eec9b9808d094e565c19d85a51b720a444249584884f2ffc05a8dcd07c2250c1f3d29107cd09c608c8d17063210dc65b8439189a10cc05a8dcd0e9a10b4165893706ae35541838d73084e34c4ba882710eda164c6e3442787ca36ac05a96331b990c666b980b51b9a0c641f28dab0c86109c3ed853e884f0f946d580b51b9a0c64321853f07ca36ac05a8dcd0632175c4a284070d66373c08c8d1706da109c11b8d8e8baf0f946d583190a4a02d46e686430bad0f9e4358dc686330c646e380b510d6373218ccd310e5e1acc6e78757016a37345ff81191a2e0c6464382650e7a1bf42058ce30e8a276499b83e68e8b1acc6e780b51b9a0f946d592890fea632c6c7473d87ca36ac05a8dcd085a1d346b982650232345c16082c7196e0d5c67f83071aaa))) (q (ReplayFast.packedGroup 6 0x15a42b7946b1e5e3b145ff82a31e6d0d3e15792a5061a19c43398677053e0a9c7628f371a7a09d437582df0efa0d3a20ec8af083a3aee1d483a51cca3c8c1068cd092fb3994339867509ca39346d288291e6e13b479784dd09be15fc2f18e21041626b2414c2bd105225f26d2c4e50f761efc33987b51e6613ac6068da49c9b19c43398f3109ea247c79988292cbd209633886730efa1e0479b88250dd5107676c88db1c9a0e9c20e8f37053a3aec13e82452c423b1275dcf230622120c7754ca184364e6a20ecf230f761c5476c871d0f861c7c3388673104a4884b2f841d1e6214042868eeb066a3cbc2c285ff1e660c442f4856d194139364578e6502e6048c0ac8e498bc619cc33a85eb0be23ccc87a8f2e9c5f013414e88849bbf01340258ed907523992127c27b0f760eec1274ddd8d763cda6ecc4e51a4213b46ebc9dd1e5d37563da82f7073e52726e7c80b1b9b19c4339841c9b8f1394655891e9b8302748b54db9877609ec0a994a6819302740644db385ee2e3478782df03b602f26d5c0910ce619d4b0396731e6215a42bb97051e5d369624b8f2e9b4303e40828e189b3b1aec05a41fd83fa07a40f58e0e9b1f072c96a4d8580a2015419e4d818f0a4a344ca4d7f8eaa4a3a67eccfd00aa1c5438f845925fe33f20fece5703fa384a6bcc0430cee19d4052812b006935ce11081349abf075c6f84d559cb639c434c8e669a7f3bec74e81d92c9a56ac71d4d319b7a1ae46e54d239a463ab2696cd2d09f213dc7a04d2da8f63d32692c6710cea5772691ce990d323ae2690c4f309f23cca68bcf2f0cf63b1a684cdff1c0a17546f44cfd99c65ce267dd5e31c6133d61c995d499df09b475c4ce3836606dc94d45198fae1462631cc631de5335e33886730a164e62661c50d1955304660881d7039a38ba655c2bb07d92e3633886771719324e74d82e31d4131c66fd8f0f0a723c4a28cc7330a3129ae9a18a6a98d737bc74d82e51d2d317e13a8391060d305e1588292982b39dc73d82e51bd930469a38e30981714341f64bdb855a4a925eac08501060fb25e8cec11dce0b946fd4b6b85420a9475e495786be255a09cc139142321b44d149ffac7a317a2a6c7bb0f6a1e3c41544b78a9a12da4eec6730cea17ec26f44b99d7619ec76c43c7a54a0eca1b3c7bb06ce0d7c952824e86ef1eec3398677076a0c8ca53426dabe63a5a09cc6710ce6372c09c826d17aa21a46ef8dd884db0ddc3dd86710cee09b41bc83c70972099413c95d723d60ed4a538447254a021c0a844b986ee0f1c13683790f7619c425c83b50766496c8f595d6897304e421f8d2308d604e41e3826d1e42102c60b43c78ce619c4375813910d23742136c26d078e12e24decb6b04810f1e1bb8c5f0f6a0f1cb1e839e878f317c33886770f6a10a41fe83c6897319cc33886eb027221a467e426d86ee4c343dd826d097210ac5e889bd08f6119c75c83b513fe36024dec67709720994338826d085609e47678c6b1b961c5438f8ef906820b9464c8e0b088e537c19c44b984da04e46e587150e3e19c467e8429192612e477c83411986111c19a83392496537c76782e51c1512e61bb87bb0f6a119c17b83b5078f58f41d0426d86ee04e43dd86730cee1ed41e38cfd073e0e7425c826d137a0d5c149824e937b04e438f91f11a462e6c7908377261a1eec38686730cee3be4183962d1d2a0f8c79684470526330c1db89dd0252027494d44b98f6a0ddc1ce81391b961eec3388677192663bc13a83b30566111c77c834119850f1e790871f23e20ddc78587bb0ce219dc33a87b504ca21a41e3839f073a63bc13a83b31dc2022c14a82b308e6013425c8bdb1df23ae479b8f4d020a0604ab58d7e878f099466589bd17a10dde09c8dcb0ce219cc1e983cb2b621bac5ea8ecf06ee33f41328c6b08f23c8417184831df10dde23c86730ce20f4c3758dcb17aa0f2cad88ecf02721c7c8f88f2128d20ddc237848324623cb477c8e9505c60f8c63843779e421c7c386826506060c245ce8d2308da56ac79683e31d29096e3fb869c849f11c41d941398272093c1bb83c718be096c411963d1e061adc3da92231c96579c67389db870a3b2a4d7d63d135e51821e3c6711b7a372c1278377078e19cc35c8dc48fdf039c2c543c78f6a1eec33883c718161fbcb1e922317a2575c4ed925b14223c823f7c7bb076a26bc2358bd113b63c821e3c7b524ca4c343dd83c71d721fbc790846b076a27fcb1e8e5293ff19dc33a81cb03ae3a54705809f025e010401a47ef880e076495696671ca50f1e3dd871f08fe121c23991f11e420ed41d9841b082627fc6384377907a21ba127c83d048f0f4c43741399b9619c4339860b1a2e093c24d813907760f4c1e586eb048e57547298479090a3c840ec8eb8848f1cb43388673182a304460587c91e2904e6655824f0c16345c6e586710ce619dc33a87b52d2657849328f0b0112022ca39818502a209dcaeb8e531d9e338c67a8cef17a233ec15081390fde466c1e383c1048e09142098377120d32ae12786710cee1ed44d7963d2bc20e841cf808b190f10a413a424f8c16345c3da824f0796096c911963d135f0f2c3dd871f0e1a19cc33b83b5294e111c23598ef24860a4a40ac7550eb2357a1e3c6710ce6202c37587c90f76265479089cb08d626148c2424f849e) (q (ReplayFast.packedGroup 6 0x44798841d049e014c0ca8eff02fa00ec1c2963102823a24004801514a6221402088d11bfe0b9412f406d832a3bfc09b8dd51d8a58c4744821b177601b220ec109020e3bac2438eaa8467004479888d50466042407e8bff1dd6388476c834f855a0d2e19292a4846700ec0088f31049e065477f817d25a6013476c8009032a3bfc338823324b63b141c289ec849f139427a84e91bae3cca119c37929e900460088e89024a065477f824f06f208cca7a424f80223a2409281951dfe05f412781411156243c11983c08573024c08080bc849f004474481951dfe08cc0be813700761eec3e187bf0ce219cc33b86750f6a0e141c18ec51e1e01146ea82772bce25ec13c925b05fa3bac0458f3705be3b646ff8101009a4fb4449888929a2376479795f726e900460ca8eff00223aac127838308fe3c3a127c195026e1ed420e8dff049e3b141d082b91e1e365c1748bb08573065409b87b5049e0e8420e80111d5611ec7628dff0e3e1c34775830505ca2ec2127c0111d5610746ff824f032a3bfc119817d007619c433986770572579c13c925b1e6e0b7c76c8bdd009a22145e486bd178d0ae60088eab032a1eecb0782b91c42065409b87b5073e0044755834f1cca0d2ca2c434f82360624120434b841211a479142b9832a011477f817d00a20294529929b1cca048472494bf0281093e08084871dd500460ca8eff02fa04dc008810501fe03e47758dff1c4237540208fc100a2294c9338e651c9207d44b14011832a3bfc11986710cee00441bc838507063b14787804512f609e492d82fd05be3b646ff824f017a023c94d812f1b723992127c893112e23e441242338ce219cc14a82a9054a3cdc77587930a161bba008c1951dfe05f415c823303f63c8c0f386730cee0d3c44988f506960044191824f1db100460ca81370f6a0e847628eff02fa3bac27580112eb237fa008c03b05ca02f45ee8a4b0022530c44244eb8e3e1c3420e83048697065409b86710cee375477584eb04f2496c16f95491db20d2c186831327363882275c195026e3bfc0be803b0ce219dc3da839f078253d448681210012003c09192d312ee39946ec8dff1e6e02f416f83fc869f06541a78efe8573065477f88c9119623dc15c8ec5104a0de42754825832a3bfc09b8dd51dd60a940be803b0ce219cc33b86752bce09e492d82771e6e0b7c76c808b29a20d2c797831309ba15fc71044eb832a3bfc09b82b91d8a375477582a511920d3e485817d07810ae6464890b02fa5a9a0cac673069e0ae477584851d5605ec0ca8825119213ac9108f36904b0414119846f03f63c8a275c2b91dd60a9c2428eab020a05ec6ef803b116222246ec897c85730ae475d8195832a0d3c0eb8dff083b037479a42b9832a107445286710cee0ae46ff8041013e51ac7e08ec51e1e0e1c2408eab02f6050409081232536014c73242b9883a4c4441282b91c42024405e82df171a20a476242b9904a13ac20e82b91d8a1204755817b17ba20a61748e4c904b03fc75d44eb86f256c476283871c9911b61939642832b11b4755841d26223a240ca8dff03a213ac2408eea89d704046d993ec88db3a240ca8dff083a4c440bd953f115e36cc4128f0e832b3a240928ddf069e107445281951d5658640bd814106f256c476284eb08da0a7c1518eeb19ae3cda275c34f0ce619d4272806709d620a479b8dd909da39944be8f2f1166137444f85690afe594471044eb822e01047998d211b4a13ac79b818b1e5e0af4914419589023bac0ca8dc1115f049420e88a503a605041bc83872b623b120cac195069e045c020841d11a205fc0b98f331cca142491a93091db20ad476284771e1e0b8c42f446d9d12049420e88a51d5658640bd814106f256c476283871e1e11b4412c4751dd511b601d8eab02f6041444488c91d125864b59434f883a234409b803b0f8619dc33a8f31115e0d3c76c804d17fe11b47758299090a3aac0bd8efb1e463c5418683131c4201444128a8b0082042c04e80351ae603aa545c825090a0d3c76c846d1dd60a6402688af007637fc6d98a8a904b11b4775834f1db200ec026841d11a22ffc14c84851d5605ec79888af1df63c8c78a83131c420c34412821f2c864e3c04280810ad2525c79988270c593c567988825115e4e3277dc299009a0c44412938c9b8311dc7874db38ce219dc16f82e529363b12236cebb1b82388477d8dff01221074468834f1db22ffc02688af262200ec0bd8db303ae3b1414b8889119208d40fb846d1e453bee23a86770ce251ac762834f1db2107446888a51e1e0e1c42f82df22d6027c744812503a605040bd8ebb89023aaa6e0c41d11a20d3c76c8bff114a014415c8ec509023aac0bd8dc10082027494d812101923c3c1c381d9028137061a78ed9083a23445ff82b91d8a37fc6e08e4d88ea3c3a15cc0510572107498886710cee0114ad8827528d60e441bc82df1bfe3c3c0ee8bdd27da05cc7448a531cc93706174885e97ff3cc43388677021203f40818eeb1c4237fc064946b1b823c3c76282df10bd0d3e4578f31055e4a941a7810901fa3bac1928e20915f1394726434f869e0ea47328173074a3c8c6ef803b25a622cc66881f3090a3aaa1a7c2af254a0c341d28f230752399433886771d7622d445988f9113e0d3c77583251c42082406c80df1bfe) (ReplayFast.packedGroup 6 0x1c542c494b11d1e1eec3e185ff114317a46a248298e2a1c34b6e448b81a6004438a871d0ce612dc245858b24b9122e2b88011096e22bc338867512fa52c46b28e91091614cc414448b8f861eec2ff88a11e723cec48591d5091522867a282052c5222844a6848b1e9525f64be8e911c9e074c23f8f1a92fb1ed43dd87c308ba0044089855701a20994324490b81fa5214b2881e72e5639b2457c4b70ce219d44578d651e8922be339856924ba15bc2bc85571e7915e63388675097512de33886750a0612da2b8c0d300221c5438e8673115e15c4485809f268a162c92e88970f76242c4ae87c30ce6004438a871d01a6027c9a2858b24ba18244b180470af219cc008925d296219fa4bdcf3d0be239b22bcc7150e3a034c2c587bb15e6393c7a28e6d041626b461b88b3042a338c44f885d1e5234042bc8977886e04e2485c011121625be55895e09217034c00887150e3a19cc692858b24ba225c00894b10ce649743e187bb0bfe16646a2867f8cfe17a42f58e668cff3cec2f88e6a8b330624b3b4571915e012406980110f761c5438e87c30ce219cc718803b1216162c757925d01fa15c475692411d6a52c475985ff02fe17a46a38d4912c637bc0ee8ea1109e352c39987d12792272c99b867f0d721afc2cc49638ce219d404f855727ce5a2a4aec053025e0d32485cd251d6923e628195e091ef065c12048f582260902458c6710cea5a4a2cbc6710ce635746ad86b90d7e165a457c011115704acaf080890295225e2b885771e7120a633a80110ce212ea412c4ff13b91fbe02894048d7b142431246638852487a32bc84f0c99186e2a8864c8c3319c433995fa89d704a494d447bac9e487a20ec37923d50f0e3c786ea84c71eeca08425f8aa2398209bc113243e01b601494f080233cd4036825f1e660f0c0088e430f761f0c3da81370c5e117406e8dff078a38841318087226d0f160288d788787178c2f482591e5d098e339867504c65c1c6a284e30aee3cba131c0d30022390c02187150e3a15a42c784fd04b230349848eab03f236ac4b7866284b319cc33a8656832b31f405d8d28826f097c799806d0022390c3dd87c30ce219dcb1e8647026e39946d2860304ca37fc0258e4902f206545918bed1b1231f44af80b725a60a5412c82751d89097e03680111c861eec3e187b50a12064cb33862d08ba093e4348646826f1544322406d8022390c3dd87150e3a1f0c339867500da3aac0c7813703ce4b1c120810d1c42162c102820b09ba3a24732812b2cce17fcab341378022390c0368eab031e1eec3e1824f1d1204acb3381491e6604dc12f8603254230f212fcf310022390c02187150e3a014c52982111c42162c2b88c38849f004472187bb0f861ed40cd845d0e3a1c34a7886470c8a00a4132856119f2487a036c0111c8601b40ba963d1cc901b6798806d1d1207bc08380111c8608e446288c9115a25741278f332c02004472181210252399472495ee849f3cc40088e4309ea06547248137025239920cac6190142186a09bc0111c86010c38a871d0ce619d42f18e490bd2399479780532e56138c3f7929a80db041c0088e430256599c7998183026e08e4464890b032a0de4036977f1dfd0656008814f1c8504de0088e43008607d40fc8e651c42014c529406d83060f0415482a51e6e3bac6e783c28023065477f817d00da04dc77582631bfe097c1278eab020a004479181fb05bb0b7411c42b9909e191a008c06d0022093c75581d91e1e04dc7758105032a3bfcb0c82631bfe05f415c8977024204bc73281f51c925a5a15cc1371dd6093c7558105032a3bfc03680112c3205f40f3821d0472399446281231c9222b4b2e424f826e06543dd8473049e4fac11983b2849f11cc79182631bfe097c09b8eeb032a3bfc0be87bb03ce0ecc1da9233049e085c4838e891c42226407d83151ec5098e036801103ae07747558f0f08d206540368011026e074474481d71d5658fc127c7bb0466583c9f542338e2a1c7c9528233088e283a119c7bb137a0624b7a413780da004409b8dff03ae0774755847b1e1d04de243806d00223aacb0c81d91f823c3a036c1951dfe04dc15282a11dd63754762401180223cc40ca8eff02fa01b47328123049e37fc12f8141046604241bb8eea84bf065477f86710cee0de41c283831d8a3c3c17e8278849f01b4732812300223cc40ca8eff02fa19c4081823302820de41c295f11d8908ce091804b1e62065477f817d007619cc33a88a3115222b496984e509d23cbcb4f84de80db004479881951dfe05f409b803b0ce61ed4029824f04662434454841d00da3884024888511a20ae476283a1070a58c40a08e890242005412f8263069a37fc1728eeb17920f146e78ddc869b19dc33a804113210ae60088f31083a00ec12781951dfe05f40368e210092221498882331152014c09b87150e3e19c438686770cea01146ea8eeb05720de40a08121001e049401a8e89013e37fc05e82df07fa492c79b87971db20cdc3c08313177d0ae60ca81371baa3bac0248eff02fa00ec338867724b6579c13c8ed91e6e0b7c1a6406d80223cc420e82331152093c02981951dfe05f401d86710cee01b477584eb1d8a01145298e89024a05041bc838324b6579c13c8f0f1db23cdc16f82fd1c5e37fc98882b889d708cc454806d1dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdda007c0d3159a00440948d251a5a003c04980d301fe00e4008867109f65ad479f409381a600440eb81cd1ca622ac74a400f81a60044007809303ae073471d88ab1cf9024e00881291a4a003c06980ff00722b34696890b2d6a3c02007c0d301fe00e43dd87b510562b3400886710cea003c4de8e4b2bc212ec27d80890a663cec89b94d11d1e224c0e680928187391c89b8e8c801f034c07f80390f761ed44158acd002204a46928d2d03ae242c007880f141a4c9a007cf3b0552034c0eb80ff0072004402794d1112600e444288a50ce219dc33a95e10976022c29980bf0186003c16f814104ea276a20ec90b002104a600888f902510fb63388673083a0fb22b1c2a7053e0a9476783951e1512de15e92d6883b15343774093817e5b040498e27078a3a3a1a8c395123a3b1c2f683a91cb1098e6f883951bed04a600886710cea1c34094871d0ac504a60698011096e04a40838f44825310747a782630ce200443e1812909f6034c1b084b7083a34b43dd8f4b1c9e3cf401d804f06a23a444ae86050ae21afa1a8c671002204a427d8f3d009e393c01d8f4b096e3d1413185790a66034c1b0841d1a5a23344ee8e2929d653441a8829d1e0e0ea476f49dd83d6277235fc6710ce62fc435f8bee919b39b42b8932c84c704a420e80d304c63d3a462ce910396393a35fc6bf0d765b22131ce4f03b23c6c23c826282532eec89b8bbb02a22f84069839302520d6674881cf1e3504a63868be1072a004425b841d1a5a034c38a81290f2e2f8c1ac963d16c90d6638a870d002212dc3cb8115072a034c4628be5123a2efc04e966b29be14cc1ac80eb2972079c2b488cd1e892efe70a8bbf1c2d2f961a783a91782383a5f1ce951d1e39dc0c1803d05462efc73c834f1c2201249934bbf807a2f8a094c41d02522efc74a4be3809a4c9a094cbe1072a10740948bbfb032301a275c05309d504a600884b71a5a034c02386770cea3d345df818300a604a44628035013a38aa5f0c41d04c63d3a5dfc0d3002219cc738834b265a178c9274bbbadd200425dbc10501fe37d25b2c18302ea39aa591c04f009a3b6a566c18314c7060478148c58092034c008867303d6298c11a830d118a232c44c94850ad2497454592d3007a3b24b148ec695170a54952891c94c707acbf49716941f041c78849dd8ade2332490cd6f0d7635b2469c0a119a522c638a871d0b0a52e21a5ce951e8e39c4bd98f4d29823cfa131c7bb0f6a20acafe80b481a700441a580d32dd204341208219042e098a414c7bb0769162633989210b1236743628cf081a710741a580d3002220a471494b11a4a389c7068e2b0f761c5438687b508fe121c2428e1d073e1e5c70d882b070633da414ce29296238ac33886751a4a3594a628de71c2220a40ea847f1c39225643686ee883b22c4008434b81a6004433886751c265a4c47c8eb906963a5c151803d00a2011c75784f7141e52c47598a631d3627740848a8b11a6225472b81292536027463583a91d321074a364a8b878a39cc4498eb50ce219d46b284bb1bde14cc049961094c7283c7578051008e19dc33a8a63020637bc04e80350252120c1bb4a6386960d3c5078e99009a3ae475784f71d2e0a8c01e8a63110e237c74c8eb9054619c427d8d2328f1298ea588eb302f258f472b4a0f9d723abc27b8e31141e37bc0818a63151605f40bf8e9d1e863aca545c34b1d2e0d3c74c8245009a3ae4151803d008e19c433a888526222a2c7398ab12d292a2e1a78e99021e014433b8675014a294c01a8e5702422b32531ceaf141e37bc0818e311d7213dc1a58e97054600f402880470e2a1c7c3868e9b16ca1e5c635830514c62a2c5298e5702e64bd2558c53309752a2e6f78c11176d292e1a787bb0771283eb3585571d69277674e8eb90f761ed430589dc86973ae41a58e9d0f761ed4a588eb313bb20ac4dec80f01690d2e75c88f91d5e19c433b82b52b620e5413a8379072238c4a588eb302fe3ad41a585572cd50d2e01d8ea105be13dc38f870d1bde0c1c08181dd17ba38bc1a58e98932319dc33a8051013a00d430cc7c3042e084c09a45898ce633cc490422d8c3202d2069c011045a034c2c480112bc2140c339856924ba19d43389693132252c4414c7bb0f6a20a4b658c0693233d1c2b78f3e92fb15a4c3e496f8ad24c7a450c5771c011626339856924ba3ab42b7896e81a708b4450801111f2004433886752d26034c38a871d1216162479f86710ce62f8c5f086b90d762f944368be6914308b406980110e2a1c743388673097e22844b788b111f216247a38be317c21ae44148be4915f19c433988ae92df23e475748af8f264c3a450c22d097e1c7438a80d30b2216245ef45719e9617b4736448b88222102116c0110ae208b42458eb50b2f19c433a8d64891739cc02480d30f761c5438e86710cea1ed46f78039182203dc0ea94b11d6a3a847598d25121633d48a18eaf0b123ab425d96931d3a20ac2b785331d7206144078596845b15c4008848b11425784b1e80d3258e11cc11648a18022034c4b7890b115e264438e8d250e2a16244be80111a4a52c44de81d11c0a228470149bd80223494a588e471c9622862b788a09323242ca5887bb0f8617fa4bece0103a23912485c67109f522be008896f1a4a3a340698e8b0ade3a2c38e80111a4a) (q (ReplayFast.packedGroup 6 0x36446788d51152054c734814192ba13ac7168e47070e05020a9c06300ca03d4a7440d9848a019413082df22d5000633b80930ce251ac07c800f0f7619cc3da8129000238ac70a867b01b2388c0c881531c4e06bc02a83231c3e08ec4ae83a91c2220ac70d81ab03da203c6ad8c55098205b46cc423b9c3e389c711822f001e1eec3e186711c1e18142f684ad03e6383461f95ab044506be07c800102a60364711800f012604a471586770ce251ac70a867b1c2e1a6424181ab9c4e38ac3dd86710ce61ed44158e1b101e374a0a9c0f900020364711800f012604a471586770ce251ac70a867b008203d433985090356054c70b869916fe034a0d5c5090322003c07c800101b2388c2468093025238ac33b867128d6385402080f500a6063404682ad1c2e1a640d5892f1a9e14ccadd41ab848a019414041918002036438a871d0b1d054e02a80d2817f018c03380be81b3024c07c800109fa38a43ca94d881a7071c1bb40998afe026a000c00101ba01444ae8041013a4a6c09080991cda07d406940998f762574049809d069e4b8410f83b880030144020809d2536024c1a781290cee19c4a35805b01ea036400092e101de0c3420280990136059c090800f0e3a1f0c3398e551cb2396c7338d552bfe091424694ed1a2618fc0a988da813719cc33a97048133024c04e80f5000203bc18680d900a2010494d8121069e04a433b867128d6018c0328e711dc23a5476784eb1ca6072c0d5814111462364b5d400181b20144020809d25360484049834f025219dc338946b00b6018c033806501ea003c01f87bb0e2a199c2b4857f03223cfc7388ee11d2a3b3c6f2848d09d608d40f782451ca6217479681cb0272215442b81ab0282228c4548933117221c446a84c30136026400095c30bde19444c6867d035e0fa444741ab9ca619dc338946b1d9e0e1caeb84751e41064633b80930ce251ac04e80d90ad215fc07a81ab03de06420d5c34f001e1eec38a871f0ce639e473b8e551d16581412282350d3224e442e92971d0a344c46f8139086e53b20c8c677012619c4a35809d01b215a42bf834f00ca03d4007849b035608d40c880eb061a08ec25c8d172c0a1a64141423b8ce2311a11ac221064e03aa0d5d5ff1cd9064604e805100824a6c1178167044d054e007803f0ce219cc122867b10e606ac6d841298a1622ba06cc093013a0144020929b0cee19c4a3581212bfe036205fc0bf02ad0366049834f00c6019407a8ecd1dbe3a4412281e901a603bc18688dd02a9034e0a9806300ce003c2b4857f12f63cf40ab848d017f22cc49484c2812704140838da1176e3bbc04e95ff1de901a614a82a705520a8c0c88ee2802319c433983c2801f0044a5880110ce219d4b498011025219c433a8d65001d004e33886771da251ac48e400f802602fc14e8093001e034c03480d30126004c05f82a3001e0a541538191046a01941d480d8846b589c17b8d5f1c65064638f86710e1a19dc75e8c5f2b610366339867705260c341d280d3069e06447198df11d86396470a81f301b247fc66841918ce219dc13a82f71a7a46546034069847601a403282950ce219dc71a8ed11be6247472d81d72b6209d41bc82df17ba56344638e79046a07c40f98e1703223b5a11dc06900ca0a543388677075238d46f9891d2b6209d41bc82df03ae08ea05fc093002601a40328295001e04a406986710cee394c05f95b104ea0de41c882df1e4207642b88e0b04772f74b364191821e11b205fc06501a6004448e8a8b1d9e0e94186829f07523cb477c8e7103e60d3c6688e2b11663c9c44f8e9501b2258c70540938026003c00881291a4a034c33886751aca0e540c884fb123a44dc1d480bf0476382c049834a84770e5448e83a900ca0a8c6f883511cb239dc0e6932c817f3d341518eca8027003c00881291a4a34b406986710cea004c7a080bf1aca064470291371d1e0c2cb1e8e6a817f004c20e8f3b01a600440948d251e82041c7a686710cea0d84725803b29a2232425d8557017e3812061c885262222aa009c0110ce219d455880110252349406986bf025200446928d2d001e15e420e8013114a034c0c183bb119a165c131823b110a01bc988894d1156030c722977f1d15030e69288f90322030c89b859b0f02120c73d48f98ada391a11dc8a501a6060c1dd826300de253411d45978b2e0042466c12900223494696800f0af2107445280d3030619c433a803b00de22244a688c9017e359411dc0111a4a380c2cd8781090637d205fc0d303ae08ea009c8a501a6060c1dd80111a4a011c33886752bc212ec03b80890aae366c131888500de4c444a685951e72380c45580c31d1a075c05f96c1002638942f68a531cd122ae0e6967e84c700ec01e803904c637a2452cb230752359a35fc0f5141e366c04e968a8af3004433884fb01a600440948d251e8e041c0c18d2d0ce219d479f804f0ae2382c01c8093110a01bc4449311129a232411a81e72bc212ec0428533017e5b042ca808f1c5615a407645718022165c094400f802204a433886750ae2003c2bc8d651c1515e600881290ae2003c3dd87b5105619c433a84bb0aae38144de8df68ae31eec38f86710e1a19cc33b82950ae20a9c15482a3053a3b8c75f8ed304ea0bdc6ea963d290115c678582a505423be47678dd52c7a) (ReplayFast.packedGroup 6 0xe1c0ee843d2a6d02e60d9973881375414a5e9630813351840d494f2812f1cec4e9409382322faa033c2f1278501961c2907880c7193492c8646802b000400a8e570f761214b78401580c600543dd96f080c7121400a40199dea03ec7144015802a00043e186710cee026c739812700c6000404d8e73024e024c00a8099000239cc00a804101ea19c433b80671c2603ec04b8e9b28d604a474b80650032015c12c84fd01a63032032c6770ce251ac007849b025233bc739806703fa010438a86730cea01545ed8323006a4b741118c311752104c0d28ea118860bec2a98e608033003c0008ead091a3ae402d8065007e3a646918245003221cc49d88db2c0a035413f409b8002005405c809b1d5d02e600080f5017d024e00080f5012602e475780bf81fa04247098e9b08da292a05cc0150126000404dc0dd1d69024e00a8001001e126c338870d0cee1ed4049809b00ce384c07d8e9b28d604a467780b904ca39842a8847d10a102e673981fd0ce2089462b409b8126000400a8099805257fc75a4093800239cc09380150f8619c433b80639d5e03f40848e131d36027403394df28d604d416f809300023a5c1a78e99048a018c03280f506f251b4a7488ce812757541bb4067808219dc33a87ee802b024c08080990136303412c80151dda39740808ef30bda003c24680f71c32000474d80f50f761c543e187b500ce0f140c78e7b0482049c0f38219028202fa033c10101ee38640008e9b01ea003c24d8e3918c62fa40e880b91cf612a4109856926fd00561bb809301ee000400a834f0902384a00ac377013604a404c8c0d04b20004031806700ca003c06484811d663a646918ead091a17b4263969d1272005414040c986ee00042408e568137024c080810300023abc04d8eee8133024c04c810300023abc08084871ddd02660918093020203dc70c80990192065c28487bb0f861824312412381360326049810101ee00047098e9b01320004094834f1a463ae475680511cae142407a800f09361eec3e186710ce618242f88d95165a09b40e382b31baa064c4b440938246024c70080011bde1eec3e186730cea0644301815909fe13740c38de701f603220c3c057000237bc33b86750c32039c074803500fa061a0c8c7bb0e2a1c743df86730cea1ed412c84e3092e162c964808b030f4a945a94159800237bc0c7812303ce024c70080571bd6018c3dd87c30bc6180c27f94c50c5a37b40938157116a243c40580011bde063c021806300ca03d40a883dd06f20f246fb4153831e0902091c0931c0200046f780f50f761f0c09188f70c05048e3dd87bf0ce61ed49638496812737ac00787bb0f8612fc24680931bd2048c2f8860902a6061c0ac8de7041615dc05f41598be2003c246806300ce03d49bf8569098624ec45b8158830f054c2f88ded040230f20a9c5f1001e123425f80011bde1eec38a87c30f6a079c05f88a11bce0864109814190ba11744b7813881b3065c35e40939bd617c404940c9890e37d2049c0011bde024c6f380fb1bea026e2408376812700046f7818f001e123425f8deb01ea1eec38a87c30f6a0f146f68127012602fc304845d12de090409c821910b9024e1e282011bd90006033800f01fe03e404980011b36379c094834f1c1637cc04c8e01091a1a6404d8deb019237b409381e901b2131c2c695ee81b302642f88e008193003c04c8e01091a0f146f481f50be252bc4d6409b81fe00040498d9b0252382c07c8de7069e37cc04c8e010d3203240288a530135032600786710ce6011406c8b7c8137000407f809301f2379c1a78df31b3604a470580991c021a64028800f0f761f0c38f86710ce637b404d8043030e03246fd84031a260f8c6fe8221148a17fc4b481ef0566314c06cc67b1be1032604d804309d6000407f809301f2379c1a78df31b3604a470580991c021a6400782f71be219ec2338ded0f761c5438f86710ce637f494b81ed1a26314c072885d12ee32f204dc0ff000237b404980f91bce0d3c6f98d9b0252382c04c8e010d32014407a800f0ce219cc04d82f71be219ec0648b7d046a4a6c6fe81ed02ce314a064c00101fe024c07c8de7069e37cc6f88245001e366c0948e0b1bd204940e580991c021a64246805b00ce00fc04780c91bfa07b400c8877127622ecb0284c70c9e06b2064c00f0252382c6f8867b1bd219c43da8221074e37dc1d081ef070a30a204dcded1bd2072c1a78df30252382c38f87b51bf6100c064809b1bfa08841d38dd5073a499c0f78ba2813719cc1f181ed1a262e9434c80e701363802064c34f1be604a470580510ce608d46fe83e303da27cc6898ba525361a640b482591c010006049810701ea19c433b804128d6000450780c91d92014404e834f1e263b740a081531d1a036427582351c8e3c941c381ed23a5054e33b867128d63b24ad58e4710be0b7c06640d9820e0004049800f0cee19c4a358ec901b219ec7a38a0f069e0144020809d253603d43dd87c3026a0ee415d80410f761f0c3398675064e22c4b4892290326180a0a0c107000219dc049867128d63b24507834f1dba09140288041013a4a6c09080c900c6019407a88cf11aa22a40a094e91cd105067898041028103660838677012619c4a3580011d92283c1a78edd048a0144020809d253604840648f1300c6))) (q (ReplayFast.packedGroup 6 0x2bbc2ba80be86e31f243ea8aae84a71f5454b413d803a21b458c413585264cea00ec01d012b21b408c406f830e010402398a1250e29c43b08bf714e500860c386590cbe29e453b85c316b5007623a89c3241a472c4e488ff1396239499b818715021d8c4f087d3105e00dc00f807d02b22ab42548ad32a82298439d82c3082e0f8c334825d0e6e476c9b5898d05de1ecc15384a50942025400e880b26760a4c34b86d1131225c4037813d071a094c1b88870803b19e45698187150220f400e8021016a36743f487ed0fca2e1c3af8a3d0ce6201c1df813487c7056455684c315ce061c5408475138648342548ad3239627244bc8045008e2e041f18747016a1a443f687e50d6e28f491d83bf165d130e23a89c3241a472c0c38a8109522b4caa08a6106a22e0425680b50fda1f943af8a3d168e0efc25cc651165d12b60c3801f008a011c03e933b05261f7c36b8692895310dca154475830e2a043e9848d08ea2982246c187150201147ea91e715a6181c5564475aa822b4c4e88a0a88db010c02281a9083e0e8a233c045008e25ca21ec7410e86294220ec9f7027e2a4a1a8c4a706a110163ef869287c72e0457387df07510f0e53380d514bd0ea602280470e8e1a521d3c7570f090d468f3932f23b504d62e6954680b3214c03d807900fa01fc02c81350cbe2c821a7c57516550d2e05d813f1ee50c9e2ba8a2086470b5496e92c50522201ca2091de84c7098c2b2430b8cd24c5a17bd0491f2e074486942f18e5a211215dc2011fc50a0e8818387223d0a068669451213d09fe825981521a909b623e928484c714842d942619ed6410c0e6903284b3060483542579002525211dd0d30baa40c211ac2e9149106ae56780d515ad061e03e807b00f201fc04bc097035502fe32d8b088167137430440978166202405f808d012e15d40b6845f003659940c380e924125b4c31696ab039106b602280470e8e098a0c3c0970166061c316845f07a64a0a0c3c80902da5f44c3840b3817e023423080b3164a061c5718b770082011c5fb8258830f02fc04680970166061c592845f0042118411a8aed15ca194432d8ae115b642fc07484df299e0a4435b86f528820cec99a82c105960b5419f8a9314a206b455d4235817e02340c38b2508c2098404b845f017e023401080e90a42238ca6782910d6e1bd4a20833b266a0b0416582d5067e21a454f8a5d16a209740d68ea515ad06b639b840904ad061e059809708be02fc0468045008e118406a8187166e2b7c59987472ed21a44a7087df0d6e2a6459881ad165a1bcc3ae93431026479c52b41ad81aa1d1cbb487df008a011c34886d510dd061e05f808d0166025c0d6865b030e5bfc08c41878042011402381190fbe1a54388874711c62b6a059c097017e0234010801b2cca14cc0598235030e14ac3bf88e3299e1b542da418781aa14cc22f8021008a011c23096a104762cdc5788b33165a1d840c38b2f26861cfc346850714ae5da43488b3104fe2a620c3c0d516661ce43b08045008e164c9d389431396061c598423b8042136cb508533008611841368b051716130414085af172208ec2c990850baa261c8dd93350c510a0606a8b9b0042011c9a18a6b0d1a141c3148b97156a183420b98b10862468a136c0d50cb62bfc1368b0084ff1adc40991e684db4e9c4e4981f31622af41b68159152908d65928461046a2dda131d7690d221f7c37940b3817e02342308b7701662c9411ac651167902ce23080bf011a025c11a8b77105e008426f90bf04c62bc45958b2d0a26129c39a826d2686295c13f93d512ea02cc8ed8b31266a2a6213fc2c1058a603c561426d965a2cac5788533008e16bc3778b2f0b262e62131c461017e0234130cb7704b3196c57c423b960a14cc02385af1722164c8d742358a66117c01094cf0ee6452c14896a10b0603a4964833b0f26537204bc0bf011a025c51941878fbe262caaa8692812f025c05f808d030e06aa0fec1fd0cc2197459b41fd960a197c57841af901206a4440419183f64aba0c3c041008e11840c881ad0cbe0464592933523d24b148f68a9f03362d5c3ed81af16de5a345718bf716be280c3968187027e10649d481c783f6185c0ef41af8a56190c06a870915c6280c5a8921d14b906b62308b76835702fc587808c83232ddc3308af8830f1cb441f4097817e02345198461017e0234b32801b012e19645bb413580b219643298b3681ab1f8c4c9409788c22d3c516865f0cc22c8457a8097030e28b421c80d502b204d454d4159879649ba09aca59258a2d1448d952481ab10b406a409788c22d3c9628b450eba1fcc5168047169606445a487c902b22b1421c809702824abc52c8a9b13ae49bc9ec813483232d2c2308b4f258a2d143ae87f3145a4cd454d8b0b0fb605040c3cac502b3070c96e414188720db4206878a826b25e49128b42824706a4c6440d585961d344b640bf88c202fc5bd40c980aa01443928719067902fe02a805100a602fc06480d308be0cec1d884810455034e0698a2b0cb6288a069c65f0cc22bca064c05700aa014c40486090b860ee422f80c90cb2198457b40c99446195451740bf80ae01540288779242214ac035833d08be28dc32c8b4080b3290c516865114510036246806f127652dc261400b821e63c2004c059001a002c004800700b6) (q (ReplayFast.packedGroup 6 0x35440586f502b2007c0208045008e0cfc010801d17022ab4530944b087e09740d58a3d087633041738fa08357048c0c383bf03762cbc3288b46803b06b419f8021006e108c03e812300fe035440586f502b2007c00e818706820f0c524944b087e06ac21d8a13077e06ec52b865114b106ae36287cb0fda011402396bf19820e048b1403780fa048c03f81ad01aa202c37a87ed02b2007c00e8043008a06ac01b833f068200841e18a4d14921f2c362843700f6524c1c0838320b506ae3f68123003e2b4c556807b0816282a01bc1ad01aa1fb40ac801f003a07f4216803703562a9403d840b141100de03e812300fe06b406a880b0dea1fb400f876300861f2c39586c52a421e14a998437133a2a3c49880370d0107f6091801f003a061c03c807d06d607f41e187e1149907f603e812300fe06b406a880b0dea007c00e81fd03562a9421b812c83fb0114362952122b210dc12e8a8e835b00745b74135870e0e147d74123803a21ac5b7407b86da2242032c82f154a2e0c58a838506fe1fb42ea85d32919016631b81c8803f007c0c3801d150e10ac091801f830e0074543801f10d62a0200fc187003e29d2010c42d2f31007e0c38a6d030e007454380d514fa1cac3ab877d0fb2010c020804500fa01fc0108a47085a0c0419f8869150a1bd400f87ed0d8a54cc01bc38100c900860c3801d150e035453e825d10d2007e0c3801d150e035453e872b0efa1f64334882f00860114023807d00fe2a1437a87ed0d8a5474340905b22ca25d42e9837c803b061c03c801f008e01f403f801d0efa1d5c3968059064e094c09a836b00f629d4523846d14da479c20b89cb13924cdc4c588ff12f210fc01b8a7d0e8e06b4b9f8351142e19840108a72806f061c4ef8043006e011412e87370d8a1b1c3648a8507a607f41a4834f20a60e3c23f932520790d3e0c3813f13c907f60218041006e01143c38f9d209e454c081933880f7094c236825300b20c9c00e875703fa0d0494786b7153e595403d837b07522d0c51c8651069d0ea602280472fc10dee03d8659167901ee0fe801d153e595439687570682016419392751396262c3c3859100f601e4020804700fa01fc29285610e8e2d521b8c40d017d0d460c38a7500b2007c02280470e8e0ea4b9f8691150a1adc3f6853b247629da193c7c70fa61f441d48b14826b010402282cf0842560a02cc01d04a60d4402c843b026a1f4c3be882f030e01ec03c8043008a01f403f8371064e287c54995410aea29441b58adf083a0d044aa91e70fea16e482f8e37209e272423c89a906f641721b8c46d04a50c9e00e825306a204d49d389cb1316239439687570efa20bc0c3807b00f2011c03e807f064e55041b589e305860d044aa878705da14d429c8ee913190c9e00e825306a204d49d389cb11ca01ec03c807d00fe0c9caa08a4905860d044aa978e864f00741298351026a4e9c4e588e5101a07f6129954114b904d60228add0c0e550454b8a5513fa479c037d6531019016600e805900de04d458e95512b3904d602c811880df1f243e98b1c80b32b8c99a805913aa21ec9d38a97217a27f202cc7fd06a2094c00e872d0eae214c4179289255e1e8c3cc87a10fea04d45848b2d00de2c84193805880df0dc4c078a2903fa1dc443a806e86e31c6c167887514ad0c9e9d389cb0a2a48b44c6819b136104d6129801d030e0efc09a8a2514760dc45168655064e50bc35b86d70d9a28e21b8c673107620842ee8a210fbe145c51c413584a619643308135162e2c2c5778673104104d609a8b4515ea50bc35b86d70d9a2d0a09ac253030e007c03e813504a64cd441d801d0e5a19cc41085dd152a1f7c57e87a913f50d46129801d0e5a061c5388a750fa64e9c4e191cb06a220fcace928914fe2a143fa867314ee0efc50b86590cc229e44108a7286a3094c236818714ea29c41298a6d06e255042568a4706a229f21b8c253030e29c453a93a7150a29b421989cd118227244a9883d00f601e4021804100fa01fcaa08a4713ce255405d813f1ee60794365864b03f629dcaa98a1684a7061c53d801d0e5a05645648437017e592420989ea817f10dc1b8406faa82295a00ec47500de1ce400e8187008a011c05f815904a610f4346873f0d22119c54b8b1d14ea295434a86b7162e105c8f387ed0ec61f9c9db443d803a061c53a80bf003a29540ac801d162a01ec03c807d00fe2554161876300de20bc03d807900fa01fc9a584b113964cdc21e80bb0a6e476c4f7443da696272c472806f05861ce400e82ef04ba2a5a05fc1590e8601bc39c801d017e1234129843d07be4c2ca3e443d803a0104022843c891b02fc037818714da1f543a18739008201144d08365261629bc182836d05821a0a05fc01d091901be00e80bf02b211d456e8a5500de12360c38041008a29d421b843d93422b02037c43d030e01bc3998a9714ea2c542338b17255e275448984a92a822b02037ca970faa12349e5806e891b01040238bf7030e1fcc53a8aef162e592432a86730ece2b0491c8b0a88eb007458c43e3859e25b21b8c2c70a7d02fe0ac80be827b10443cf40bf827a0dc400e8187017e2a0424680b51faa270c3f68ad323961f943af8a3d168e15d425c40bf86e2061c0208047152e479c4e191cb163a29d456e87ed1faa1f945fb8ac1144a) (ReplayFast.packedGroup 6 0x6e00d966503911ece04596c48f5b4c7c6d747a9a1060e148c746d38cf613cc369432b86564dc439347a7992a10ec61247a3886a32623d0c40b00f51e6e8b09189070a41c23ccc63703850f861f090708f27538c925879287e30b1c21b83f08f270f34129478b8d721cda2f3c7f1130625e4a12869b0bce20421ffc1b307fd1db682281db1ed91d96430886913450cf6211963286471dcc16a845305224b741919749014a0cf23b0c08927c50af615b82bd04a51d36471845f0e4a14dc145944086170db418546d585221b523a2c5c30039152638887190a92595cb43437b85aa4b7422980c906f51ce633887df0f891cd620f896a8e5300ec0bd810510f11bd60c996808dab1dc4a3f84d501d2117c19e82d705a600d40b397d08da313f42bf97128d97038c11f822a84d709ac95346bf85565fba325c50b0b6914b640387712ffa4aac26c942f051e0ac435f801d0f8215cc29693bf0b1e142c08880a7011a02a4a7293570e8e5aa200ed42f25560ac414784d9100e1dc4bfe864b0bfe23a40b5818d0a6e00742c746bf82da1ca42b986088d53117c0b694388d330d04bb6469790623902332c0cf01a200a4a194541807200f401f803b20b23d9c2ab905685df206c04c427190d209c4210841f007e00e401e803b07a61ff499d843f2b0e0ed48f590591ece415c2ab864c84e321a4203854108522db413889f1151a1f5417793a913921a6455f42ef8e5a21b4568427190d215042148b6d080e09c44f487d5305e1992138c86905de15042148b6d080e00f401d8271033a1a5c54e87d510b11a5e01c803f00760db41f48a1b07a61ff422483b523d642047b6855720f509c601c803b03c622fc46188ff139e1994a1082710f3a2104436872d155509c601c803b04e11506434840716da296c2a082c5158d150639d8039007a1aa2177c869080e1a5c214886d0d7e2db401c803d007e1ce442289cb128223942a0870705de296a35fc039007a2ba45278ab918ea0b14354c6a910891a5e434803d00761afc34b46658faa199235fcb6d153a2b1c50087d5217a60b4332469795d227d4548869715711ad604f81c08d3300f401d86988d53594c1774665807a00ec20686648d33254c47f97e70f5a0e3234bc7d506da2162349c449091113ee0ff817709f659e49194691820a2f0200ec01d12d11a3600e8a528d17007467e4683803a338a340c01d132119f600e87448cf30074ab9466f803a220a2acc01d0ab1199e00e921a8c9700746b0463f803a32fa319c01d211518a600e88168c33007435a4617803a4ae2306c01d241d181600e93788be70074baf45e1803a47ba2eec01d2e79176600e8f048ba700744e245cd803a4c222e2c01d0d5116be00e970c8b5b007455145a1803a55d22cdc01d2aed165e00e95b68b070074a8d4579803a51c22bac01d281515ce00e93768ae300749b9456b803a480a2a9c01d25f514fe00e935286d300741b4453b803a472229bc01d256114d600e91c68a4f00749144035803a00d2046c01d01190f7600e83dc8a4720ec41c81c48a2f10fc0e04515a2fa45ec2b79014859f0c1c16882cf0381133e00e84ce8a271ddc3b782928a0f007428492ee89f705dc0aa441d807a1072275c1a92c890c9e39d832689b710342b544b1905a12c2263c7d31bc1130e41d8eb087db142c1f6448b8e76122a25cc7d510fd0e2e29085a0862f1f6c1c54125824a0c5a0d6c1110359002e192800a8647114c191400985d2002214bc2972d7512b640185228953171433743f9889e0fe2249c757194d12360d4954688eb06a4a9e439d83520e721d1c1a907450e7e0d4839e88db06a43f44213842655fa233c1a90a4d0d6e223835b050e0cea21ec7a70ae510761b698b8880b06a488e43e3853e27021c5c36d07150f563ea9884878720e4b7d400582f200121dfc03f124d0ea6152958887431a2c1c7c4932d250dfe20988fa86fb0ee41d981312e610dee00e81bf0e3214acc1e434f80a2015c2c3834e8487067412143518fba01cc02b805300ee1ec43db85f2869f2dec57d8661146d0d2602b80530b865c72193c2c508221d9204dc24501350c5e0e98ce884a706a41d040f1807604140f68d8e81db4dc407880ed0b6616b4053876d2e1d030e01c80c2846b00e4081888683fb00e407b8878835b15fc07641ab87aa52620c3c4ef09ee46c20acc03b00723d9204cc1930131048e00e98691101035639882c306820baa062c02d0062072203fc74f05a20314182407d82f2055a03cc5e10f361762032c7d3270e5d4a023cfff062e442a01bcf7703e23d4a00ec01d10c600da00ec01d16ed011639285608087170431940419006115c1d9403792962d9a010d0611f4e075c88b401f8d6e101200ec1ad003a21a405a401d835a00dc211801d0e9a0f8a00ec01d035a00dc211807d024601fc06a880b0dea1fb40ac801f0ec6061c03c804506d600840d58a5f154a01048aa84151411010601b81ad003e1d8c0ac87ed00fa048c03f80d510161bd4211801d00f2061c1b5802103562a943e78a5f0086011c020905f1dca01948bc40418086010417483871ed106ae02080450f961cac36291592a663eb48c083810469008603c8123030e01f41b581ad02b2035400f804517022ab4530944b087e09740d59157087628f200ec1ad006e108c03e812300fe)))) (q (q (ReplayFast.packedGroup 6 0x44e252ad4b10a8d294e3a782f50e4d2426082890894a307440e98fba943f1d3c18342098e9e0b3418240fb841203ea50dca1f143644c2315c07700e618aa13fc8690c990986130827e949f43f484481cb2291293636e808c92770c941d841fd9276454489390a7201a3e64154970303f9292e7df81d720f9291e5258a471ed2076c82f4a4ba22a3e3c0ee903e94935c8494f4a4783ae07647d240458e26011250fca1f1f7607348794a1f839e287a522d08d03ae3f3251dca3b223527c651089f0947b012c86349e993d23f7a51dcfab03ae41922aec70d0e3a157251cc70d0e3a1592499d7610f0224ca519c4fb22fd28beac383b2945b074c86a4a2b90c6188a514d0a90402435a512cc350b2630e2511c2a926492796235885c9217012c4854989809e012c8504281853a0a04444497b93ca470a289c2490a2525de4bb897b22a60a8c8ba48ab93124522361c6c30d8e314a130d35b207607347b942039156080c1308f81206128867ba8fbd03ae41e250fc1db1f19286e7cc81d521a9285e7bf81d7205d284e5e28c01081a2f4a507d0a7227a07fc86a4a0d8a425c7a505c311062a3ff2504c1d71f8d280e015827686131c3438f830893fb47ac8df972a93f711cc42e49f797561b045d640cb8abe032a4fac7111a3d0b2638582c893e727d44f9904a93eb5e340ed81d91ee527ce6a68f9893e344cc82681dd1f3527be36286c11a6d27ae3be89ea9267454488081cb2119231e49988c693d7301460449e983ae3d8240ac75710290afe3f482bf0119115e22b83b48f531ea48b149e78e225fea4f2c4f309da46ba4b1c17b0302258a4f1c17b030241a2141c283207a41041c0904293c31cb4aae89de8f971f2c107933f1ff5277e3ea899493bb013c02680492025276ea4e87c492974e04286894a938300ec01f80391edd25ce4b9959092871f1438f8942927324e44e0490b809e242a463c8c7204a05dc82049d783f2408a4e9c6c5191d271626f914c92ef25ec4bb4939820a24e24e0c939021204047ca49bda22e083484c49ad83de07d484b49a199de31ac64047e1801e0c046fa8ee71df21f8475e4993932631543608c5292870ce4952418789d2061a0f8c94305420aa48b341eb83e207aa4c9c6c518b1264640183b4931b11844018465296a3b52232c10b013a1194a544989a2361e048a8496d83f23f824a5c6f30dd60adcc22492f807e041c4b642818096252a104c105125d07ae14081eb1fde0824847496992d2411a07dc0fb125d261eb3e88010ffe261a499c17b1265261e92e860881f7042407d497b854e0a7c152897122bd25de4b8896e92eb09e44b9c6770f8925c614a9593053925be15082a922b125b6277932692d70b8c6404969a07e1e048264963a0ba1e048374955a2261e04894414585420e140a2494d83fa2264a56494b809e01348584943a2ba0a8c8c9493b809624ea3e7c7cf220d0e1e4a190ab070e42d2141c28307060e14882494387060e14856493b80923f8a471c2a911c5096643b8258918f05f40bd81732135230e46388c283e307ac0f881f703e63f8249cc93901fe041c7d449399f1e040c88c49298a6e484207bc9291ffe03dc7c740fd927224ec08180fd1ea924ee7ca80f7201124e607f810701f23d72499c18102ea409a498c05102160232497d48729064062494c0ff01f23d5a493c72d0f92360248ec5f30931098e13185b492374d2c3e8948892230a940a248f982f623e20a2c17d028a0f2207dc0fb2011241e02a8906921701247f547dd85ca1f72484c0fb02023d52232c46501dd241e01a8249074523ee1ec886e91f305fc0b990a491d305d40c1902c91c713e4b1c40bdad5a05ba003d311000e02f227dc12709f52376247803491b71d0477848d78e921f7c90048d588f232da2dfc5bf19cd23463dc83b4919f065cb40448189020e74a3582f900565a122cec4490b392336386871d0ac10a76466829d054e0a648b7429d919a45a414e9174919b0a6c15482a522d9231e14e82a92219230e888829b225122fe1c1838722b522ee0c6867c917319f428693b482ab0a84b0f8907121222b446888d702a922de08c8d6b0cb230ea458c1191ae122be3af87ea9157080c0ed8910915338f422194f684c3074c0ea8f6484073e1413041f1a12643340f88ff483d707ac10181ed03fe3f8a0f5c28103d607a47f448a583de0aee4528205057522967f7820b211d228e10d8571067522860e4927f0069227e3608b5c911f0b2c443c6710e921c9a09ec2c50279220e0d487c48b9f1cec2e7424b849609ca43fc2a9007605f4a68487782fe060c0c2904090eb00ec6b445ed8aae443a2c6c50b2965005e2f680170b1a5972438c12f2e61217ea80956690b3065c3124857905a6412350c0870d41208681a90cd03ae3e1a40bd13d2102072c87b476d8eda31fa409cbed0ca22fca406ccad0ca232ba367c1d1039a4112329c653174e1b3c61746538ca62f4c0cf8d0c8ca706740d38bf2898b13146288d930ca636ba3f7d2af1add1fa6029805507611f9e02a82b101190ea60c083a88edb194463e45bf8b7e336a262c4c5316631021f0c3e11f2644ac0ee904487c30f840ec876c8fc72f5c2c98bde8fc30ba43eec67b19011f6e389870b1b091f665549219156d1eb699087ac8f9f44fc33d91348f97448488383852089) (q (ReplayFast.packedGroup 6 0x326c52f40d18efa26e453b87e313ae4522049c4e70126200441b80d125b611fc078800d2cc602642358329038a1a4453b96a30332063422b4691838a4f34b6c432992660984b5194ff0651139e00684d997d6028405a409381a24b6c23f80f1001a1df4437842b084611ac0e2809328c224cc13096a30e120ca60c681ea81270034049424b9806055e32c8bf281a303440ab850d001a1df4b5180870de611ac3ff412d816a028461d40d182ae4b6c23f800d0efa21bc4258835109a10b42158423038a14343be96a32cc65ebca3080870de661f43b892ab09b2561c34a812d04c24f0c52a80d0825b2eb45d78b9f17462e94096914b1741055e96d800d01e2055c41b88010132598c23f8ba714ee24cc0e284212db1055e23f877d10de10ac2119461038a24cc5d340f1801a4b6c3be80f102ae11fc284862d2f5e26e40438761031a1d1c23586f32cfa4aac4378835085a108c91b81c5065207aa0abc0f125b611fc284800d0efa18b4bd796631372021c0c987610e8e1bcc290877108d659f443788350846294c0e28261174d03c607892db08fe1424006877d0c5a26e40438193031a50bc235967d10de212c41a884d085a10ac21181c503d6537c2bd89ad04c2092caed89ea81e34b6c23f8509001a1df43169663137205c40c9876103320634a17852108d659f4437884b106a1d2c4b38423038a055c1309761102e573c3848a53129625342be8993237a242c8a8908d220246e427380f082af07144fb9151230e43243489100801b00344118b69103e1fec440882325b618843fd800d10c60d3c23f881f104e202c2f1870f174e055c3908933013e59642b98a968e4353cc0a5963d0e511c3e23f800d104622ac96d87fb10c60d3c40f81ef14fe596454b85f70ae602943874157974e055c53b46678cce533a361d7832f1109660bd82588d33066c452468d906260e230cc7331235016605680588bf71cc434c4329814e0ca22eec11314c1115e40184568bb30a944b745bd831e23d22d6c17b11d1152639085488a270aac289452980a21a32254c529095110f63d2843c84df1124137436f859616f201ec03d06dd16ae22985dc88bf117c2ec40c381fe030a0a0c7d5028107de41d85ac8063201430c400d8efa187c01885ab0c424b6c41389b508d611fc2b4800f007e3d3c75a8ef51e0e3ca4153818109e607dc000857f001a3cf20fbcef5054e003c01f86710ce60064714831503ee012436193f08b5716aca6b8a28806300c48f687fb25b611fc49285fb0bee2822516c1ef03f63a1a504c81f152e282475b81ef1d25282640f87c48bf724942fd80310afe47b496d847f0ff618242e3945314dd24962fd803108fe207c8f687fb25b624942fb963d174e2a5c13094ff12fb39445168eb6924b4b6c01891ed0bf615fc23f87fb0c121f042e3809929fe2e9ca2982608e1f11fc235978503f607d486245fb806211ac41387fb076a207c3fd85f70bf61c3c3e240318efa24940184977a5160a7c8b140318efa16ac504861f29ae25dc01841fd83ea07e47f640318c42187c96d89b510c607f40188523153907f696d8863103e1fec04c81fd0bee555c0e28a9c83fb4b6c2358863153a209c463881f0c4226d43fd81c5113a551c52d85f512fa07f254ec26111392a6e0e68e08953307bc0fc8ff6952f551c0e24a53acae294a54ad017222d2a4e115974f025e00d2492d1ed124a16aa539d4df05ea15ea527c04f0092408251ec105020e460a49ec46b085a5e4238bc04f14791c3e38b87210b1d055e40581932c7a51840a58379024229cc04c8e6f1e1205dc0ab82a52cf20f22006c04f00190bbe42287d3127900c640f819328c2052c1cc80311cc628e4177870f0e421592514d4b114712826284811b0b6526d641196a28127024c6014977822226d24b8c71d0e2a162a4a6c97112ed1ca60908a4e8aef3e4c172910681bf4d7451d8a2913d228241538049062a13b42bb80df11321ca47b9906d0302253244ecc0317be19545f9487f8a425dbc2c241fd921628a451d80f726ba0a9c0fe8a0913d213b418a80df129a22747d9887f1ee507f68a284ed03f9294e529921e952314842af4a8f99160d0465d49e38eda322a4b1c96313c50ca6194923e941328248434a6b85fa489c041827493df27bc5354709a9523b54b3594df0a421c22546d28913320e9a545c6750ce61c7438a912e950f34d469586511a5129fe53f90fc950b1c2c3898334945b072c749495592aa448a1b8cc010e5a0dc2409c8131805073e5428a2d2096073c81d4a2d950a07645164a85a0ee44c40e590f295033c7c0e78e9294ff43943c0910094fb1ad44f9484b909629ee40f886e94f31fd403d4a77947628a43c088ab2112075c7e44a4f9cde3d44b3d8f08926724cc5274a7580764d3249ac11b12691cae395873119010dc66018bbd18022f4c1b88bc494e73bdc77a809894b33f7c7b081d11fed295e52b834114b10936015824d138d100690393c3080129c67fc831321bd29be53781ef03ea4252537d0d50402429a536c111273529ae5538d3a94cf04ac0e44a61abf253c252fc50d2b0a1baa52ec2690d29291668c840b19c928a65229150935b26b4514403783ae00da484c21f271d03de48480f694b75e140fa8a1694b3320435c8c8294071d245014a5799661ae46584a4b9496) (ReplayFast.packedGroup 6 0x5c840cd8c0f04d2149431c87b706c616942eb83d90e8e12cc25d93b1234e41dc8d285e917da182e09f8cd88bcb2fb432d8bde8977303c4cf837113e65d643b443d9897621ba1b1c2d3071d09a648d88171802300c5f68bd317d62f145d991a71e323c748f387d30fea17941b693f284cf09ac0da81b90cde5c84134971504ce241cbbf839c84d309ac33782cd2e42303c1ec83630a4a1d3c31c87b70c1609a44a584b3060614f42a9460b92a6303c43785250c725c8430587430bae358c6bb87618cb6350a3a1c86f0a4a18e43db97210975182e6078953126e1d0c2eb860b1ae91d0e3db84bbad2649921b1c95306c6469c78c84bb0bae35d46838d631aee0ccc66987d50fea179442b43d992a619bc16683650e860c0c13496bd071f21b42ed426b871e261c09683d912de14ac31c87bd04d654521c7c97b10de261c1ec890b271225bc29586390b9654541c791f30382283489b80a50ec226ccad3498792de14ac31c85cb181e29f4c70497b90da04b605a89a3025a02844bac65f1ac525beada8d9318a219746ac496d91c6106420d8c669237246c4b3c9670836104c63649679912103c68c4953942629144a6ca1308261064662469588261a52135c26b0739252e3a48a5c92670f2c492c267073912ae1e584ab0739246e60096ef1765091e123848892231fc46c9490b8d6a23d6095850291d32f1420b8bb291c73224600841519c922de3fe96ea86e30dc45fe48a5985e31446278c1d0b9e308a440c8a51102105c99548a599ca33142088c66910332242048d1885f30be424445a59a0e31ec16283331a0e35d466985a50d0b1f541b685428b4b35d4683840d19a503e607f80f91ec1168e1c185d512210ef62d185a484d747ccb1e81a909d60ef41db84470d0a1b5c135484d8f620ed2423d4cf0e990dae08e836b055a06aa40cc81d10321f12419c291076120c60c288e28b371f4c3e887d519a914ee29d81bd0b3647c2414c3cb09d5140e1e5839e87a3140c27e8498879f0f441e7808c904b106c6324817981e1b4ea1889f2861720cc185464b989a192a1dec847079a50743fe83bc85a70b4c95142a385461b4a3f1c2cd00691cce0958b728e5320ec3d698ad2e6d176e05a80a113460ccc68385db1ae91a0e3a192b2819f1c7c34192948147537c0678e610146162a390ca17214d1ac64f4900c8d33420487b81d11f85186669a80bb1915182e68383331aee176e05f8ca881db0444076456b8e7615aa2ddcd190c3234422c7cdd10c3236f22b5c2c50a851566507855903e607a487b4559a12a07b486244a78ed6163a0c3c18712f50f5621a83d487bb37246428d150b9e32d203cc86900f10f6e38e859723a10c3e007803f002a39b40258177024e4e0a03cc86d061e01e43e187bf0ce21ed43fd800d083e10844ba94611ae22ff4670943b027e38ca187c079094e1c743e186390b7610a4326807908fa129c33b86750ff6187c1a4830f0ab20f6c23583dd0a7f25741da43dd8c3e1c7c386856b060a020c155853e87b70f6c1ee80c70ad516ee326843107b201e425386710cee19d430f8349061e1564b338253249609d4041846b0a7d129e30f80792bc219c400684070c1635c46e48db71a2a36a43e987330b7621044e489530bb635c46d486711b6e003c2538d2f0c8e2ff42ae8a39027e06946708e9108525d62348c05100ae161a03cc47d00f115de2bb91168bef1f5466945a58b4a023222bc741315101e64318078885f511c9a58c8080f321b403c431788ae32e2082c02b085d01e640f80790ff65bac2fb946280f31ac4390800d080e01e42148d71284e270c9068bfd1a2a1a6464240798e4211fc411886910160034203860b28c21a443268d710fa6509c4e4895311fe47e45fe8d1516c233841b6813f062e4af403c906520964234150810503021b4a348c00d1ae221a4218874f0d621c84235882308f2188430f800d080e509c4e488ff0e52345467089d106da32d495e82cb04a21a441824729801a2ff2390c869001a3722358c00d1b951a666c191f7189502ce35880b28d2b1cb405f41fd83fa5e12294c72d2e120bc2006c47d001911963ab875518b50f1e1029004865307bc74a400d88f211943dd846b001a213c1e38329076a52c44ae88cd0c990f1e235847908ca0ca43be88290f761c5438e871f104a14a42c7833929a60f1a2fac0b50142349a15dc699057607d44b64037839600da232c695001a11943be884f10de11acb3e89b888cb119432b800c88cb1a54006877d109e21bc23f846b100259f42fa818d10ba61cc2b38465308217dcb318063025e5b6404f8421038117d63be8695001a213c437846b0ffe59f4400847f0e521194115872109fe17d43f184dc8e431c8430447e3805a598c031921f08425e5a394c77d001a213c437880108d621742b389870e43170c323429d85460aa414e925b22a51c3e1bc82788d2b003442786470ff6207c4404691818e0afa273ca2d1cea081c75444579ba2346467295c91b850ca6006884f04630c3c32340f184962e9a068c7c9276d024e0979454801b024c38e92f308d64b6c049800d01a2218445b813881a319cc3be86710dd621bcb3e89b916d1024e049800d25b61df423f846b046221bc425884d085a10ac21195a323da170c3be966313725184096863b26fe5b64c1d84b501a2))) (q (ReplayFast.packedGroup 6 0x12240978a930c9210a40a6809f01c90da63278d5886871fb4488400b8016188a19dd2150886475c06d4321867e4a145474281918a3ad211cce2d1d4107c63fa87f31b150796130884f0405061e3ab943c823b0bc40f28d2e81df03bc65640fd87a61fa2077ccbb0cb6328a005c8630015039e41086cf1f26072c7b640df8f861eec21e40d9a86203647dd400b8892002a022c42f269635b2005c823001500ae685890b1a35002e43687fd084e1af406f804501de08a4015921500164cea015c0e7008a03bc11480e901be043c113816707a61ff42138869029611f41cf881f12a60dc40158647039d03be3fe84270ffa0f4c07383b524261ecc10d867d0b0d039e06f804501de0f4c07340efae9e142408e95a106be269c1b440e790da039c06f804504520c8494c810f10d211f440f87ad0ffa13ac4a9802a81cf1eb406f81b901ce043c10d893b01dd039e40f80df08fa0114ba785970372168441c87fd10d2202c2d88099073e254c90987b30c4a19f42728187221e193437080fd2262462c8d48a4f1445037e41183d301bd039640984b326ba28ec18a86b081bf484c06f85091036109c31240df808a206c436974f10d2079c3d980df0c8e0394b3384bb0f5a204c455851f147a258c11c84b31196109c046867d09ca14142c3887f043659ac38b89c114760d0c96940e58f660114ba7822704520634b1e808d0a0a1eb440980e7152259ac13040df8f66011440d886d0912212c203974f10d200ac06f852b084e023433e88e70b0e24b4ab440df808a5d3c4348489080e21b4425881b0056165c0dc96670b421ecc0f3890701ca6224077818d117603ec04681870c9a443c33788ab2a06037c1378370830f141441c85251e92157a072c0452e9e21a4244840710da212c40d802b0b2e06e42d0883901ca0cec1458f490cdd0396022886d10d25d3c2d089070912101c425881b0056165cb338839043603942929513076253bc21840e5808a1934b90966f096a061c46381e70c9a59ac3378717138224e4455823911920a04444824903e100ae022974f0b421ecc1138229031a58f445d8167011a1414072802b0a56527cbeb80e70bbe239c29a85b70c9a1d4ca4c93a104f609241298371062e166c42189cb1392261412d83c39b1a372c6df8d15196a33843fb807a84b70f0c6858d111a261ae412d43c38b3620b428a83c30f4a0db494e8cdc8a2b35bc6e289d119650fa63d283e906da4edc67343c38cd626a4bd187f31b2500ae07794b9005619bc32685672932602c14940e581ca1174a4c85c9078501160228622887b165c22e404587a601120f2d0bd19c10116224804481b32a1c05d89e2808b0364311886d145601142868858808b188c40d80450d2208fc3d98633042e0ed2022c0450c4502be2758952808b01142cc881b0769011623f86270c46121cabd847f047e065c434881b103e216427f890704ce1eb4275815112a60ed410b81670ade011496f8a7f0c7a41dc4668a50808b5b3c275895305e2270c4e5819702a21cb43d6826710b213fc467864d00c64e842db859b293209ec92d8541015e079405880450ace37e419c86af0a2a20b442a860b111a342c5938d45087a362a0f2c2f1139a23044e5898513921cb442c84ff0f66065c11781e503c209342e888b90c1614566ac8a8f0a29182e32d8d03017e328a2e8c60b0cb617446e2460b9a06350c6a883e9303d09363058d62815f14940578301049a14d2485c65b1a05241e6e58d8d0cb6354a47acd311b8915be8bb919f2332406c8cb87810ade354a14ec5d9053a457c14f917491d336bc0d28d1a91c74a5c21848cd90721c4438c85252ee921f686582012139205e09690cd041a423a406d003040a432a3f5c80310ca112ca6585e48ed316b447c9048824b00ec9ed8124853b0a9c14e4743801e126c4664729a39e52ec41546e3856a0ec2370c03b00723daa369cb8d0745179604480810b6504d67b581351f3d0c66bbe83188b17223c16595be8a7b1ed43dd882a8a771b8c370808c87870a2c01a436ba7624924ad9426b8ffa220a110c31105324e4a096c201040e427a07cc04f0092401a047c08f0f6a1c343dd885101f23c6c26280cf12a6347428140f9811e1c3438a871d0e3e0f0a047c08f10d202d4050826b10d202d40509633025a268c6b1866f0cb600bc6a197d7127e1edc29e84d90e7a052c369408f811e03e445487ad289213140d985370886204c98d954123e2477411089e30e26106c7dd80bb150e1ca4bca886f06d6091a110d54124f2537cbac858a81f314ec04740db91c625b4474408f811e03e42f287ad239a4c6c409841301b603a425991a721e606946c38daf0bd610dc86082212339179607c97d704ce073c50d963d10f9099e2f28c0281f31314beb896e81b71124114408f84ce07140f387ad239a4c6c409856908261d0c2df91a72262060c04788f50391023e047809f014a407407c80db262a08e23a1c267239a204c98d841303360db43ea87430ad6278a3a1c267239a0db4409931b08261eb40e2819b126e176c43684b3058e0fcc97689cf27521cb425dc7eb1b9512ce4068cba87b3027c5334363a3ce4952135cd631aee09a63288d6a84cf09ac133891b04d2140cb1e913706c6149429e863886c750c48d38fbb218217ac0ca8bec84d309ac133891b0cde) (q (ReplayFast.packedGroup 6 0x19bcb908d43005e1b543a641a38856140cb1e86651ef617ac7dc41a190d2268c42780b50142349c458818718f602ec589865b1a8603a43bc90bf0efe1b54051835b0b6213f4a558d6f02a21bcc7c886c11441061e05089370ec1038e43489a3016a028421b959d13b226143d08cd308560f2c28184eb2c7a201c1d88095b09e35ba015c0e31a3600ac04a8d0681c700ac0718dd1012a35d2072c80705220c7a071c0e3142200aa071c44901c600ac07281191626358c32d8d4302c30d7c074851f06b616c41de40e590da00aa071c413071e00aa070c6c1124d00ae224802a80f71f244ca89cb139226144bc86c1135617a4408402b805621ba02cc7df0dae4992022c7d510ad00ae1e987fd00f61fa43fe80450016038c01581a930320c7cb71828b02ce01646c88dd10cb6355c07489290a02265c24b40598ffa00acb71816701c60c7c145828704f6002cc0c86b70fd2011402c8dcb1b1a34546df865b136e354c4c0893701d214dc494891310f632149648501064e17340cd845e80b31ff4015831f04f6002cc0c86b7008a1cb402c8d931b8a1fdc3aa869d130221ec42240598ffa00acb71816707ae038c18f828b050e09ec00598190d6e06a43f4804509d612d4b1e847d0f261b9404680e101ca01643bc892906721c8c24b40e59b16358c4db955f284d016602c87d30ec101664ca89cb0cb626144db8d508057038c022802b1b1a372468a8ce11b7e0db46b8981f13924fe2015c7e9001600ac6c88dd11a3233946e1882f03e20db4335805924ca1f1c3ef86df1aea36ec13d85b90d7249144db40599ba2196c6ab893701d210c42d8835b00b21b940724059989a1bbc293850b0b0d00ae0158d931a36339c6e2836d13be2724c0f8d768057016435b802b01df1f4c2fb402b8e5a26544e589c9130a262c1d3894f067e164428f802b01de362c6a2856d135503be32d80ee81cb15c4046823f048d01663ab81f10fd2002c93295150f8e1f7c36f956907ae265492d827b050e0a2c0b389cb130a039404681610f5a02bc337860d0c9a01641e884af0a1e12fc3518d8b0cb635420b0c0e9108e132449440ef9a86333cc2d8d5081cb08fc1ae80e1048e565c218836f126e031c3d6864d0cdd038e3fe80450016038cc0c831f2dc6305c124963d04a5038e022800b07860c5c39680e31b26346c65d8ce71b8a0b1c3ea866b0fee0fd442b819b11d216dc05740e3878607c40c380e324ca1f1c3ef86df132a09ec4e589c9130a096c0728d0b0b72341a072c72d0a2a02fc94e8cb081c71fa43fe86b701c61b9437383b502c202340728d0b198a344c4ef89e10cb6272c2c88d03130a2414b9640e583e21cb405f8cad1966325c630866b0faa215c4e585ef23b1038e0f8872d0b3626549db89cb139226144c583a701c6344464e92cb1a25038e0f880bf195a32c46598c97135617bc18540af80c618ea022c3d30fd2038c0228833299e452c0b086db0dba149c11f845e808b01146c68d911b26342c34a8cac808b0f4c3fc804500f7101c057404580160f4c21e87e900f6039435b86db0dba0f7402280ef0ee20e2a072c07b01c6002c1e987e93032545421886df07ae018c04782890c7608fc3d6808d09a2177a03dc00b07a610f43fc84b50a32039435b807b1a362b2c5638d191a22327468385bb198a061c39686cd0b363a942dc84a5027e2784947829f05de0d1432d84ba80f714143ad84b10346068403d8b7516f237446de8d770b1e339c396859b1d4a16e494784a1094a04fc14f8255068a21cc177860f110901ee3ad87f5112201ec3ce8ce50e5a0fa2072c0e300160f4c3f495150dbe55a41eb8063051e0a24b1e81670c761eb42ef853709a2135431f808d0aa6045cb5885cd01c9038e1e980e3299e1b6c21340e381c636446c98d0b195a27446b140e381c6259c00583d3087a1fa41f88771083a1adc36d86dd07160f761ee8dca871701146548cb919621b3464f838b07ae0232022c75b008a34646888c6d0fa23242022c72b008a374464487f5086e0d0454640458eb61cac4b38045017e272c5479516883b066c3fc800b0bbe606424987290862169460786470bad0fc64b3819b01de241c21786b7005610742fd899b122621ec1f883271ba110be48389670336002c93298190f8e5b3c01582c707e9038e1e987f9096a254c3fc83d3096a002c0cd843d0fd210bc2b48519099a1adcb2d85df09260a3c14484d109aa038c6d78d0d195e29e466d45199b96345465a8a7919c113362668c9d0a0b32a465c8cb1192e32ec3e985b90e5a19a43fa8856899b1d6c2588acb158e34646888d070b763314396859b0a3216e425289e1027e3a9494782ef053e0d1425dc60f2ec912c62588dd114f2339225ac42909d512c6163872d017e36f43e88ea507ea094423a4493acb6177c14784d50c1910be07789070f5a066c00583d3087a1fa40da81b9085e1b6ca8a86df051e183433784cd0c9a12bc450443d8ff21f7ca95442f85be10bc35b802b083b5b3c16384930e5a02fc5bc8dbd1ab235dc2c787d109623a94250928f0a86147414f841c885f0f4c3f4800b24ca60643e386df07ae0a3c144925b011a154c337864d0e9e031c18282c100565b3c1fac72d017e0fd42a144278fd220cc14881611145038e3178c770fd21dc4213808d0aa608fc36580e30716) (ReplayFast.packedGroup 6 0x19e41a809f019a09941ab80670ef62014b6193cd03910c6e81481d71ef5088e0b68222862f22fc82a838120cd0c5618a9010861757540a894612b8a5f6a178c2b704e50bbe46980b485db13d444542d99fb2072c7f9415f82a2053ca30815e851313f42d942878c024d7c30185012a29059e005886302da200414381670b8651bcc264287890a61320b3c46302da49cc11387ff128a611c400906302ce5d6c95a42699d3e4052033c11500ce53e20ddc1d120ed01660dd805884cf0d04294425b8826209208ec255023a332212ac4150816106463741678392059c1da424d80a2015c2534215a23643940e68faa83e3089c8f581e4836f1b044cc85fa836700cc26f41a38ee60ce20cac8e50f99061e398834105860bb20b0c215042255a208ec40b081e31a2071c27b29c503661828430815f16dc320407b9396262c4c287f30d3615b44a7400b801652d400f807b00162fb45ef97f30c9e2fca03dc00b10ca007c015801f00f62fb40058bfd18021cb45fd8bdf0eb22f4c5028a0110c602d43e489010d824e944c08983130a184c308887b133a26ecb6887850f0635f4bf1407b8016118c3ff800a808702d40508ca8803f007c430800a803f007c432800a803f010c05a80a1001601ecbf9801e80f7002c02180b50142341c6b88d631aea104c3e48995139626144c5807b003f52d400f407b816a1fc405083331ae225946b787550d82240434d87831a8612fc2c8852b2299010e431800a803f358c6b5864f1a85002e00f800b005721a426c400b803e204c015869f001500ae00f8bd300562ecc6008c030086173c5de40438086007c503816104cd010e00f8813003e00ac5d98bd31802300c5fe85cf177a246c13388390016007c0d48c0118062fb43fa90bf0efe199c27e8bfb092e01ec3fe80b48057007c05c801f17a600ac00f8bfd18062fb43fa84373142275443d801f180249b45f5400b803e204c00f800b01722ff2005c01f1802010c005833b18062fb43fa825a8017007c05c801f0086281c0058371089a099c40980af2e8242fc36a84d90b925a44b6640b990da1362021c01f17da010c0dd837317e5010e0cd801f18022f143ea8bd3129a0db4021856b1765010e00f8c01178a2f4c4a68043005700ac5de406f8b2e48ba021cc0314f22fb2015c93704cd007e00f876500560364ac7802b003e364c03780e301b202e40c381b70366066c05c8daf1ba2322c20d873b0a662dec0f38dcb05e20da432789cb1386148419088e511de262c4b080430e0e1bfc17687870f0a02dc2c884f70b2a1adc96489470bc232ec44c8dbd11ea59d43628771063602d413d976a81b3007c071806f1b2600ac67380b91b5e17043278d59023a26c406c411d9b5e3744645873b2752270c4b0864f1ab217040cd80430e0e036606c811d1b9503662908dd119161cec9d489cb11ca106c190974526d602c46de87470c8e35dc2b2849b276502e65bd84430b4101be00f8a11003e1d9400f802b1b2601bc6d786492a82110c6e88c8b0836186469a8dcb0e5e21141b489cb0642250447282ed2f565fd4161847d0b22147c65d406f8eca06ec6e58d351ba2254419d8d59242e322c948894113960bc200fc01f01b201bc433811904d2358a037c0d90172007c037802b030f110c9e2818681b300ac34f806e8173007c435802b00de1a7c221841f278a475c324931b0eda106c06c40598d1602e422c8db505b20162037c01f10d600ac00f826d01c601bc0c3c7ad023b191cb9b406f8056007c136806f06be4a143d6406f8056007c13680e313c6192406d800b03ce01bc6c88d871a5232b40ca873b28ca1d8c16189cb0d2e62ec703406f93c6036c32483970f5a194454384b30e7651943b58b3b167e02ec16189cb01463f2c7dd88e510da11e423f82ed016a3ecc7cc86110751007e00f806f030e358a037c06f003e21a408c826880b314c4297805880df00ac00f81bb289501660648034803f00ac005801f00de2ca46b18119023a191c2218058823b00ac34f801e80df007c015806f0ca21a7c6d4406f8056007c34f931b0056007c212869f04aa002c015801f0fea1a7c32382f11386472c32892891ad62d04219811900b3107c8f983ff29e2023a00fc02b001601bc6c68d911ac6336412680ef0e5a046420c811d18fa016412d87ad0c8e12f49d9849b003e32b405c81a3250a053c69497710695007e4ef89cb13162394b2a80d50bf63624128801e80b336346c889df139223fc3d281f1071a016412e8d88823b01bc6c88cd90832093401592170c8e4854210959880df00ac1ef88af005609b4221811d0056038c136864700de4c6c39686511ad62d0466d8c7f195e1eb408c85b92766595429083d70936160ca48426d88aa068212dc75701de1cb49db84330341095620d865118fd068e39687570f5a16fc3b683630a424a144e592c9067e5dea08ec02b23ba00ac13687ac80df036c3b686511b5a36a466d8caf1a5601bc08e41a1837655ec2d040e3aa8200ae01580e31a36341c0c3c8690231038e071802b10d2268c08c8d631ad621a432889a281c700ac43580e282c311240b040e3805621a405a80a108920d0c4d188b101c632a40c3864304a9061e0158869016a02844d18d6311620d0c22480e31952061c63d840f0016349c05d81a3034209566b18b130cb6))))) (q (q (q (ReplayFast.packedGroup 6 0xfcbb28f4128ee0d7a1eec04d0096396a11cc2391c5a39cc0e98e308643248c1908def03aa39ca1cbc3971d6907467488e0903a2393a1edc07700e216d21ecc12f0d690f5e05a80a112410f46012807302950f3e1da839d0762201cadc43c39fa607747aa43bd881e106c61943a987960e721d3c7cf19010e5e54d8e90871f0e3c74e81771cad0e3e0ba81811cbd0e3692583b287174a2c4bb85d922e90e26b1e84ac870b1c6c39187130e650e06277962486e310546154363801a536a1add6271bde3a840ee8e30868b571c75a433b8832106c60c4339876239fc149431580421e047e243118a9e151408b42d985b2400a063c0c70c990bfe0c48286807b0e1401e42f78832104c61242f5944a312a176c12b0d690b4e0068a2a855f48f426e428f888e3b52144cd970602162c0758a0301510a1e0b7802f2a750a16b3188f684d3162cac34255a3d623520b4c16904d108ae8398fb703ae44b2108cf89206e075c86841cb83960bda0d8c57d0ef506668309173070a455a033c2ed0016019c40481990b865aac93891ed03625c8447084ff09ba19bc14792b508de0f920ccc00b0b3a002c4a2880902da019c10e82852e9e089c115927320c6095491892b50ae60664157860909fe24c4108428588de087211ec6ab182d084623c848513e506ee3fd815e8373462c87581d51f6506d62358a1a82d30c4418a40678716019a0b1d17122ee0c4c80d406f82fa0a1a033c06710d6002c037823080ff11ac471406f80ce21ac326823d037618dc0da800b00ce1d0403787890f1e15843a18ccd02c60b3425189a508d65d3c03f927082c708f4033806f0f1e1d0c3a081bb0c6e1584005826d10da21ac2188169089a4b3416984892e9e12dc30682ff02c6123c30041698376019c435826d023a21b40b385da80df019c3a0800b037608f431b845705120bd403384570e82002c0dc886d0ac2169c03791952e360a140b4406f8b52115c235974f00de0842144c06708ae1d0400581bb047a18dc14482f58a961e5c3b3925d24e10a26033886b04da10c408e874102ce15842d385a905121134244974f079d0a26136886d10d6176a142c5b10c5908f6033886b0c9a06ec31b800b00ce21b411e833902d206ea11ec067001609b441c886b08d610c4ba780c705ea01bc1ed8683042305b4c4441bb80ce05e64358646822f20ecc3040cb8b5a05e2059c1d72055019e033800b03764bcc38881b102ce0a24108823d047e121423f80b310de2144065961b194902ce97987192e4247b42e187fb0692045c304866f136a187c19d8495050a02ca144c067001606ec979871d03620a2443496ab2b020d744f9966311990a26033800b03764bcc38e85c31072059c43796ab103e47f20ddc38b03750a1e0bb902883770bb4144886903760a1c033800b06731a4c17fd61d24e10a26143816710de06ec4138692850f019c0058167109e21bc03c96aa845313e4279914084471c7446641bb80ce05a6b55800a822f1fec30080cb050e015c19c882a80cf0e2c03340cb8f621edc30140c59f7606ec879406780ce002c06281690196088c50d9461022e47ac30082890449088e8f5846b044d032e0b4806702ce002c0e7826101960314033816902ce002c1118261039e537c17f8117051211e4216886f0ff625f42ff87c32a2a29cc2c6422380ce05a40e7800b08d6088a0b4cc0f0016059c033835d018a27ccbac83450892045cbac93cd2f7608a40b485c707190d163d887fb0e7a21ba062c0c505db120c10e40c580ce03141ae89f3143648c4349421fa27a07347e1421d8712002a07dc0b501422c3458882ec818b002c033835d018a073caea8388819701e449e886e818b019c00585e303ce03141ae8869071e032c41188270912110c10e821f2f760d8c46380fb02425a5c1b840cb801603143fd837306b5031604f806702ce002c437835d2b3e0e044a280c520c60d1439e966327de591c065950729990e3e91883d9088612221c0c06702ce21bc1ae800b071e1cf44a287b106a20e021c7c06702ce21bc1ae800b28625b643a58071128a21443d8838086e325248604363a26222ac663435da5b6002a0f8c1110511019e0058067090611c4941406780ce0e3c1c5835d089207c21aec3730716093c005906306ba11bcba7816d101249cc2b9946e84ab5d3c0b6880904a9019e1c5800b06c611c495d838f10920d8c005838b08e2059c427806704520274a6f883504ca5d3c831857323f9019eba7811511520ffc200809f221e17b401a84a900cd0d8e1c78849106a0e2c005894506ba11bc11494df02da099411397bb10125b0a1aec38b071e213c3494345813e598c90f417991f21da40bc9024845308ac11481692f75096e12d835d238213cc8d941cb83963dc40e690388397075c0e58f8a84b713d41b142599eb23f5c0eb90008413096443b837080ff279c3a7807f041223742b04255a4e60d1208ec11d04aa096a1c7c24f02ce21ba18dc31b21390e3614486088717167400542898afe0a221c0c09f06890dce4a2800a86e30da4892436f9ffe1e04807436982fa060482443279ebe0c9c805436389de13dc8db435fad92609427891b486bb13c427c91b486b7027c0e48025068b418c2bc816903910d0e339852c8677188430f808c86731b6c526432783ae3f72190c9231d41) (q (ReplayFast.packedGroup 6 0x52c01492130f665ae432b86630e85050e23e809b104601e40a187b30289050e04d814300f2213c28483d30e3e1c34129886d29b20c1403f843111fa05461f2864681bb05ec06e4145801e126c3dd87c30f7e19c433b87b5190e25ca0a1c86302c2026c03c8139057223f42cb8a8b2b6903760c08e3a818f208c04dc0c701360f4c29e8013001e126c38e870d226e0f4404395ab07da158417d40c787a614f400980c7073e579c9338bc4818f026c1e9853d0d6e004c06e847d018d0376203853d0d6e004c007849b0e1a19cc0f6859107da15342858083057a098cbac8bfb17fa2f14132875513c23002063c143001e00fc338884f05362fe45028beb04a2031c252815100024c9a04dc01307a614f406e828107da0ac415b854d0136003c24d870d0106142c131808708f60f4c29e828107da0adc06e80131016003c7a58f071d9a393c2ea814481370b7c7838e9103a23b3476f963d0136393a140c0dd03db004c007849b0641037606e816103da0f4c29e83ed056e0e7415891eb294d09d61ce91eb06ed07b613a871f02c2100c06e83d3028614f4338867705320c2c1fe839d10d211c44408ea11d020a040f68f0c86170f4c06e816104ea0a6429e86b7002619c4132830904a20a6e5fc8ea518010a663da87bb0a7a1e443df86710cee51ac1ce830a84ff0a6c14c8ee284eb0584127c3d3002619c43398bf917f621a42448863180210cc476813882c3213c08ac7c300c503761e981430a7a004c007849b0e3e19c43868673049e0e7caf3926701ba0fb42a6812902c20a5432583030a660d545d88bc7178627b460a84a50186342206ec0dd07a60e7c405811510d209d208ac3d30a7a1e4419f839f2bce499c35b82650ce219cc66e8cdf19a6338467287d71afd037608a83d30a7a0e7caf392670212054455080dc84eb1c7c201888104e9093e1e9853d0e3e1c34427824f07da04a40b082b7060a0f4c29e82bd0e3e01fa127c84f001e126c38e870d249a0f4c29e86710cee11f4127801307a60d54000811502a209fa1aac253018e574213fc3d30286004c007803f04fe2814993434d9d2e33bc6498c80868b0c245d9891b17a10c862ae82fa856b003c24d87bb0f861efc3da82b5072225ca187c00f0ce237ec76087dd1e410bf60008e9b020237ba13fc013101609fc00742fb801e19c4c6b8bea85eb003c24d870d0cee0ad43c6410980023abc0848e9a8503003c24d8ea118e237ecb018e8084ff3acc718895b1ce509d60078ea11e2e38fcb0b8e8081bb0374009880b001e00fc969932712be3acc063861c84670e944a1415187d22dac14f8ebe82870fc45318eb2822b003c27784f11e8103761b08cec818f003c24d8cfa8027004c41380dd022a031c23987bb09d5045600980c7090e209c03393eb08e608cca4c40dd88fe031e00980dd022a0bd408a80dd018e004c1fa966705010376063811506b608e406e8f1b1d6a076472741158026031c2848079021718940c687bb11a9031e009810b022a01e4b3382810026045403c810b2cce0c840c981510c3e09fc007849b0e1a19dc413839d0286020c3c68265018d04560858013022a09d417ad667064109d6009810b022a003c24d871d0e1a158432b9667072d0456085827f00261eec3e187b52cce117408a882704ea0a061ac8eb484eb003c24d870d0cee518432387b3073a09943c641158f6a1f0c3dd80130216599c22e8a8b001e126c15c855d022a59ac3d689fd04490456009810b2cce1ed43e187bb08ba0ae4007849b0aba1c3438a827f022a1e5c545972b29520aec13a41158326045417d847a8217004c085806705ea042c009800f09361c7438687b505020d6c1a28561104e213c324930d01bd0a060858067002619c433b828100262a2c3dd87c30f6a117443187ac85eb01e48f94281813e209c1cf8a6b04a5042e007849b04fe247c009880b007e1eec3e1871f0e1a19cc33a828100f2238430f862106b608e44ae80150c1213744b88ed50216537c4988355052a490cb3483dd056a0e3c9318d3e8503004c54595b510c604e213fc823002509d617a8f44849f0bf41fe41e990da572a0e8c015001e19cc33a8f4b1d6a3a447668f071cda13c415094c7024e07a4459830f2bbe178cb488f3c80270f4c29e89ff002505862a886308027004c0e8827f0a7a058412741d184ea004c007849b0f761c743e1870d0f6a117413f853d049e019c15e83ed0ac219140e8427f890a004a13ac0130ce219dc242853d049e019c15e825304ea0e7a127c6710ce64b1c9f588948027003c3dd87c3049e004c1a28f4b12ba180c7278e6d0baa17ac6b1401380260d6c3dd87b5049e09fc4278647279e1c7c3868673025248843c783ed2b960af415b83e501b109fe009800f09361c74386856104fd004e127880b0f761f0c3df86730cea1ed41fa895d0c06032c00f80172d22138c24b882b0ad225c404287091daa537cb35853305020ffca65832d00260d7a140c7150e1a256200bc7c30f762574301800f09361c5438e86711a82161433f94a91b122ca46b18d4509420d3444b81211c4a388c70780171c4d093e3dd87c30f6a1174127828087ff1c7c47d95b108f2120cb3443f58c36099412f427585fa09d21f8c18503063a721f4cb6b1dc50f9638e86770cea06fc2d7435f87ba0054007849b123e) (ReplayFast.packedGroup 6 0x22034c84f0013001c3da8069031e00240f69322801300240b04069800e01fc03483950912112c00380690cee1c34004871f00fe0c1c33882792496022c323871f0e1a0c1c38a871d0f861ed406f8641078a0cdc48d88a51d4207e470e408b8e3e19c433b8405080501a603f806900121c7c38683070ce21f8418791f1123501fe03480070f761f0c3da817908d6219403f8399028a47ac0af80870292117411384c480ff001c386806902f221942358009001e126c38f8671060a268403f841f0c8e1c743e1871f0f6a037c32083c525ee22940fc81fb1c3d01fe3dd8255000d01a60048068809f001c38e87c30295002600387c32b56018a003c007090e001c3388009009e099403f808b02361f8418780d904ca046c1d1848524ce319a045c1e9009d01fe386826500261c54338867704be5b6c242839f04f2499c0f487970b123be47908ecf1ca63a5417181d300fd013e00480070e3e19c4386804f060e022c08d87e1061e036408d83a30e3e01fc08e847323c9022e0278069802600440b0404f800e004c3dd87150e1a0fd4027879713f621ba027c007022600243e1871f090a0e7caf3966900c5002623f8007800e013c034800906b6022c1328b8d0da6120c93380130ce219cc5e38bc9179a2ec404d86bb0501022e027800906b6001c03480130ce219cc0458dd5073e499c1848bc717922f345d88bcf01361aec1318ea48117120c00340698026003c24d87bb0e2a1c743e18673198604a465587430a0202d40508d6f0bea17fc2c28c731ac613046a1404f800e19c433b946b0012093c1d18013001e126c339804f019a097c11c8dc70906499c5e38bc9179a27b435d80dc809f001c1328365002f004c3dd871527be21ba004c47d000f003c01f871f0ce21c34092804f002e0c1c1ad82fd023606ac3f0830f01b2320400484f300d2074433d877d1be238cc1a9817b11e6001caf6400981b2003c7678e531c1651a414f800902f621d4252849c80ff19c464080130ce62ec45dc8bb50d7651a200bc7b50f761f0c0928671001e126c3df804f00fe0e7c06189730116046c132925b00261c5438686730cea0fd43cb886f09120fe42288ed512e2137406393ef002d031e092804f0186046c13281148187049403f804f073e06ac933871f0e1a0c0c009871504be1e5c2c48ef91e423b3c72982e303b22eca03fc04f024a1eec38a870d00fe046cad8826507ea1e5c47d846f10b901fe027812500261c5438f870d060606ac1d1825f00021e5c03f8239180e3c847298e95065251a4682407f92ba027c061404f824a1eec03f82b508d6013a03fc84f0e1a1c5409281790f2e0fd438f830508f2094c063815100fd05e600987bb0e2a279443741258026004433986710dd604943a1886b0c99049600980110f761f0c33886730cee04941fe82b704ca1bc428685010bfe018c0058016824b049414c80130ce619c437587bb0f861c7c3da966908ba05e2092c84f0026004409281608533004c5ea412588f211ac42787bb0f8614fc03140dd9e423ae47858ecf1ca63a5400080dd05420492140cecf04c70ba4705424f80263732119c70d0e2a1e5c009800f180e3be47a38f4d0ac6060c502892e83d3004c4df41d1802619c43398c811b3a274c64641ab8e3e1c34181800f093619c41a64197802608b4956411b8ce219dc08d8278818f1c7c38680c6829744dc320408d802619c43398ceb0119046e17a839e82171d0c009800f093619c43398c7101363c844f78d3881871eec38a87c30e3e1efc38687b52b620c0c4e394df010608cc23783b8811b004c33886731af5013e0a282ab0765004e0278827261a004a027c013009e12140f4853c8027013c00981970356046c284808d2646030c15586de8187013c00984871046030c08581088027042c061870d009e06ac08d80131016003c24d871f1e963c6c2428f070a7a0fb42a681290a160adc04382631dea0c0c23d85a31c9d042e027814b032e06ac08d8509011a0744061871f0ce219dc243886d126a536450f824f055609e4085839e849f030c0d5804f0296142443694d9090e21a40cb9323019e004c1a241d1890a013a0d5c0c303a2013c41387bb08e606ac27594608357030c0e8804f08e6209c0d541ed81be191a0d5c39f002619c433b8bc524ce09dc92d81aa83a307b40a5c86907a614f4436864718ba013cad482410f6a037a0a1c5bf13c610243d540c388fe013e1e9930d009d026e0078ec10cf63c82027c14307a6013c127839d0136052c0c982b30a0e19c433b946b03a2208c0099137001e126c48f871d0e1a159475a8f4f1e0e3d147048e9103020aa429c89f90185093e0a591eb049d074604d814b07a6050c02781d0849f050c1e9837683a3064c338867728c20e74a3582b3171a141c13281618e8619320a5c86907a6050c6ea804f24ce094c19f801310da218c09c86710ce62f1c5e48bcf2ba62f2c3ae8bd88287013c127410b8a12064c31295bd2c01042638f870d0606003c24d86711e363bd47a78ecd16c625aa06cc2e305ce37c2027c47d013601e402785090215031e12980d8809f031c007849b123e04240a186730cea026c03c90f5101600fc33886771d6a3cf477a8b691e9e013c15388271e0e060496982a32bda243476682df0e1e0f220a1c09b00f2050c04d94610326))) (q (ReplayFast.packedGroup 6 0x106c05a87ed01a106de13281b710d6193415341b784ca35c432f8d6323da1d143268d6f0fe603bc654886903561f9405a81b718f506ae04a924681df03bc2308d7717d6019c61d81ab04cb19846a141ab81de06ac5f582650c9a0a8c0338c3b08c235dc153d1ed12e9099615181ab1aea03bc5f58067187611846bb8cd3012a341c16a82651ae212e44e589c3266e472c157843306464f346b78c7b0f1619846b68d430e8e060a151cbeb01de019c61d84611aee087632c8d6a835702546838423012a477468340ef812a4fec683409581de025466983cb043903be04a8cd3187606ac6bb865f0cb203ba0d5c803187606ac6b8809519a6118465484350896218c3ff86ed063e02d46b7827b0a261b0423a88eb18f506ae9298853218620f41ef833317d6104c43680b50bb61f2442089c9138625e48e580b50fda0aa42238c3b2e5e10e43f740ef9ac606bc6b5409586f202541538c3a812b02546ba886110d221ac6bb80b51ae210e4ace89d512264f845f54095812a0ccca8889c3239603bc6bb8439055d03be199951113864834c7b8ca9081a025443288631ae203bc63d82a317d503be22781ab1a4e0accab08d42812b0db41bc83331ad6069c15a8d7501de1034a8898f70a8619644e58ca9058a35dc4c2886318f6219405a83f918ee02546b842b59ad6218432c8d76856702d42c98759066610344f098f70d8232a46b7844f0ffd0abe95786611ade350c3a2897485531364070c1370015010e05a80a11a86272c4c280b5014210fc1a380671876010c3308dda808702d405080430ffe358c4808d6e808702d405088611aea111458988012cfa1cd46a182ef0eb2550463d84170ffe503c6b7804306820382153c06717d509bec29846110061dbc13742a386da0b146f1429f8712140a14dc3cb079d0a661ce8249079d026e16887e2808f282c02340178136005a140c6bf076d09fe29b8491006909e60d387d306da1034420806513861c1ca0942678eb6099a0d2d331066208e2096c12d07c1067e0cf81a518650006000831084eb00041c241178002045a135c00104d5099600092a284c7000440c425f80022dca12ac0012ce1093e0008882817b000405e423980020caa119c00110bd08b60008548845700042a341f380025a620f6c001098503b600080ec835f00040d74099800202620f4c0012551076e0008db483b30004b8c41d1800261aa0d5c00130c9065e00085d2830b0004a6a4183800233fa0bfc0012d4905ee000848c82f300042bd41618002592a0afc0012d85055600094f282a300048a7414b8002551a0a3c00129fd051600095088153000405441438002497a09ec0010e4d04e600087c481c7270c8e589cb130a548c95789b70866038a09bcd8300cd00ce0198371183d00ce033833a805b00b4019852f0a6904b6106831a813b02741f04129825e4eb4aad816e824b067c5fa8d0e8237106c2098c1a822b20245ae410b83f20b62067c22b019e27c2084c2a7272503ee295981081bf0f84525847d0629037626b85c481b309ecc1140cf8f02291a066c87d03de07d484840c78c2e11ac33c4017802e205c0fa909281871ffc37e967d117902760fd820f0786400a04dc1fb102d0236046820703f6083c7f7408d811a0f1c866408d83de07e47fa408b80020eb203fc0011a6501a60009556809f000431a9546807f10343424019b0b20daa007c175001d00263de8008802f07bc09640158f7a0df2009c18506d100462148932801f07cc0aa40098b9616aa003c73b0279000602780071e960004007803f09361c74338870d00d228e467c80111e9e0024a78960d028e58f423d8379002a39b4214804b1062120408483951e0d00260038f4f001e126c51c855d0a663d2c000871d0e1a19cc33a8e4f001217540bf88db055e3cf43ca801700321a0404e98f48023003c24d80070aba004c008406980d2001c7a780130ce619c41eb4069800e00043dd829900d2393c0a98d1d2c1901a600380691c12004c007807f0a7200447a2407f800e3d2c00785d51a4d01a600986730ce21bac3be800f000e3d2c2788001007e5174b3585dd05be0d9471480191c9e3bd4024817f25ea0a942428f0680030004027c0130ce619c400393ef009e0f5c7a7404f8026302a00bc007001e02341df8795054e3bd2000c0130ce619c41eb8001000e3d3a000c0070026003c24d800100221572000c0130022004c00385f50ce619c433a8eb51e963d140008183002e5a4428092cf0bc632acb2f8edf04fe03ea00bc013016a0284003800f0ce235b424f8eb51e96060c44d8f3c8013004c33986710dd6001c0078f4b1e9e393c2ea808c800f001c009805700a61eec3e188e10c5619fc59440078012005c1328b8d009e001c13a84830011005e004801709060d9a027c47d00131eec338800904ca022c2428473071a0024034808b000e030c4308139031e4c8c067848504ca04dc03f804f0f7619c43f0839d01360c3a061c00904ca022c3dd8671090a11cc1c680690e3e022c004870d04ca001c0c7807f026e1c543cb847323ca218409c8485009e1eec085839d0137057c0a1408b801221ac004884f04ca022c12f807f002608b477c8eb91c161c0c790408b811601fc00380130e2a1c343cb822d1d7201a47908233032e076cad58e0a811726bc003407f83d2) (q (ReplayFast.packedGroup 6 0x6ee50381b7806e007a0cac02501a6008c28b40d381a601cc03884490481053650380232bfe0532069c3d108d6281c10181cf0aa258ba01bc03700ae014c0698601004e03bc594865f16f500de02b805301a618040f3807300e20094011805104820aec0e08183006d034e069807300ee18b41a48624806f079c01b40d383ce01cc03880250046014402981c304820aea01bc0d3032a2c1a013c037004e11a423b87e8804f00dc2398073140e01c401b81bb00a609040338027053500de0118025006e06dc0e1807100e601d403b801b08865d3a0dbc1b701ae007c50341198232010a0dbc1b7006e014402981fd0c6e09343308afa836f21945bd41958cba2ce204bc1f5200900de0288053044a00dc94c8097006e014402983f703d6001a04bd449006f014402982bb10ca00dc039807100ea01dc5218a1d032a025c50c4195940e2744513401f803e001a05dc07300ae014c03b80ba829b0f440f240d780e6015c0298077069202ee3168600806f21ac4328a0700a200dc4ab802700a602ec0338443083e0a6a05dcb9d006e01540298a41087e0ee4404865f166900de01b8869140e219405d8a41036e019a05dcb9d0cbe196459a8349169900de0e88a0700aa0094011805100ea01dc4358ad9172a2a2401b8a6906ca02ec0e08a41033a21940ca8b8901ae2acc85d8b850de21aec53890e681af2e545ce87ed0f42281a05dc86b006e29a40e88a07004e014c033844908520a6a01bc86b029a00dc22483cb0fd100de0e88a89029a281c038802305be487c56c840f058e00940288053038229040ce84350486245c47288ef01762bac4788b0301ae0c747f98f531fea0b942348ff11fde0e6401b8fd08177281c038802305be487c02a805101765e3c7a983131f050536503807100460b7c90f8073004a053421880670382090410141d1888e06ea064c45b01921f6c0e841bb80aa01441ba41b780aa014c3fe83cd076d065602b80550ece51fa0c1c44510064c620a9c73b017e2ef208bc5c310721fec39c40e58a42039208ac74f059a04f2077c05100ae1a4448183da81cb1d3c09e40e38836099a057c1f91fb1028e1038201216d02563bc936e80cb04340a94031822e097a003c00718462e9c1468c4f014630bc20982a90e5a02fc0774007851a313c0518c2f05521cb44168a3700ca3074162846118a21d5c0038433012a309c1b687d523ce00fc4e589c91386066c329898b0062312433587f32e0226a428880ae806300b41488031002a527cb50409585520a34627846118a2019460e80a3185e1d5c0038433012a0394624409585520a34627846118a21d5c0328c1d174e028c6178413079606a4003843303561ff4a898095187a194462088390286010cbab80e3288d02563fe946501c601e4275406588c20a34032842906ae0aa43be8447048e140c2de8153021a5bda032c447051a313c61387d5014630bc1b68ba708260aa4396882d032a01942308c77012a3144624819b0cd61fcc37b84b9008a0fac4e185b71b3e5c0204ac28d189e028c617836d05962e9c154872d08c231dc6288c4908ca19ac3f984b9008a16dc08a80b507a6025435b86b9188e1f7c3a481b7030656d204ac9cb130a0aa41468c4f174e028c61784130e5a01eca118c390b221de42958094822b2e9c1468c4f055212e44e5898513921f540518c2f06da20b4360811480cb0a346278c270faa2e9c0518c2f08260aa43968c410ca621044e1920d0a361c1c0328042832b2e9c1468c4f014630bc20981951072148c3298e82832b0a341ab82a90efa28dc2308c77048e4b1c9f58265028e5a6cb1b892b031225bc9af886e8147550405180ef98a202de43181aa81470a346278ba7183a106c15480a1016a028c61180ef184e12e405b89cb032a30d2077d6f32c7a22da05bc2a906820b0c5d3841b0faa12e4b2a80ef1396311c128898b0fbe1d1c9f485fa8147028405a82a9051a313c5d38c1d083620ec51b82d508824fec61384b91396273499b88c101460abc61c86550cb6310461e85250cf206fc2e187fb0376010c0cd813f03be078c05b825d0ee631243c58739188d09766138ba7027e30741548a35146204f4ba487472b0e311c3d7825d0e6e1b2423c90510d8e4c92157c2d510760aa43bc8521027a1d1c623878b055d028e5d382a9051a313c9fd8c270972272c4a080a1016a214c60e8a37186a4a4461c87790146010c326834b0376303c06384c4855f0c8c62442a9835621b4625428d90d206aa0b5d2c5068504564bc85e7022a30f2018c80925ca0a443b9828d05ae00c40b59438854f002c5d342a389ea539a11ec5eb02b506ce280823d0d5606ca132c301059227d42c5421d835e019a0dbc07921c106ae05a80a18142010a077c73b270a594c17540d18352181406840d580a64d92068c41f23e102569d589aa808703446bb8861008606ac63d404381a235dc04a8d0700864adc6b8404381de32a41a08d7517d6106c0db8cd3012a341c0688d77088a0b0c25c9655139635b4472898b2f1e03542fd8d2704a21adc3a3868f0dd21ec4a658042836f025492b40d181a230ec04a83731a0d03465f5821d036e35d404a8d0701a235c40778ca908760abc4ea887b09720d1c66941b7836e025419e8d0681a30254683954110d635d40778ca908761d8c1998c7b10da) (ReplayFast.packedGroup 6 0xc03380b9031e01b474981a9028a0342001c0b900ca000a002c48521d5000e03680b92c7a42547c690d5143601ec1bc83990726436c875807d0006001410a82e5001e43dc196933121fa0a8407f8175009600e4749962509ea43fc0628098800b0c94934400380fa01b405c8a1b00f60e4c875839921b60a841bc90d51d2658f484a8f8d000643f400290ff01320314872810f055a0c9440395f4818b0a8407f8175009600e41729625001e13a427b90f721f6440419685f90365000e03e806d0172286c03d839321d60e6486d82a12c7a42542bf90fb0be204442b48f8d21aa03fc0ba8005000643fc2768193024e440203ec06d0172286c03d839321d60e6486d83791f1a4354749963d212a05d402590dd00fa43fc04c80c5019243f42bf8a6f21f617c40ad963b1169032607684e509d213bc87d90f90bf2123cb3080c881db0a8407f80392c49031612290950542435407f8175009603b487e80c509d213bc87d90f90bf24ec2076ce930a1203b203ed09521ba0a847c690d501fe05d40258039000a03c487e9331061a0a5c46c887909ca01f2078c245054213d4062c14b07c60c3493490e4800b3e3486a80ff212a05d402580390ad2001487d857f21fa29bc062823c80fb3a4c076407b8172053c05c812100da3e3486a80ff2c7a01eca3080b880f729bc84a90d502ea43fc2f5931300f9006627e81f100321b42036c07b00da06d2054c581047202a40bc40c983261a22036c07b0172043410c844700da03aa03dc0b92c7a01ec23c807b08fe054c10f847d042a1564bbc84fb06f2019c00340c589ea22cc45692d30546041c7cc407b8172286cb1e960d06f20324062807b064a0a62064c485143503160788485017205ac07880c9076101ee0dc807b0189032610b80c880f701ec0ea8a33233903c605c816b14360e4cbbc839902ae0a841bc963d0ab203c40a9416b817205ac50d91eb08f20ec20b5d60d0171055e88481cd1f45054e7bf81cd214d05163de8154828320e431d87bd028903160628f7e824f14343f340f1824e05dc2cf40c583aa430205fc19f188902e613080b908fe031452881d51ee502e681d8f8d03ba031423f826080f73dfc7d58f8d1f8613ec7d94045827e010a01fd0b70416406a01bc03703ea07e47be81471fd100de84f8f930416051c802402b81e2300c01b98df006e300c01581af02ad00de01580071b060a9a015c03717a605ac05c8bfd0e5a00ac4a9803f177a03c405f8c02807f2f140b580b917fa00dc0158953008a277c4e5898b130a00fc380815317660b2c396844f10c60fe405a827b2fda4b945fd4045807e1c143808153176605ac5e287d5006e00ac4a98bd301722ff43968c0313be272c4e48c77130a25e45fd87f30282011400382a70b6e24dc0b681831012227c304807b016a497435b88d7267900fe0a98bb302d62f1401b802b12a62f4c05c8bfd0e5a03c46018757007e277c3cf819b139610e463b8007054e2fec60981830d1a2fca0a9c03717a60b145e2836d02d61f54015895301722ff439684db0916270c90683f3033603c4601843902a6001c15386a900ae304c44e40f190c6136201bc4d910c606540f39541176602e45fe8037177a0d040158c03087610fc99d83d3116e0034ac3963d178a036c3cd847d033100deaa08bb302d602e45fe872d05aa114c2308c030eae4fec5e291e713964cdc4c592e517f61e2c5fc84d90ffa4cec3ef828b006e03c4409400da7f6107c21f800d0c0e140c35f80c8832b001c4a282a681e303c402b889c8307015c5ef416b805630020a6c5cb0035052e13e88df0469048e1d893ad076503f66d480ef8cb2001a063c0c70989038e10786b081af05ac26240d585561b8a069c1a92e560eac12a40d19012093a064c3cb063e0ec4404972a818f019c409400d883e10fc00683cb0a065cac73f4071843604bc0a58071001205bc0408ca0817b098c280881d0d5617f424b40a98e361c4c08880a8817704a4035407980f2063405e400d801a034204dc00d0135023e006827e805b00340164077801a031a03ac00d0a7501ce006808e80e30034091406b801a19e202bc00d099d0156006862880a7003430b4051801a1812004c00d001100de0068196806b0034b1b4027801a15d2012c00d0ae5008e0068534803700d4006ca07036e281c05d83d100360034b798066801b006c0c1800d069d006e006801b004e0d3a00dc01b004a008c0288053123207241128037000d009e09b8a068037281c0398071026e0902006c02700e601c403a807701a601540dd85b307b6003412082372af601ac00d400d80aa009c1ed874b0376034c1a88037004a008cba780d5147e0034b1988510386053202ac037004e01cc038807500ee16cc06480e300aa2e4c56a8b8f147e015c00d80ee80af00dc0138a3f140e015c85f81cf150501560648055140e00dc012802301de072406b801e81df034cabd4055804e01c403b85b30192038c0698591006e281c039805500a201d45208a43143a1cb43ab8413017e14a41798a1881c7009c07740c9804e0f6c03880770b66164401b8a0701fa0324a5a8775147e290450c81e901c6285207ec0d3004e03f4437406b940e01cc038805700a20904033806b2779034e039807100ea01dc069819503a2110c00d41d181ae06ea0e7c9d11635)))) (q (q (ReplayFast.packedGroup 6 0x68405d40318a4600c202fc0dd02dd007e00f80428033118400c4057834e09e4206836d0df61be41f992f12ea5007e01580e90056015c0ce8195003e06ac3e9805f196a0b1c21a837e80bf00ac0ce81950826218c63b8dcb1b7e10e43f9875d257e627202bc01f2a82345200fc02b032a1f4c642873b288e270c9068063196a007c02b80b71b9647dc68a8dcb03ce0c8c02f8dbe80af007c0f380b701f9007e0318cb50056001c00f81671b9608746d4865500ae354a031c19500563214a2389c300c6001c00f8067035e059c6e5802b032a36a44a28d15086e229a031c1950056321439d81e7098e02dc07f405f832a20fc21c875e80bb477422991e9037a06fc29581ed0ef247b42e1847d150a0a2c00d808f09a6153c83f405380a644ac107900280b704bc09988d107622134a87405383f604ea019c0330d8500d6141813503ae02ba019cfe5070603c2007d2c727d611fc02981892c7a00d4239800f0065014e239802b08fe003c0018103000d00ce0158007018a083c34c400f834a049c019802b00c61edc3e087bd046605c42928029005a121c02d811300a6003c414811c801f003c003405b834a049c03187b70f821ef411981710a4a19b40dd40538136287a019c05308d201aa00ac0630f82079c0a381a508d6005cb9580e7002a081c0fd972b2062049c2e59757039605bc0c587bd0f821edc02181ab047604fc41590cf017a0e8410882530bd23362008c147019a0044101402388d6005a008d63d080e019402d805d00be005c03980230066475c0084073802e101c08783190022120c04c835724d203ac053817101ca55a409b405f88e2016c203805d0046036c02f80728047051c4fa82c902e2287c08a802280e7016c0b8840700ba11bc02d8073033d02a62a780a880e7051c4fa8925143e008e0538023024d017e029812680bb0194203805d00be029409581c109120034918405f814a04ac20380d703810176052812b0a2d016e0328407028e286c52480a50256006c0e081c301da599c20391dd088a01cc484403d80b6017402f82e50079051610d814483775b9432040fd81fa372a0dcc8070d5d02fe0b480be836f0dec0ed41b5882215aa0aac53302e1051605292c282070514081411b95324354102900c80ab201c0d4883902a901463be8136808f0b6c0288055008d025e10580968023046c00840418082010a0a6c839029a093a019c28d00650046146801083670a3453d41ad851a22020d2c28d04610476146811c833f0a3448d40db851a036a0ccc28d12a5018e1468062832f0a349b34195851a37220c9c28d16e106361468ce483070a346e84181851a34620bcc28d1aad05de1468cb882eb0a342184171851a193205fc28d18f102761468750808f0a342364041a35a46ac2ea90808033019c22588030ffe05d4a6586a510c6219441b8179011a4d5404e972b286e21c4044808702e21fac3e584e10de605dc2898a2f13ba230c020801500320b7c35a80bf02b224e40a7939325ea011c06f409d88961ffc401808d26aa060404e88d52fb90276146844b011a1a9438d870b00ce1ad404e843108fa11e41828513076106069c8899082f325fc9c78016813b023435a809c82ef112c3ff88631006219414380890fd60634379914682eb4fac24282ff076905ce656865f000d05b66d1800282d70a346e8828d073505a60b4816b1f4e0b8c7d0416b85d20b9c8ab4169a2c245dc1728fb4815302a40d240e58eea03920b1cce70cbe33620b0c36d08720fba0afc00906f618e2014c02f0052057c011415b8036009448e40b383ea02ca0abc20d0e41054e0b48162829f2a540a5c20f03f63ffa0a2c201040a3fb20a0d72b0a0500ee01d8173272504de146886e824f0a34323412583b21e6409e4073a3da01ca005c16d0015048605281ad0c0101a600480688233019c01541118efa1792083c77325c5040e7fb820b212903fe6e5875f01f902169cd938f14da02144e240f1af0207e40fa8fce81db38f4082409990da219404c40e9800e04dc00f40d7821e47749cd40d182560bb416740c981ae61f2062c00314b102fe12789da8067019c01940b9843644ea051c9f5051101360268220813304644d1407d9c7a477419c407b80f630b43d18cca80f701b43d38437184101b621c843b193900e618b879a80331ec41d94011877a307a007c0a321da08348484005841a083c7f340038022000c0a38005001e006423c88d08033000c008814729be003c214847f23d625f2008c00329be003c2148066801f001400194df001e08bc54081470032019a007c0050006537cb35800f1d2643540a3816100ce5c9c4c68d8300221eb4074829a801f000ca6f800528be59ac01c800f00ce360c00892a1095a0a6c3de80e923f61eb2007c1470e121ee441c8f2b1cde3c7cb71800f03fe0bda01cc005000600e40a38f1f03a658f47284039a9be019c10b801987520f2c17c400f824a02fa002c00308920a3a001c06d000a435405c800300ce286c1c990eb03020e6486d82a11f1a03fc1bc81e705b90016007800300ce02e40c7810d03520504036963d0432001484a804b06f23e3401c817700f617c42f590fb21fe006433e86f521fa0a5487c8103070101ee84a817707760de40f3815b07624a842568807116a1eb448780e907821afc15090da801f) (q (ReplayFast.packedGroup 6 0x60c05b93fb0056019c0178007006a01640b5403580ce001c3308178805f02ec05a402d816e079c04b843b0305005605b8182802702dc02840118006001c01586b501f9003e0e28003816e003c0088007024e046c001824a80230044009800f0c82170c41c80072c7a01dc002802b01920502008c013001e001c15d863d107200ac00a80108027003c41c8007005600b400982bb08d60042016c02d00ee0012016c0350262057441c963d306e00bc29585310e321c94016800703520534069808b075e5d24079847f011900d6b1e852500ee00140d7816f0056559c040822302e20982019c057011e3fa40fc909e8047590440f807e803b083c0fd90008033166c4ca4017aa26111c14083a88027005c1138006800b004c239801308fe066400980230232001c00e8da30032001401f40198046004c08c81c50b32170c963801910c6030c1429842803304640118013025e07142cc85c30a464df40558487258e06249d6801d1b465e5c0a88019020e039426e80ef0bfd006608c80230026148c00e810527d64df405583d9090e02b401a8273000e00640c1806d0cc202fa00ec013090e008c08c8105038a00cc2cc80b90312170c00e932301f64fac1498153003205da019c1190026121401193eb038a14ac29183b100665b6c30a86b5030a016a019c1190046148c0828013090a121c9f58033000e3bf4370820d000a42d481480611ef642cc109832f00de04041868269215a0e1c01e901e80673bf4003803f03e60434035827302d200e463340138066004c08c802300560664291800700a643c405c8147025604b201ac2c900760c02019c0130232008c2918007006a0bb41ec814708de00cc0254035806a00dc08c80230a4643c40998263035500d601b8471002604640118105038a148c0158007008627cc237863703321b0c9be80ab00920bc401a804b80320632024c2c90602221caf24043802604640118105000e47ac0a486c3010e06b4c8a80d08077221c13b40378332026423880130232008c291802b006e43c40a3812b13e6033c0548170806f11bc0098119000e1b0c8f5802b00460f6421980d9003206349f0803506da245412888ff257a010a009c46b08fa038c04c80c702ea04640119797038a148c015800701fa18d431b80130042012405c8037020202cc23c909f0096411436c80a508fa008416f9121054a00ec1868a6d01d6037c042826306c50126063802b08fa038c00980210232001c01180fd02ea0b7c07b802902b2401436c8f93208a01240488479224205f4152888911260132014c1f91fb6075c7ad40138232001c01480c70046071401580e301fa18dc31a809902ea5e5c0828523002501360aa80c08027001c02b812f013607ec0ac820f08fa053c07b82df0146218c1e9825900f2098c009832706de403c80484f9009a3ff403d830d1256068c084970501f101ee003807b0f961ff439c925a814711f423c805104b21ffc1698327016a203c80780a30e92221c182885b08ce04e2014c119000e07ec01180b908fa046400389bd01c6031c0ac90f1038a00ac07e86370c6a02640ba97970a4608347bc810101960b4c0778051103600a2065c2df214a032c04290a90f0213e48518a6d02425ac418689890211021613180510ffe095c04280a30eee223a07ed35d019a083405c872081c7303c01140cd81c64d72063c1190046148c0a383d9016211ac003803700af023c0fd820f1fc5008e08c800701fa008c02b846b09ce051c046405781fa066408c800700ae3a0c0f78ea280af03f408c8007033203348f580230056015c0a3810a804703fc01580fd0046080c08c80c7000d03fe01580fd0046080c1308119002a001a011c11901fa47ac0cc80070046033207ec119001d036600c81808193031c003814704c2005410140c788d6023202bc02b0232001c066880d23d6051c10140198332015c0158119000e006405b80c7198a336c673819d0cc210e4667874519be1fcc3ae92af07ce263a063c0b70332015c08c80070faa031c6868daf06da10e437b87f30192369a063c019016e00ac08c800727f203644e189cd1a36472c46086611a061d148f48d130336064406340d9800e06749fc89c3139a483446093e103f6031e9dc8042803306640158119000e031c41c801912de14ac0b193f91386483406c80fd1a1503669fc89c3241a272c4c287d50cbe346c0ce836d07aa06d49f08de31976322c21982c10ef231dc06b888f06ae37146de80d90669006608c80070032336432e86b3199d00660158119000e0064685865d0d66340a00cd3f9138648349f081fb0031031e02b8119000e343466d80c707aa118465740fd833a05841218d9308c232b202bc0b70232001c32c8d1b19ce04640038057008503c611689f480bb05c403940598efa017200fc059003d03be3be81b28133026400f40ed8efa06c2074d1c5003d01d603a801e81cf255c00f40e5a5ee007a06ec77d0d41036e170801e81af05fc00f40c5a5f2007a05dc86d003d02be3a0801e814f1cfc00f40a38efa1baa04ec77d0139025e051809702ee0284021957d01de001c3e9872d016a32bc3fd85c323d21d140bd8bbd033632cc64b8c61107e106409f81c6814705cc04bc0b71975016602c81b6811f083404b4029907200a2039c26d02bd01ae16480a280c7) (ReplayFast.packedGroup 5 0x50dc35685fe80270fec23f80bb087e5504000883b00620274009822b0ab60102009c02b017610fc000883b26ba008c06f4009aa82079c006933b2b0e0f4c21f80011076477471e91f124f20b6c8f580390012121cb6d816918cd000641d843300020074aa080151c7a51248f8927905b60dcc0d588b7267600263fe83d3025e00240098165004a017ca1440098012026200ac1ab003e066c00a80070056107c2039541000202ec00c80b1005a1cb442289cb139a239446081e3008a319c0c38c9680334cec41d8015116e58f400f812f0ffa0fec003802b003a000421980b70032098c40e82b1017a009c066802f004618d43539434805f001c2198587019a18d4c3e40278ffa22dc03881448033550420f933b2b0e20ec00a88b700f258f400f812f01760f4c3fe880b000e00ac23e801d000210cc05b95150e720a7400c893914ee049c0df80272736020403181f704b607ec04b896912aa10ec01b8a74804f11f401381fb041e0dba013c1fb041e402200cc47d2a82107c99d83d310761ff400a88b700f2545439c80bb0e56001c05b802b000258f400f83fb080e0074219859114da009c38587190ea603340a58171024e00b400c89cb13161e0c0178033a4a203b2017c129022248dc52b402794da20ecb1e812f000e00ac066802382e2153c092401f802a000a00ec43308fe38f4000801d001600ac14d8066803b11fc8f882db0e4a49e4a2484331c7a1214000883b27d601f402d8189275a50dc7538123004e0094a2185f302b606e4a148687008e61240314015883e0462009ca6509110026438943701ba1222000d1dd08fe4fec017954125ba000400480e7028a049c01940098866000405b805125ba4774015802f000e4fec45b847f23d6051404981270199000600f883b005e002400987fd0e724fec8ee8407002a00644e688c11396261423f82d5116e47ac1e992dd00460824131847d2a824cecac3829d10160dec0cd802b0646001c05b807302e209c400e94df065e04f400085551272096c0fd81df12aa011401a401d802600bc19191dd04e21ff400f883b00121ce49fd8407002a00644e688c11396262c96e81bf037a4cec145801b04c611f41e995412b0e22dc8f5847f0046202c396837b005602dc04a801d091e17fc4b7401d800e126400e8089099650da00ec81508fa052c104840703360c3421984e102ca0afc07a803b0b221e0c0fd820f003a077c0f082291ff600f498e403b823e02c48f140138026007e00f80af00b900de55b813f163d00d63ec9260806700ac00384330066537c6078156805f4fec08c4015805e00549fd802b00ce065a017c0b70142))) (q (ReplayFast.packedGroup 4 0xf2c02a963d00061ff400b40038012000400885032c7a019414f800d0006041413a8487079611cc02880e5079d000600880e1000e00040028503035600140038003001e148c09590f12c7a09ac31a81fc80230d74008809910061ff40284011800e0004002847f001e000c29181a908f211ac46a824f028658f431a80108013001403380070003079c0018001116e06aa000c1ab025e079c006843f2a82000441d933b0176561c004847f08fa01e4015963d0032070c00a806906f61f7c40e8013065e006c9ae80df02e2152c0148577074d006e99d812f107601e4b1e80b7000210fc23f8019038601a440e87df07a611f4aa0800d2b0e0e2c05d872b0516006c3e3832304125b64bac9431010203d4a1b85e3101629242ab827104b60074b649263231900760c98b59107e2de200ac009025e079c000843f08fe58f400c81c307f611f4aa0800d2676561c05d83d3002a5c8c00e8ed52db20204a1b807f022e20740a7809714ae0d043d48c66803b00ac23e847f2a8202ec3fe843f000200849ae804f0fbe207452b8fc4803300ac0df809f024e4d7200ac83b2c7a00ac03c83fb08fe02ec3fe933b025e10fcaa08001016e006c0e1852f0b92098c39c80130e1600549ae80df02e2152c0198498802b04bc00d81c30b925b6404180810526) (q (ReplayFast.packedGroup 1 0x9bca8983b101aa23440288249079e001425580d7018a24dc078816c800b063c053807501b603a4b4494f080070024006800f001200040088503031e) (ReplayFast.packedGroup 0 0x56004400481a90796140c1d48001090e000c224800b047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40725 : (runProg 6 (evenMask 217) (s40725,get4 s40725 0) p40725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h89 h91 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40725 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3037 121),Z6935,(R u1 Z4 1)⟩,⟨(R u47 Z718 47),(R (R (R Z4021 u48 48) u78 78) u112 112),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1497,(R (R (R Z4887 u48 48) u78 78) u112 112),Z1497,Z1497⟩,⟨(R Z2237 u111 111),Z6002,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R u68 Z168 68),Z3339,(R Z7141 u46 46),(R u68 Z168 68)⟩,⟨(R Z941 u27 27),Z4238,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1649 96),(R (R Z5172 u48 48) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,Z6254,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z346 4),Z3568,(R Z7393 u46 46),(R u4 Z346 4)⟩,⟨Z1123,Z4546,Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z5533,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6506,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3786,Z7650,(R u4 Z563 4)⟩,⟨Z1299,Z4678,Z1299,Z1299⟩,⟨Z2013,(R Z5780 u106 106),Z2013,Z2013⟩,⟨Z2878,Z6764,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3092,(R Z7018 u46 46),(R u65 Z23 65)⟩,⟨Z748,Z4078,Z748,Z748⟩,⟨(R u96 Z1528 96),Z4921,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2278,Z6070,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z207 65),Z3390,Z7195,(R u65 Z207 65)⟩,⟨(R u4 Z984 4),(R (R Z4287 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1720,Z5259,Z1720,Z1720⟩,⟨Z2637,Z6310,Z2637,Z2637⟩⟩,⟨⟨Z387,Z3602,Z7435,Z387⟩,⟨Z1158,Z4590,Z1158,Z1158⟩,⟨(R u117 Z1900 117),Z5585,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z6562,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z605,Z3830,(R Z7744 u46 46),Z605⟩,⟨(R Z1338 u89 89),(R Z4734 u78 78),(R Z1338 u89 89),(R Z1338 u89 89)⟩,⟨Z2060,Z5812,Z2060,Z2060⟩,⟨(R u57 Z2920 57),Z6797,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3180 u64 64),Z7071,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z806 u78 78) u112 112),Z4116,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1581 96),(R (R Z5029 u48 48) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2347 u111 111),Z6133,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z251,Z3456,(R Z7253 u46 46),Z251⟩,⟨Z1023,(R Z4382 u106 106),Z1023,Z1023⟩,⟨Z1782,Z5311,Z1782,Z1782⟩,⟨Z2671,Z6362,Z2671,Z2671⟩⟩,⟨⟨Z461,Z3675,Z7463,Z461⟩,⟨Z1186,(R (R Z4624 u48 48) u112 112),Z1186,Z1186⟩,⟨(R Z1949 u46 46),(R Z5708 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),Z6654,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z646 u78 78),Z3868,Z7835,(R Z646 u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4785 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u57 Z2095 57),(R (R Z5844 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6851,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u128 (R u96 Z3294 96) 128),Z7109,(R u4 Z151 4)⟩,⟨Z887,Z4174,Z887,Z887⟩,⟨(R u91 Z1597 91),(R Z5063 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u47 Z2421 47),Z6194,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨Z315,Z3527,Z7333,Z315⟩,⟨Z1082,Z4482,Z1082,Z1082⟩,⟨Z1816,(R (R Z5399 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2704,Z6442,Z2704,Z2704⟩⟩,⟨⟨(R u91 Z525 91),Z3733,Z7522,(R u91 Z525 91)⟩,⟨(R u96 Z1219 96),(R (R Z4659 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1973,Z5747,Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z6727 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z676 u46 46),Z3959,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1448,(R Z4853 u78 78),Z1448,Z1448⟩,⟨(R Z2162 u46 46),Z5870,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2976 121),Z6901,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u91 Z3041 91) 121),Z6940,(R u1 Z9 1)⟩,⟨Z722,(R Z4026 u78 78),Z722,Z722⟩,⟨Z1505,(R Z4891 u78 78),Z1505,Z1505⟩,⟨(R Z2241 u111 111),(R Z6014 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3353,(R Z7159 u46 46),(R u68 Z172 68)⟩,⟨(R u91 Z952 91),Z4248,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1653 96),(R (R Z5176 u48 48) u112 112),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2601,Z6262,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z353 4),Z3582,(R Z7407 u46 46),(R u4 Z353 4)⟩,⟨Z1127,(R Z4554 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1862 68),(R Z5550 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z6520 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3793,Z7688,(R u68 Z577 68)⟩,⟨Z1310,Z4704,Z1310,Z1310⟩,⟨Z2026,(R (R Z5796 u48 48) u112 112),Z2026,Z2026⟩,⟨(R u128 Z2890 128),Z6772,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3098,Z7043,(R u65 Z28 65)⟩,⟨(R Z755 u111 111),Z4086,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u96 Z1537 96),Z4946,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2292 u106 106),(R Z6086 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u65 Z214 65),Z3417,Z7200,(R u65 Z214 65)⟩,⟨(R u4 Z990 4),Z4295,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1734,(R (R (R Z5270 u48 48) u106 106) u112 112),Z1734,Z1734⟩,⟨Z2647,Z6316,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z415 65),Z3620,Z7442,(R u65 Z415 65)⟩,⟨Z1167,(R (R Z4596 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u117 Z1909 117),(R (R Z5673 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R Z6586 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z618,Z3837,(R Z7764 u46 46),Z618⟩,⟨(R u91 Z1375 91),(R Z4745 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2072,(R (R Z5819 u48 48) u112 112),Z2072,Z2072⟩,⟨(R u57 Z2926 57),Z6823,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 Z3196 128),Z7077,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z840 65),Z4126,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z5037 u48 48) u112 112),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6149,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩⟩,⟨⟨(R Z275 u78 78),Z3471,(R Z7288 u46 46),(R Z275 u78 78)⟩,⟨(R u53 Z1043 53),(R (R Z4394 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1792,Z5338,Z1792,Z1792⟩,⟨Z2679,Z6378,Z2679,Z2679⟩⟩,⟨⟨(R Z487 u78 78),Z3691,(R Z7475 u46 46),(R Z487 u78 78)⟩,⟨Z1198,Z4638,Z1198,Z1198⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R u117 Z2786 117),(R Z6673 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3876,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1420 u32 32),(R Z4794 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z5848 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z6870 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u128 (R u96 Z3303 96) 128),Z7122,(R u4 Z155 4)⟩,⟨Z897,Z4184,Z897,Z897⟩,⟨(R u96 Z1635 96),Z5086,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6210,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z327,Z3534,Z7344,Z327⟩,⟨Z1093,Z4505,Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z5403,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,Z6461,Z2710,Z2710⟩⟩,⟨⟨Z532,Z3739,Z7567,Z532⟩,⟨(R u96 Z1228 96),(R (R Z4663 u48 48) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1977,(R Z5758 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2834 117),Z6736,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z706,(R Z3985 u78 78),Z706,Z706⟩,⟨Z1459,(R (R Z4859 u78 78) u106 106),Z1459,Z1459⟩,⟨(R u47 Z2194 47),Z5958,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z2998 u106 106),Z6908,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3073 u64 64),Z6961,(R u1 Z13 1)⟩,⟨Z732,(R Z4046 u78 78),Z732,Z732⟩,⟨Z1509,(R Z4897 u78 78),Z1509,Z1509⟩,⟨Z2250,Z6038,Z2250,Z2250⟩⟩,⟨⟨(R u1 Z176 1),Z3373,Z7178,(R u1 Z176 1)⟩,⟨(R u91 Z961 91),Z4265,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1692 65),Z5191,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R Z6278 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z367 68),Z3589,Z7421,(R u68 Z367 68)⟩,⟨Z1134,(R (R (R Z4563 u48 48) u106 106) u112 112),Z1134,Z1134⟩,⟨Z1871,(R (R Z5566 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6542,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3803,(R Z7723 u46 46),(R u68 Z586 68)⟩,⟨Z1325,Z4718,Z1325,Z1325⟩,⟨Z2030,(R (R Z5800 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u128 Z2903 128),Z6783,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u53 Z3122 53) 57),Z7053,(R u65 Z32 65)⟩,⟨Z760,(R (R Z4093 u48 48) u112 112),Z760,Z760⟩,⟨(R Z1551 u78 78),Z4973,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2310 47),Z6110,(R u47 Z2310 47),(R u47 Z2310 47)⟩⟩,⟨⟨Z228,Z3425,Z7220,Z228⟩,⟨(R u68 Z1006 68),Z4306,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R (R Z5292 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2661,Z6329,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z3641,(R Z7449 u46 46),(R u65 Z428 65)⟩,⟨Z1175,Z4610,Z1175,Z1175⟩,⟨(R u117 Z1917 117),(R (R Z5690 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6606,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z623,Z3854,Z7801,Z623⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z4752 u78 78),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2080 u112 112),Z5823,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2930 121),Z6830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3209,Z7084,(R u68 (R u65 Z115 65) 68)⟩,⟨Z864,Z4142,Z864,Z864⟩,⟨(R u96 Z1589 96),(R (R Z5041 u48 48) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u47 Z2413 47),(R Z6156 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R Z280 u78 78),Z3489,Z7300,(R Z280 u78 78)⟩,⟨(R u117 Z1059 117),Z4405,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1797,(R Z5373 u106 106),Z1797,Z1797⟩,⟨Z2691,Z6402,Z2691,Z2691⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3708,(R Z7484 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1207 u32 32),(R (R Z4650 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1965,(R (R Z5733 u48 48) u112 112),Z1965,Z1965⟩,⟨Z2805,(R Z6696 u46 46),Z2805,Z2805⟩⟩,⟨⟨Z657,Z3880,Z657,Z657⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4798 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2140,(R (R Z5852 u48 48) u112 112),Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z6885,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3317,Z7128,(R u68 Z160 68)⟩,⟨Z908,Z4206,Z908,Z908⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5114,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6226,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z332,Z3543,Z7357,Z332⟩,⟨Z1105,Z4518,Z1105,Z1105⟩,⟨(R u4 Z1833 4),Z5408,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,Z6473,Z2716,Z2716⟩⟩,⟨⟨Z546,Z3756,Z7588,Z546⟩,⟨(R u57 Z1245 57),(R (R Z4667 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z1986 47),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2844 117),Z6743,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z710,(R Z3993 u78 78),Z710,Z710⟩,⟨Z1471,(R Z4871 u78 78),Z1471,Z1471⟩,⟨(R u47 Z2207 47),Z5974,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3002 57),Z6918,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3083 128),Z6976,(R u1 Z18 1)⟩,⟨Z739,Z4056,Z739,Z739⟩,⟨Z1519,Z4905,Z1519,Z1519⟩,⟨(R Z2264 u48 48),Z6054,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3382,Z7190,(R u1 Z192 1)⟩,⟨(R u4 Z976 4),Z4278,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,Z5207,Z1706,Z1706⟩,⟨Z2623,Z6298,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z377 68),Z3595,Z7428,(R u68 Z377 68)⟩,⟨Z1151,(R Z4574 u106 106),Z1151,Z1151⟩,⟨(R u53 Z1883 53),(R (R Z5570 u48 48) u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2744 117),(R Z6553 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3826,Z7735,(R u68 Z592 68)⟩,⟨Z1331,Z4728,Z1331,Z1331⟩,⟨(R Z2055 u48 48),Z5804,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2914 57),(R Z6789 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 (R u117 Z3148 117) 121),Z7063,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z783 u32 32) u48 48),Z4098,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1569,(R (R Z5005 u48 48) u112 112),Z1569,Z1569⟩,⟨(R Z2342 u111 111),Z6122,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨Z243,Z3441,Z7249,Z243⟩,⟨(R u68 Z1013 68),Z4373,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1762 u106 106),(R (R Z5296 u48 48) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6342,Z2667,Z2667⟩⟩,⟨⟨Z447,Z3649,Z7455,Z447⟩,⟨Z1179,Z4620,Z1179,Z1179⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6630,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z640,Z3861,(R Z7813 u46 46),Z640⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z4765 u78 78),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u57 Z2086 57),(R (R Z5840 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2935 121),Z6843,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z3233 u64 64),(R Z7091 u46 46),(R u4 Z143 4)⟩,⟨Z877,Z4158,Z877,Z877⟩,⟨Z1593,Z5048,Z1593,Z1593⟩,⟨(R u47 Z2417 47),Z6178,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z302,Z3498,Z7311,Z302⟩,⟨(R u117 Z1067 117),Z4416,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1808,(R (R Z5383 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2697,Z6418,Z2697,Z2697⟩⟩,⟨⟨(R Z517 u27 27),Z3719,Z7510,(R Z517 u27 27)⟩,⟨Z1212,(R (R Z4655 u48 48) u112 112),Z1212,Z1212⟩,⟨Z1969,(R (R Z5737 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z6720,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z664,Z3884,Z664,Z664⟩,⟨(R u96 Z1433 96),(R Z4843 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2158 u46 46),Z5862,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2955 57),Z6891,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3327,Z7135,(R u68 Z164 68)⟩,⟨Z915,Z4222,Z915,Z915⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5146,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2560,Z6242,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z339 4),Z3550,(R Z7373 u46 46),(R u4 Z339 4)⟩,⟨Z1114,(R (R Z4526 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u4 Z1838 4),Z5413,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6486,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3778,Z7644,(R u4 Z555 4)⟩,⟨Z1288,(R (R Z4671 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2004,(R Z5774 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z6749,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4003 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1476,(R (R (R Z4883 u48 48) u78 78) u112 112),Z1476,Z1476⟩,⟨Z2223,Z5989,Z2223,Z2223⟩,⟨(R u121 Z3027 121),Z6930,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u91 Z3038 91) 121),Z6936,(R u1 Z5 1)⟩,⟨Z719,(R (R (R Z4022 u48 48) u78 78) u112 112),Z719,Z719⟩,⟨(R Z1498 u89 89),(R (R (R Z4888 u48 48) u78 78) u112 112),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2238 u111 111),Z6006,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u68 Z169 68),Z3341,Z7143,(R u68 Z169 68)⟩,⟨(R Z942 u27 27),Z4240,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5173 u48 48) u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2585,Z6256,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z347 4),Z3569,Z7400,(R u4 Z347 4)⟩,⟨Z1124,Z4548,Z1124,Z1124⟩,⟨(R u68 Z1857 68),(R (R Z5535 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6514,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3787,(R Z7674 u46 46),(R u4 Z564 4)⟩,⟨Z1300,Z4682,Z1300,Z1300⟩,⟨Z2016,(R Z5783 u106 106),Z2016,Z2016⟩,⟨(R Z2880 u64 64),Z6766,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u128 Z3095 128),(R Z7023 u46 46),(R u65 Z24 65)⟩,⟨Z752,Z4080,Z752,Z752⟩,⟨(R u96 Z1530 96),(R (R Z4930 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6074,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3412,Z7196,(R u65 Z208 65)⟩,⟨(R u4 Z986 4),(R (R Z4288 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1723,(R (R Z5261 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2639,Z6312,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z389 1),Z3603,Z7438,(R u1 Z389 1)⟩,⟨Z1160,(R (R Z4593 u48 48) u112 112),Z1160,Z1160⟩,⟨(R u117 Z1903 117),Z5586,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z6570,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z607,Z3832,Z7749,Z607⟩,⟨(R Z1339 u89 89),(R Z4735 u78 78),(R Z1339 u89 89),(R Z1339 u89 89)⟩,⟨Z2062,Z5815,Z2062,Z2062⟩,⟨(R u57 Z2921 57),(R Z6802 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3181 u46 46) u64 64),Z7072,(R u68 (R u65 Z63 65) 68)⟩,⟨Z811,Z4118,Z811,Z811⟩,⟨(R u96 Z1582 96),Z5030,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩⟩,⟨⟨Z254,Z3458,Z7255,Z254⟩,⟨(R u53 Z1027 53),Z4386,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨Z2672,Z6366,Z2672,Z2672⟩⟩,⟨⟨Z462,Z3677,Z7468,Z462⟩,⟨Z1189,Z4626,Z1189,Z1189⟩,⟨(R Z1950 u46 46),(R (R (R Z5710 u48 48) u106 106) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2783 117),(R Z6657 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z647 u78 78),Z3873,(R Z7838 u46 46),(R Z647 u78 78)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z4789 u78 78) u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u121 Z2121 121),(R (R Z5845 u48 48) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6852 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u128 (R u96 Z3297 96) 128),Z7113,(R u4 Z152 4)⟩,⟨Z888,Z4175,Z888,Z888⟩,⟨(R u91 Z1598 91),(R (R Z5066 u48 48) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u47 Z2423 47) u48 48),Z6196,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨Z316,Z3530,Z7334,Z316⟩,⟨Z1087,(R (R Z4486 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1817,(R (R Z5400 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2705,Z6450,Z2705,Z2705⟩⟩,⟨⟨Z526,Z3735,Z7537,Z526⟩,⟨(R u96 Z1222 96),(R (R Z4660 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1974,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1974,Z1974⟩,⟨(R u53 Z2821 53),Z6732,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z677 u46 46),(R Z3978 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1450,(R Z4854 u78 78),Z1450,Z1450⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3052,Z6941,(R u1 Z10 1)⟩,⟨(R u47 Z723 47),(R Z4034 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1506,(R Z4893 u78 78),Z1506,Z1506⟩,⟨Z2242,Z6022,Z2242,Z2242⟩⟩,⟨⟨(R u68 Z173 68),Z3355,(R Z7163 u46 46),(R u68 Z173 68)⟩,⟨(R u91 Z954 91),Z4250,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1659,(R (R Z5177 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2602,Z6266,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z361 68),Z3583,Z7411,(R u68 Z361 68)⟩,⟨Z1128,(R Z4558 u106 106),Z1128,Z1128⟩,⟨(R u68 Z1863 68),(R (R Z5552 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3799,(R Z7693 u46 46),(R u68 Z580 68)⟩,⟨Z1311,Z4706,Z1311,Z1311⟩,⟨(R Z2027 u111 111),(R (R Z5797 u48 48) u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2891,Z6774,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3102,Z7044,(R u65 Z29 65)⟩,⟨(R Z756 u111 111),Z4088,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1539 96),Z4950,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2293 u112 112),Z6094,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3418,Z7204,(R u65 Z218 65)⟩,⟨(R u68 Z999 68),Z4297,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1735,(R Z5276 u106 106),Z1735,Z1735⟩,⟨Z2649,Z6318,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z3633,Z7444,(R u65 Z418 65)⟩,⟨Z1169,Z4598,Z1169,Z1169⟩,⟨(R u117 Z1911 117),(R (R Z5680 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2754 53),(R Z6588 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z619,Z3839,(R Z7772 u46 46),Z619⟩,⟨(R u91 Z1377 91),(R Z4746 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2077 u112 112),(R (R Z5820 u48 48) u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2927 57),(R Z6825 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u128 Z3197 128),(R Z7078 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z843 65),Z4127,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5038 u48 48) u112 112),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6150,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R Z276 u78 78),Z3472,Z7297,(R Z276 u78 78)⟩,⟨(R u117 Z1053 117),(R (R Z4395 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1793,Z5339,Z1793,Z1793⟩,⟨Z2680,Z6382,Z2680,Z2680⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3692,Z7477,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1203 u32 32),Z4642,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1961,Z5723,Z1961,Z1961⟩,⟨(R u117 Z2787 117),(R Z6674 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z653,Z3877,Z653,Z653⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z4795 u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u121 Z2128 121),(R (R Z5849 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z6874 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u128 (R u96 Z3305 96) 128),Z7123,(R u4 Z156 4)⟩,⟨Z899,Z4186,Z899,Z899⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5087,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6214,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z328,Z3536,(R Z7349 u46 46),Z328⟩,⟨Z1098,Z4508,Z1098,Z1098⟩,⟨(R u4 Z1827 4),Z5404,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2713,Z6462,Z2713,Z2713⟩⟩,⟨⟨(R u91 Z535 91),Z3741,Z7568,(R u91 Z535 91)⟩,⟨Z1231,(R (R Z4664 u48 48) u112 112),Z1231,Z1231⟩,⟨(R u47 Z1979 47),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2835 117),Z6738,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z707,(R Z3986 u78 78),Z707,Z707⟩,⟨Z1461,(R (R (R (R Z4861 u48 48) u78 78) u106 106) u112 112),Z1461,Z1461⟩,⟨(R u47 Z2196 47),Z5962,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z2999,Z6910,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3074 u64 64),Z6964,(R u1 Z14 1)⟩,⟨Z733,Z4050,Z733,Z733⟩,⟨Z1510,(R Z4898 u78 78),Z1510,Z1510⟩,⟨Z2252,Z6042,Z2252,Z2252⟩⟩,⟨⟨(R u1 Z180 1),Z3375,Z7179,(R u1 Z180 1)⟩,⟨Z966,Z4266,Z966,Z966⟩,⟨(R u65 Z1694 65),Z5192,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z6280 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z371 68),Z3591,Z7423,(R u68 Z371 68)⟩,⟨Z1135,(R (R (R Z4564 u48 48) u106 106) u112 112),Z1135,Z1135⟩,⟨(R u53 Z1874 53),(R (R Z5567 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6546,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3805,(R Z7728 u46 46),(R u68 Z587 68)⟩,⟨Z1326,Z4720,Z1326,Z1326⟩,⟨Z2033,(R (R Z5801 u48 48) u112 112),Z2033,Z2033⟩,⟨Z2904,Z6784,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u53 Z3123 53) 57),Z7058,(R u65 Z33 65)⟩,⟨(R Z779 u32 32),(R (R Z4094 u48 48) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1553,Z4977,Z1553,Z1553⟩,⟨(R Z2320 u46 46),Z6114,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z230,Z3427,Z7228,Z230⟩,⟨(R u68 Z1008 68),Z4308,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1750,(R (R Z5293 u48 48) u112 112),Z1750,Z1750⟩,⟨Z2663,Z6330,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),Z3642,Z7451,(R u65 Z431 65)⟩,⟨Z1176,Z4614,Z1176,Z1176⟩,⟨Z1924,(R (R Z5691 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z637,Z3858,Z7803,Z637⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R (R Z4761 u48 48) u78 78) u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2081 u112 112),Z5837,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2931 121),(R Z6835 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3211,Z7085,(R u68 (R u65 Z116 65) 68)⟩,⟨Z869,Z4146,Z869,Z869⟩,⟨(R u91 Z1590 91),Z5042,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2414 47),Z6162,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨Z281,Z3491,Z7302,Z281⟩,⟨(R u117 Z1062 117),Z4406,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1802,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1802,Z1802⟩,⟨Z2692,Z6406,Z2692,Z2692⟩⟩,⟨⟨Z493,Z3710,Z7501,Z493⟩,⟨(R Z1208 u32 32),(R (R Z4651 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1966,(R (R Z5734 u48 48) u112 112),Z1966,Z1966⟩,⟨Z2806,Z6715,Z2806,Z2806⟩⟩,⟨⟨Z658,Z3881,Z658,Z658⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R (R Z4819 u48 48) u78 78) u112 112),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2145,Z5854,Z2145,Z2145⟩,⟨(R u57 Z2952 57),Z6886,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3319,Z7131,(R u68 Z161 68)⟩,⟨Z911,Z4210,Z911,Z911⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5131 u48 48) u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6234,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z333,Z3546,(R Z7358 u46 46),Z333⟩,⟨Z1108,Z4520,Z1108,Z1108⟩,⟨(R u4 Z1834 4),Z5409,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z6474,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z548 4),Z3763,Z7634,(R u4 Z548 4)⟩,⟨(R u57 Z1253 57),(R (R Z4668 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z1988 47),(R (R (R Z5771 u48 48) u106 106) u112 112),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2845 117),(R Z6744 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z711,(R Z3994 u78 78),Z711,Z711⟩,⟨Z1472,(R (R (R Z4876 u48 48) u78 78) u112 112),Z1472,Z1472⟩,⟨Z2213,Z5978,Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z6922,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3084 128),Z6992,(R u65 Z20 65)⟩,⟨Z742,Z4057,Z742,Z742⟩,⟨Z1520,Z4907,Z1520,Z1520⟩,⟨(R Z2267 u48 48),Z6058,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u1 Z193 1),Z3384,Z7191,(R u1 Z193 1)⟩,⟨(R u4 Z978 4),Z4282,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,(R Z5225 u106 106),Z1712,Z1712⟩,⟨Z2634,Z6302,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z378 68),Z3596,(R Z7430 u46 46),(R u68 Z378 68)⟩,⟨Z1152,(R Z4576 u106 106),Z1152,Z1152⟩,⟨(R u53 Z1885 53),(R (R Z5571 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z6554 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z599,Z3827,Z7736,Z599⟩,⟨(R Z1335 u89 89),Z4730,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R Z2056 u48 48),Z5807,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2917 57),Z6791,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 (R u117 Z3149 117) 121),(R Z7064 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z784 u32 32) u48 48),Z4102,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1573,(R (R (R Z5014 u48 48) u106 106) u112 112),Z1573,Z1573⟩,⟨(R Z2344 u111 111),Z6126,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨Z248,Z3446,Z7250,Z248⟩,⟨(R u68 Z1015 68),Z4374,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1763 u106 106),(R (R Z5297 u48 48) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩⟩,⟨⟨Z453,Z3651,Z7456,Z453⟩,⟨Z1180,(R (R Z4621 u48 48) u112 112),Z1180,Z1180⟩,⟨(R Z1945 u46 46),Z5695,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),Z6634,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z641,Z3862,Z7818,Z641⟩,⟨Z1394,(R Z4767 u78 78),Z1394,Z1394⟩,⟨(R u57 Z2089 57),(R (R Z5841 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),(R Z6844 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 Z3242 128),Z7093,(R u4 Z144 4)⟩,⟨Z879,(R (R Z4161 u48 48) u112 112),Z879,Z879⟩,⟨Z1594,Z5050,Z1594,Z1594⟩,⟨(R u47 Z2418 47),Z6182,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z303,Z3500,(R Z7316 u46 46),Z303⟩,⟨(R u117 Z1069 117),Z4470,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1813,(R (R Z5390 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2700,Z6422,Z2700,Z2700⟩⟩,⟨⟨(R Z518 u27 27),Z3726,Z7513,(R Z518 u27 27)⟩,⟨(R u96 Z1213 96),(R (R Z4656 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1970,Z5740,Z1970,Z1970⟩,⟨(R u53 Z2810 53),Z6722,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z666,Z3885,Z666,Z666⟩,⟨(R u96 Z1438 96),(R Z4844 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2159 u46 46),Z5863,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),Z6892,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3331,Z7137,(R u68 Z165 68)⟩,⟨Z917,(R (R Z4226 u48 48) u112 112),Z917,Z917⟩,⟨(R u96 Z1646 96),(R (R (R Z5150 u48 48) u106 106) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2576,Z6246,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z340 4),Z3553,(R Z7379 u46 46),(R u4 Z340 4)⟩,⟨Z1116,(R (R Z4528 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u68 Z1848 68),Z5416,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6494,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3780,Z7645,(R u4 Z557 4)⟩,⟨Z1290,(R (R Z4672 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2007,(R Z5775 u106 106),Z2007,Z2007⟩,⟨Z2857,Z6754,Z2857,Z2857⟩⟩,⟨⟨(R u47 Z715 47),(R Z4006 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1481,(R (R (R Z4884 u48 48) u78 78) u112 112),Z1481,Z1481⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u121 Z3028 121),Z6932,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3039 121),Z6937,(R u1 Z7 1)⟩,⟨(R u47 Z720 47),(R (R (R Z4023 u48 48) u78 78) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R Z1499 u89 89),(R Z4889 u78 78),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2239,Z6010,Z2239,Z2239⟩⟩,⟨⟨(R u68 Z170 68),Z3351,Z7152,(R u68 Z170 68)⟩,⟨Z947,Z4242,Z947,Z947⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5174 u48 48) u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,Z6258,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z351 4),Z3570,Z7401,(R u4 Z351 4)⟩,⟨Z1125,Z4550,Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z5539,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6517 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3789,(R Z7678 u46 46),(R u4 Z566 4)⟩,⟨Z1302,Z4688,Z1302,Z1302⟩,⟨(R Z2024 u111 111),(R Z5787 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2881 u64 64),Z6769,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3096 128),Z7038,(R u65 Z25 65)⟩,⟨(R Z753 u111 111),(R Z4082 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1531,Z4938,Z1531,Z1531⟩,⟨(R (R Z2290 u106 106) u112 112),Z6078,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3413,Z7197,(R u65 Z212 65)⟩,⟨(R u4 Z987 4),Z4290,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1726,Z5265,Z1726,Z1726⟩,⟨Z2645,Z6313,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z392 1),Z3606,Z7439,(R u1 Z392 1)⟩,⟨Z1161,(R (R Z4594 u48 48) u112 112),Z1161,Z1161⟩,⟨(R u117 Z1905 117),(R (R Z5656 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z6578,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z609,Z3833,(R Z7750 u46 46),Z609⟩,⟨(R u91 Z1372 91),(R Z4737 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2066,(R (R Z5817 u48 48) u112 112),Z2066,Z2066⟩,⟨(R u57 Z2922 57),Z6819,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3182 u46 46) u64 64),Z7073,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u1 Z814 1),Z4120,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),Z5034,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6142,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩⟩,⟨⟨Z264,Z3469,(R Z7261 u46 46),Z264⟩,⟨(R u53 Z1032 53),Z4390,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,(R (R Z5333 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2677,Z6370,Z2677,Z2677⟩⟩,⟨⟨Z466,Z3679,(R Z7470 u46 46),Z466⟩,⟨Z1192,Z4630,Z1192,Z1192⟩,⟨Z1952,(R (R Z5718 u48 48) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2784 117),(R Z6658 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z648 u78 78),Z3874,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1418 u27 27),(R (R (R Z4792 u48 48) u78 78) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u121 Z2123 121),(R (R Z5846 u48 48) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R Z2945 u89 89) 121),Z6854,(R u121 (R Z2945 u89 89) 121),(R u121 (R Z2945 u89 89) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u128 (R u96 Z3299 96) 128),(R Z7114 u46 46),(R u4 Z153 4)⟩,⟨Z890,Z4178,Z890,Z890⟩,⟨Z1599,Z5074,Z1599,Z1599⟩,⟨(R (R u47 Z2425 47) u48 48),Z6202,(R (R u47 Z2425 47) u48 48),(R (R u47 Z2425 47) u48 48)⟩⟩,⟨⟨Z321,Z3531,(R Z7339 u46 46),Z321⟩,⟨Z1088,Z4490,Z1088,Z1088⟩,⟨Z1818,(R (R Z5401 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2706,Z6453,Z2706,Z2706⟩⟩,⟨⟨(R u91 Z529 91),Z3737,Z7544,(R u91 Z529 91)⟩,⟨(R u96 Z1223 96),(R (R Z4661 u48 48) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1975,(R Z5755 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2822 53),Z6733,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z678 u46 46),(R Z3982 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1453,(R Z4855 u78 78),Z1453,Z1453⟩,⟨(R u47 Z2190 47),Z5947,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2979 121),Z6906,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3062,(R Z6942 u46 46),(R u1 Z11 1)⟩,⟨(R u47 Z724 47),(R Z4039 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1507,(R Z4894 u78 78),Z1507,Z1507⟩,⟨Z2245,Z6030,Z2245,Z2245⟩⟩,⟨⟨(R u68 Z174 68),Z3357,(R Z7168 u46 46),(R u68 Z174 68)⟩,⟨Z956,Z4257,Z956,Z956⟩,⟨(R u1 Z1663 1),Z5183,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6270,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z365 68),Z3585,Z7412,(R u68 Z365 68)⟩,⟨Z1129,(R (R (R Z4561 u48 48) u106 106) u112 112),Z1129,Z1129⟩,⟨(R u68 Z1864 68),(R (R Z5559 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6534,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3800,Z7700,(R u68 Z581 68)⟩,⟨Z1313,Z4714,Z1313,Z1313⟩,⟨(R Z2028 u111 111),(R (R Z5798 u48 48) u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2897,(R Z6775 u46 46),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 (R u53 Z3110 53) 57),Z7048,(R u65 Z30 65)⟩,⟨(R Z757 u111 111),Z4090,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1541 96),Z4951,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6102,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3422,Z7205,(R u65 Z219 65)⟩,⟨(R u68 Z1002 68),Z4298,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1736,(R (R Z5278 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2658,Z6322,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3637,Z7447,(R u65 Z422 65)⟩,⟨Z1172,Z4602,Z1172,Z1172⟩,⟨(R u117 Z1913 117),(R (R Z5688 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),Z6594,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z621,Z3840,(R Z7787 u46 46),Z621⟩,⟨(R u91 Z1386 91),(R Z4748 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2078 u112 112),(R (R Z5821 u48 48) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2928 57),Z6827,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 Z3199 128),Z7080,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z849 65),Z4134,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1587 96),(R (R Z5039 u48 48) u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6153 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩⟩,⟨⟨Z277,Z3475,Z7298,Z277⟩,⟨(R u117 Z1056 117),(R (R Z4396 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1794,(R (R Z5356 u48 48) u112 112),Z1794,Z1794⟩,⟨Z2681,(R Z6386 u46 46),Z2681,Z2681⟩⟩,⟨⟨(R Z490 u106 106),Z3696,(R Z7479 u46 46),(R Z490 u106 106)⟩,⟨Z1205,Z4644,Z1205,Z1205⟩,⟨Z1963,(R (R Z5725 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z6682,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z654,Z3878,Z654,Z654⟩,⟨(R u91 Z1424 91),(R Z4796 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2131 u106 106),(R (R Z5850 u48 48) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2949 57),(R Z6879 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u128 (R u96 Z3308 96) 128),(R Z7124 u46 46),(R u4 Z157 4)⟩,⟨Z901,Z4190,Z901,Z901⟩,⟨(R u96 Z1637 96),(R (R Z5108 u48 48) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z329,Z3538,Z7353,Z329⟩,⟨Z1100,Z4510,Z1100,Z1100⟩,⟨(R u4 Z1828 4),Z5405,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2714,Z6466,Z2714,Z2714⟩⟩,⟨⟨(R u91 Z538 91),Z3750,Z7576,(R u91 Z538 91)⟩,⟨(R u57 Z1242 57),(R (R Z4665 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z1982 47),(R (R (R Z5768 u48 48) u106 106) u112 112),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2836 117),Z6739,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z708,(R Z3987 u78 78),Z708,Z708⟩,⟨Z1469,(R (R (R Z4869 u48 48) u78 78) u112 112),Z1469,Z1469⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R u57 Z3000 57),(R Z6913 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3075 u64 64),Z6972,(R u1 Z15 1)⟩,⟨Z734,Z4052,Z734,Z734⟩,⟨Z1517,(R Z4902 u78 78),Z1517,Z1517⟩,⟨Z2256,Z6046,Z2256,Z2256⟩⟩,⟨⟨(R u1 Z182 1),Z3376,(R Z7184 u46 46),(R u1 Z182 1)⟩,⟨Z970,Z4270,Z970,Z970⟩,⟨(R u65 Z1698 65),Z5194,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6286,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z372 68),Z3593,Z7424,(R u68 Z372 68)⟩,⟨Z1137,(R Z4566 u106 106),Z1137,Z1137⟩,⟨(R u53 Z1879 53),(R (R Z5568 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6549,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3806,Z7733,(R u68 Z589 68)⟩,⟨Z1328,Z4724,Z1328,Z1328⟩,⟨(R Z2052 u48 48),Z5802,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u128 Z2905 128),Z6787,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 (R u117 Z3136 117) 121),Z7059,(R u65 Z34 65)⟩,⟨(R Z780 u48 48),(R (R Z4095 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1567,(R (R Z4995 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2328,Z6118,Z2328,Z2328⟩⟩,⟨⟨Z236,Z3428,Z7238,Z236⟩,⟨(R u68 Z1010 68),Z4310,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1760 u106 106),(R (R Z5294 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2665,(R Z6334 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R Z436 u89 89),Z3644,Z7453,(R Z436 u89 89)⟩,⟨Z1177,Z4616,Z1177,Z1177⟩,⟨Z1928,(R (R Z5692 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u53 Z2759 53),(R Z6614 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z638,Z3859,Z7806,Z638⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z4763 u78 78),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2082 u112 112),(R (R Z5838 u48 48) u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2932 121),Z6839,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u47 Z3230 47),Z7086,(R u68 (R u65 Z117 65) 68)⟩,⟨Z873,(R Z4150 u106 106),Z873,Z873⟩,⟨(R u91 Z1591 91),Z5044,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u47 Z2415 47),Z6170,(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨Z291,Z3493,(R Z7303 u46 46),Z291⟩,⟨(R u117 Z1064 117),Z4408,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1803,(R Z5376 u106 106),Z1803,Z1803⟩,⟨Z2693,Z6410,Z2693,Z2693⟩⟩,⟨⟨(R Z514 u27 27),Z3713,Z7502,(R Z514 u27 27)⟩,⟨Z1209,(R (R Z4652 u48 48) u112 112),Z1209,Z1209⟩,⟨Z1967,(R (R Z5735 u48 48) u112 112),Z1967,Z1967⟩,⟨(R u53 Z2807 53),Z6716,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,⟨(R u91 Z1429 91),(R Z4825 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R u57 Z2953 57),Z6889,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3321,Z7132,(R u68 Z162 68)⟩,⟨Z913,(R Z4214 u106 106),Z913,Z913⟩,⟨(R u96 Z1643 96),Z5134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6236,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z334,Z3547,Z7365,Z334⟩,⟨Z1110,Z4522,Z1110,Z1110⟩,⟨(R u4 Z1836 4),Z5411,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,(R Z6478 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z551 4),Z3775,Z7641,(R u4 Z551 4)⟩,⟨(R u57 Z1254 57),(R (R Z4669 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z1994 47),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u47 Z1994 47),(R u47 Z1994 47)⟩,⟨(R u117 Z2846 117),Z6746,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4001 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1473,(R Z4881 u78 78),Z1473,Z1473⟩,⟨Z2217,Z5982,Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z6923,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3089 128),(R Z6997 u46 46),(R u65 Z21 65)⟩,⟨Z743,Z4068,Z743,Z743⟩,⟨(R Z1526 u32 32),(R (R Z4914 u48 48) u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2268 u48 48),Z6062,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3385,Z7192,(R u65 Z202 65)⟩,⟨(R u4 Z980 4),(R (R Z4285 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1714,(R (R Z5228 u48 48) u112 112),Z1714,Z1714⟩,⟨Z2635,Z6306,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z379 68),Z3599,Z7432,(R u68 Z379 68)⟩,⟨Z1153,(R Z4578 u106 106),Z1153,Z1153⟩,⟨(R u53 Z1887 53),Z5581,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),(R Z6555 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z602,Z3828,(R Z7737 u46 46),Z602⟩,⟨(R Z1336 u89 89),Z4732,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z2057,Z5808,Z2057,Z2057⟩,⟨(R u57 Z2918 57),Z6794,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3158,Z7068,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z790 96),Z4106,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5022 u48 48) u112 112),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2345 u111 111),Z6129,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨Z249,Z3452,Z7251,Z249⟩,⟨(R u68 Z1016 68),Z4378,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1764 u106 106),Z5298,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2669,Z6354,Z2669,Z2669⟩⟩,⟨⟨Z456,Z3665,(R Z7457 u46 46),Z456⟩,⟨Z1181,(R (R Z4622 u48 48) u112 112),Z1181,Z1181⟩,⟨(R Z1946 u46 46),Z5699,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6638 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z644,Z3863,(R Z7828 u46 46),Z644⟩,⟨Z1409,(R (R (R Z4777 u48 48) u78 78) u112 112),Z1409,Z1409⟩,⟨(R u57 Z2091 57),(R (R Z5842 u48 48) u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2937 121),Z6846,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3263 u111 111),Z7107,(R u4 Z145 4)⟩,⟨Z882,(R (R Z4162 u48 48) u112 112),Z882,Z882⟩,⟨Z1595,Z5052,Z1595,Z1595⟩,⟨(R u47 Z2419 47),Z6186,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨Z304,Z3503,(R Z7328 u46 46),Z304⟩,⟨Z1070,(R Z4474 u106 106),Z1070,Z1070⟩,⟨Z1814,(R (R Z5397 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2701,Z6426,Z2701,Z2701⟩⟩,⟨⟨(R u91 Z522 91),Z3727,(R Z7518 u46 46),(R u91 Z522 91)⟩,⟨(R u96 Z1216 96),(R (R Z4657 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1971,Z5744,Z1971,Z1971⟩,⟨(R u53 Z2817 53),Z6725,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z669,Z3886,Z669,Z669⟩,⟨(R u96 Z1439 96),(R Z4846 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2160,Z5867,Z2160,Z2160⟩,⟨(R u121 Z2973 121),Z6896,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3333,Z7139,(R u68 Z166 68)⟩,⟨(R Z938 u27 27),Z4230,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5158 u48 48) u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2580,Z6250,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z341 4),Z3563,(R Z7384 u46 46),(R u4 Z341 4)⟩,⟨Z1119,Z4530,Z1119,Z1119⟩,⟨(R u68 Z1851 68),Z5417,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6497,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3782,Z7646,(R u4 Z560 4)⟩,⟨Z1291,Z4674,Z1291,Z1291⟩,⟨Z2009,(R Z5776 u106 106),Z2009,Z2009⟩,⟨Z2859,Z6755,Z2859,Z2859⟩⟩,⟨⟨Z716,(R (R Z4010 u78 78) u106 106),Z716,Z716⟩,⟨(R Z1495 u89 89),(R (R (R Z4885 u48 48) u78 78) u112 112),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2230,Z5994,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6933,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u91 Z3040 91) 121),Z6939,(R u1 Z8 1)⟩,⟨(R u47 Z721 47),(R (R (R Z4024 u48 48) u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1500,(R Z4890 u78 78),Z1500,Z1500⟩,⟨(R Z2240 u111 111),(R Z6013 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3352,(R Z7154 u46 46),(R u68 Z171 68)⟩,⟨(R u91 Z948 91),Z4246,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5175 u48 48) u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,Z6260,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z352 4),Z3581,Z7402,(R u4 Z352 4)⟩,⟨Z1126,Z4552,Z1126,Z1126⟩,⟨(R u68 Z1860 68),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6518 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3791,(R Z7683 u46 46),(R u68 Z574 68)⟩,⟨Z1305,Z4694,Z1305,Z1305⟩,⟨(R Z2025 u111 111),(R (R Z5789 u48 48) u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2883 u64 64),Z6770,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3097 128),Z7042,(R u65 Z26 65)⟩,⟨(R Z754 u111 111),(R Z4084 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1533,(R (R Z4945 u48 48) u112 112),Z1533,Z1533⟩,⟨(R (R Z2291 u106 106) u112 112),Z6082,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3415,(R Z7198 u46 46),(R u65 Z213 65)⟩,⟨(R u4 Z989 4),Z4291,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1729,Z5267,Z1729,Z1729⟩,⟨Z2646,Z6314,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3613,(R Z7440 u46 46),(R u1 Z398 1)⟩,⟨Z1163,(R (R Z4595 u48 48) u112 112),Z1163,Z1163⟩,⟨(R u117 Z1907 117),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6581,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z615,Z3835,(R Z7759 u46 46),Z615⟩,⟨(R u91 Z1373 91),(R (R (R Z4744 u48 48) u78 78) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2068,(R (R Z5818 u48 48) u112 112),Z2068,Z2068⟩,⟨(R u57 Z2925 57),Z6820,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3183 u46 46),Z7076,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z819 1),Z4122,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5036 u48 48) u112 112),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6146,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩⟩,⟨⟨Z270,Z3470,(R Z7274 u46 46),Z270⟩,⟨(R u53 Z1038 53),(R (R Z4393 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,Z5336,Z1789,Z1789⟩,⟨Z2678,Z6374,Z2678,Z2678⟩⟩,⟨⟨Z469,Z3689,Z7474,Z469⟩,⟨Z1195,Z4634,Z1195,Z1195⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R u117 Z2785 117),Z6666,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z649 u78 78),Z3875,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4793 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5847 u48 48) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z6865 u46 46),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u128 Z3301 128),Z7119,(R u4 Z154 4)⟩,⟨Z895,Z4182,Z895,Z895⟩,⟨(R u96 Z1634 96),(R (R Z5081 u48 48) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩⟩,⟨⟨Z322,Z3533,Z7341,Z322⟩,⟨Z1090,Z4498,Z1090,Z1090⟩,⟨(R u4 Z1822 4),(R (R Z5402 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z6454,Z2707,Z2707⟩⟩,⟨⟨(R u91 Z531 91),Z3738,(R Z7562 u46 46),(R u91 Z531 91)⟩,⟨(R u96 Z1226 96),(R (R Z4662 u48 48) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1976,(R Z5756 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2833 117),Z6734,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z705,(R Z3984 u78 78),Z705,Z705⟩,⟨Z1458,(R Z4856 u78 78),Z1458,Z1458⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨(R u121 Z2981 121),Z6907,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3072,Z6944,(R u1 Z12 1)⟩,⟨(R u47 Z725 47),(R Z4042 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1508,(R Z4895 u78 78),Z1508,Z1508⟩,⟨Z2246,Z6034,Z2246,Z2246⟩⟩,⟨⟨Z175,Z3359,Z7173,Z175⟩,⟨(R u91 Z958 91),Z4258,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1689 65),Z5184,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6274,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z366 68),Z3586,Z7414,(R u68 Z366 68)⟩,⟨Z1130,(R (R (R Z4562 u48 48) u106 106) u112 112),Z1130,Z1130⟩,⟨Z1865,Z5564,Z1865,Z1865⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3801,Z7703,(R u68 Z583 68)⟩,⟨Z1314,Z4716,Z1314,Z1314⟩,⟨(R Z2029 u111 111),(R (R Z5799 u48 48) u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u128 Z2902 128),Z6781,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u53 Z3116 53) 57),(R Z7049 u46 46),(R u65 Z31 65)⟩,⟨Z758,Z4092,Z758,Z758⟩,⟨Z1544,(R (R Z4972 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2295,Z6106,Z2295,Z2295⟩⟩,⟨⟨Z225,Z3424,Z7217,Z225⟩,⟨(R u68 Z1004 68),Z4302,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1739,(R (R Z5285 u48 48) u112 112),Z1739,Z1739⟩,⟨Z2660,Z6326,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z424 65),Z3639,Z7448,(R u65 Z424 65)⟩,⟨Z1174,Z4606,Z1174,Z1174⟩,⟨(R u117 Z1914 117),(R (R Z5689 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z6602,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z622,Z3841,Z7797,Z622⟩,⟨(R u91 Z1387 91),(R Z4750 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2079,(R (R Z5822 u48 48) u112 112),Z2079,Z2079⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u128 Z3200 128),Z7083,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z859 u89 89),Z4141,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u96 Z1588 96),(R (R Z5040 u48 48) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 Z2412 47),(R Z6154 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R Z279 u78 78),Z3488,Z7299,(R Z279 u78 78)⟩,⟨(R u117 Z1058 117),Z4398,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1796,(R (R Z5366 u48 48) u112 112),Z1796,Z1796⟩,⟨Z2683,Z6394,Z2683,Z2683⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3707,Z7481,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1206 u32 32),Z4646,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1964,(R (R Z5732 u48 48) u112 112),Z1964,Z1964⟩,⟨(R u117 Z2789 117),(R Z6694 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z655,Z3879,Z655,Z655⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4797 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2138,(R (R Z5851 u48 48) u112 112),Z2138,Z2138⟩,⟨(R u57 Z2950 57),Z6884,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u128 (R Z3311 u112 112) 128),Z7126,(R u4 Z158 4)⟩,⟨Z905,Z4198,Z905,Z905⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5113,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6220 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z330,Z3540,Z7356,Z330⟩,⟨Z1101,(R Z4514 u106 106),Z1101,Z1101⟩,⟨(R u4 Z1831 4),Z5407,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,Z6470,Z2715,Z2715⟩⟩,⟨⟨Z541,Z3754,Z7586,Z541⟩,⟨(R u57 Z1244 57),(R (R Z4666 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1984,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6740,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u47 Z709 47),(R Z3988 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1470,(R Z4870 u78 78),Z1470,Z1470⟩,⟨(R u47 Z2200 47),Z5970,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3001 57),Z6917,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3078 u64 64),Z6973,(R u1 Z16 1)⟩,⟨Z736,Z4054,Z736,Z736⟩,⟨Z1518,(R Z4903 u78 78),Z1518,Z1518⟩,⟨Z2258,Z6050,Z2258,Z2258⟩⟩,⟨⟨(R u1 Z186 1),Z3378,Z7186,(R u1 Z186 1)⟩,⟨(R u4 Z973 4),(R Z4274 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),(R (R Z5201 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6294,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z373 68),Z3594,Z7425,(R u68 Z373 68)⟩,⟨Z1146,(R Z4570 u106 106),Z1146,Z1146⟩,⟨(R u53 Z1881 53),(R (R Z5569 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2743 117),Z6550,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3823,Z7734,(R u68 Z590 68)⟩,⟨Z1330,Z4726,Z1330,Z1330⟩,⟨Z2053,Z5803,Z2053,Z2053⟩,⟨Z2908,Z6788,Z2908,Z2908⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u117 Z3142 117) 121),Z7061,Z35⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z4096 u48 48) u112 112),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1568,Z5003,Z1568,Z1568⟩,⟨Z2330,Z6121,Z2330,Z2330⟩⟩,⟨⟨Z242,Z3430,Z7248,Z242⟩,⟨(R u68 Z1012 68),Z4311,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1761,(R (R Z5295 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2666,(R Z6336 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z440,Z3647,Z7454,Z440⟩,⟨Z1178,Z4618,Z1178,Z1178⟩,⟨Z1931,Z5693,Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6622,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z639,Z3860,Z7810,Z639⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z4764 u78 78),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2083,(R (R Z5839 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6842,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u47 Z3231 47),Z7087,(R u68 (R u65 Z118 65) 68)⟩,⟨Z875,Z4154,Z875,Z875⟩,⟨(R u91 Z1592 91),Z5045,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2416 47),Z6174,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨Z301,Z3495,Z7305,Z301⟩,⟨(R u117 Z1065 117),Z4414,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1805,(R Z5381 u106 106),Z1805,Z1805⟩,⟨Z2694,Z6414,Z2694,Z2694⟩⟩,⟨⟨Z515,Z3715,Z7503,Z515⟩,⟨(R u96 Z1210 96),(R (R Z4654 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1968,(R (R Z5736 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u53 Z2808 53),Z6719,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z663,Z3883,Z663,Z663⟩,⟨(R u91 Z1430 91),(R (R (R Z4842 u48 48) u78 78) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2157 u46 46),Z5861,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),Z6890,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3323,(R Z7133 u46 46),(R u68 Z163 68)⟩,⟨Z914,Z4218,Z914,Z914⟩,⟨(R u96 Z1644 96),(R (R Z5141 u48 48) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3548,(R Z7366 u46 46),(R u4 Z335 4)⟩,⟨Z1113,Z4524,Z1113,Z1113⟩,⟨(R u4 Z1837 4),Z5412,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R Z6480 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3776,Z7643,(R u4 Z554 4)⟩,⟨(R Z1256 u27 27),(R (R Z4670 u48 48) u112 112),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u47 Z1995 47),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2847 117),Z6748,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z713,(R Z4002 u78 78),Z713,Z713⟩,⟨Z1475,(R Z4882 u78 78),Z1475,Z1475⟩,⟨Z2219,Z5986,Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z6928 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3090 128),Z7004,(R u65 Z22 65)⟩,⟨Z745,Z4074,Z745,Z745⟩,⟨(R u96 Z1527 96),Z4919,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2276,Z6066,Z2276,Z2276⟩⟩,⟨⟨(R u65 Z206 65),Z3386,Z7193,(R u65 Z206 65)⟩,⟨(R u4 Z982 4),(R (R Z4286 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1718,(R (R Z5251 u48 48) u112 112),Z1718,Z1718⟩,⟨Z2636,Z6309,Z2636,Z2636⟩⟩,⟨⟨Z384,Z3601,Z7434,Z384⟩,⟨Z1155,(R Z4587 u106 106),Z1155,Z1155⟩,⟨Z1893,Z5582,Z1893,Z1893⟩,⟨(R u117 Z2748 117),(R Z6556 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z603,Z3829,Z7739,Z603⟩,⟨(R Z1337 u89 89),(R Z4733 u78 78),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨Z2059,Z5811,Z2059,Z2059⟩,⟨(R u57 Z2919 57),Z6796,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3179 u46 46) u64 64),Z7070,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z792 96),Z4108,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5023,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2346,Z6130,Z2346,Z2346⟩⟩,⟨⟨Z250,Z3454,Z7252,Z250⟩,⟨Z1018,(R Z4381 u106 106),Z1018,Z1018⟩,⟨Z1765,Z5307,Z1765,Z1765⟩,⟨Z2670,Z6358,Z2670,Z2670⟩⟩,⟨⟨Z459,Z3674,Z7459,Z459⟩,⟨Z1182,(R (R Z4623 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z1948 u46 46),Z5706,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),Z6646,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z645,Z3866,(R Z7833 u46 46),Z645⟩,⟨Z1410,(R Z4780 u78 78),Z1410,Z1410⟩,⟨(R u57 Z2093 57),(R (R Z5843 u48 48) u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),Z6850,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u128 Z3292 128),Z7108,(R u4 Z147 4)⟩,⟨Z885,Z4166,Z885,Z885⟩,⟨(R u91 Z1596 91),Z5055,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u47 Z2420 47),Z6190,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨Z306,Z3505,Z7330,Z306⟩,⟨Z1076,Z4478,Z1076,Z1076⟩,⟨Z1815,(R (R Z5398 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2703,(R Z6434 u46 46),Z2703,Z2703⟩⟩,⟨⟨Z523,Z3729,Z7520,Z523⟩,⟨(R u96 Z1217 96),(R (R Z4658 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1972,Z5746,Z1972,Z1972⟩,⟨(R u53 Z2818 53),Z6726,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z675 u46 46),Z3907,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1447,(R (R (R Z4852 u48 48) u78 78) u112 112),Z1447,Z1447⟩,⟨(R Z2161 u46 46),Z5868,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2974 121),(R Z6897 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3337,Z7140,(R u68 Z167 68)⟩,⟨Z940,Z4234,Z940,Z940⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5165 u48 48) u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2581,Z6253,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z345 4),Z3566,(R Z7388 u46 46),(R u4 Z345 4)⟩,⟨Z1122,Z4534,Z1122,Z1122⟩,⟨(R u68 Z1853 68),(R (R Z5525 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6502,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3784,(R Z7648 u46 46),(R u4 Z561 4)⟩,⟨Z1296,Z4676,Z1296,Z1296⟩,⟨Z2010,(R Z5779 u106 106),Z2010,Z2010⟩,⟨Z2865,(R Z6760 u46 46),Z2865,Z2865⟩⟩,⟨⟨Z717,(R Z4018 u78 78),Z717,Z717⟩,⟨(R Z1496 u89 89),(R (R (R Z4886 u48 48) u78 78) u112 112),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2236 u111 111),Z5998,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3036 121),Z6934,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40725 ok40725)
