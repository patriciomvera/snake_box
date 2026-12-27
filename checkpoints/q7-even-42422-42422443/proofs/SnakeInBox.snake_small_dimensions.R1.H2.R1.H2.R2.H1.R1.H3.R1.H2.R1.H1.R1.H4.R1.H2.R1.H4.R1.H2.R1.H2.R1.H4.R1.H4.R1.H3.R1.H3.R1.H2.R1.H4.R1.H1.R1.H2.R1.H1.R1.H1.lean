import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s30107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 8191210140627843104910) (lf 1035953265466703879) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 1022401787203895308) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 8191029986742780477454) (lf 14967070879) (lf 14967070879))) (node (node (lf 1384601) (lf 3547567) (lf 1384601) (lf 1384601)) (node (lf 15637749927) (lf 17046945918) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 1022438071759241238) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 7674701301061115166742) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 126455514972206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 127558583877668) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584210991) (lf 8191345248612301635616) (lf 7584210991) (lf 7584210991))) (node (node (lf 1270064574753816586) (lf 1008905281503756340) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 93696104730988573316399126) (lf 139650460008506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 127558584139844) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 8117450199120411656248) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 17046683653) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 1022435872064864268) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 8117459183229922230286) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13624270987) (lf 3342673) (lf 13624270987) (lf 13624270987)) (node (lf 11745452195) (lf 7896044227642150830124) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 127558583795738) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461608) (lf 8117459189826991996954) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 117659824472116) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 8191246171619522560036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073901723) (lf 139646432886791) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 1144037459110920276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123159866572952) (lf 127558584238160) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693419988264583256) (lf 8117504244514963456060) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1613957) (lf 3457325) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 981883685417205812) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1022425976594284558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101305041) (lf 7674584206371291693076) (lf 15101305041) (lf 15101305041))) (node (node (lf 1215980696489771014) (lf 3391835) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1130507970812559392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 8117315077937450762272) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118208171548823) (lf 1294469) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 1008908577555300406) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 1022438074040942648) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 8191237165519779430438) (lf 974965) (lf 974965))) (node (node (lf 14832378005) (lf 117656804573268) (lf 14832378005) (lf 14832378005)) (node (lf 12685107373) (lf 1144031961552978006) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 8191020978444014092300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902398014) (lf 8117540284307098763344) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 335889) (lf 3227961) (lf 335889) (lf 335889)) (node (lf 127005338427555) (lf 1080981568917209174) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 1130517865612050452) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3424613) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994343) (lf 837765196256067630) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040648847) (lf 1022439171941974048) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 8191201133424225517600) (lf 1941613) (lf 1941613))) (node (node (lf 5972959257) (lf 95661135872007) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 16107044918) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 127558584074300) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 8191210149419573297200) (lf 2023603) (lf 2023603))) (node (node (lf 105014166282391) (lf 1026938371845161046) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325103) (lf 9371981942711529554020) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 7231952416195958210572) (lf 53332690034775) (lf 53332690034775)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3277077) (lf 155655) (lf 155655)) (node (lf 158331889188880) (lf 15436128358) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548473) (lf 1022407284762116108) (lf 1548473) (lf 1548473)) (node (lf 140202699579551) (lf 7674566188674247294990) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 12416589993) (lf 9371729710346070769708) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1022405086678351898) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266394278) (lf 8191246163922941165590) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 139649654702126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 1022421580158320678) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 8191147092427720228900) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671579275) (lf 98964972961844) (lf 10671579275) (lf 10671579275)) (node (lf 66524279136297) (lf 119860458373196) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865689) (lf 999907975571947590) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147447) (lf 8191291218610912624696) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 3277089) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 783720903766032428) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1130525561656688652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 8117540248023215046670) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 963864884029325356) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1022408385615937568) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992018976014504) (lf 8191345245313766752282) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686383) (lf 9371927873127721943092) (lf 16174686383) (lf 16174686383)) (node (lf 6107586627) (lf 1022435874480783408) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 8191147093527231856678) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805797013) (lf 12482723845) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 15435874388) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 1022439175700070488) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988130136120) (lf 8191246185913173721150) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 319495) (lf 3522863) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 126454441230390) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 127558583697422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101272225) (lf 7674674278363839266836) (lf 15101272225) (lf 15101272225))) (node (node (lf 96217938927759) (lf 3539291) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 11543707692) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989003) (lf 891800693793931296) (lf 14966989003) (lf 14966989003)) (node (lf 1941707) (lf 8117360113933724549152) (lf 1941707) (lf 1941707))) (node (node (lf 963853893275631750) (lf 810742494416699399) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824099) (lf 13690830902) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 127558584041528) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 8191291208715307974694) (lf 974931) (lf 974931))) (node (node (lf 12684796045) (lf 125351037140999) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 125358956118106) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 7674566187574735667212) (lf 1810525) (lf 1810525)) (node (lf 17114587327) (lf 1044956073788407888) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 598057) (lf 3391803) (lf 598057) (lf 598057)) (node (lf 1035923583082487942) (lf 1008926173902405722) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 1130525562193559572) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 8191075027137100775446) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 963865983540953134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074081079438) (lf 138004279853088) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315693645) (lf 8191210140623480274976) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393367) (lf 981880385338818606) (lf 12416393367) (lf 12416393367)) (node (lf 9002839869819446395028) (lf 112162668904506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 972881979761164350) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 8191327243009885143088) (lf 1859795) (lf 1859795))) (node (node (lf 105014032031895) (lf 14362001415) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325167) (lf 131956831289446) (lf 17114325167) (lf 17114325167)) (node (lf 1576329145255452758) (lf 7674692288364302270476) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3227913)))) (node (node (node (node (lf 286731) (lf 3211543) (lf 286731) (lf 286731)) (node (lf 1297089471455625232) (lf 1144040758250029158) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 1022418279878557708) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051161) (lf 8117306060842591354894) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 2885902347) (lf 3342663) (lf 2885902347) (lf 2885902347)) (node (lf 3154485291) (lf 8486313016404165951532) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 1022420479841370138) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 8117540252421261557782) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 9371783757939645825076) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101206673) (lf 1022438072832983078) (lf 15101206673) (lf 15101206673)) (node (lf 1958119) (lf 7674674287159932289060) (lf 1958119) (lf 1958119))) (node (node (lf 14698111123) (lf 1144013270325116980) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 131955086458956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 972891875365814352) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 1044956072177795128) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 810743601041932334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 720654012348891150) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 1044957168870866958) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 11543412780) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1130500274231050272) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 6936714450018637217824) (lf 892971) (lf 892971))) (node (node (lf 12147925139) (lf 98966650789940) (lf 12147925139) (lf 12147925139)) (node (lf 16174686377) (lf 9371972909123995729972) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 1022420481854636088) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 8191183122324250886182) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403094669) (lf 1144016568389681159) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 17046683732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 1022439175968505948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089211) (lf 1044949475510583358) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 1008918477321011276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 1022407285298987028) (lf 15503794375) (lf 15503794375)) (node (lf 827491) (lf 8117414150532183326740) (lf 827491) (lf 827491))) (node (node (lf 10671480971) (lf 3318163) (lf 10671480971) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 9371756733043346669614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382927) (lf 1130517866417356832) (lf 14027382927) (lf 14027382927)) (node (lf 1958091) (lf 7674674284960909033504) (lf 1958091) (lf 1958091))) (node (node (lf 1677910037) (lf 11543085061) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 14362001462) (lf 33538930286613) (lf 33538930286613)) (node (lf 65427317923927) (lf 1022425979681292348) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023669) (lf 8191345251910836518950) (lf 2023669) (lf 2023669))) (node (node (lf 846764701211852940) (lf 131948912214023) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685058221) (lf 139652607492186) (lf 12685058221) (lf 12685058221)) (node (lf 53332555767885) (lf 6789140486433576091660) (lf 53332555767885) (lf 53332555767885)) (node (lf 1974497) (lf 1044957174105358428) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1384583) (lf 3178813) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 15033679968) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022413882503069718) (lf 14027399365) (lf 14027399365)) (node (lf 130307497435301) (lf 8117315072439892623382) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456911) (lf 3391851) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510351) (lf 963865985822670894) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1022420480512458788) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 8191246169420499304480) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877013) (lf 11678048302) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930791) (lf 119859250413626) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1130525565012131902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 7231970454783723536440) (lf 2007157) (lf 2007157))) (node (node (lf 122608365592731) (lf 14630821978) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866527) (lf 139654083887216) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321431) (lf 8191246158425383026700) (lf 15101321431) (lf 15101321431)) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 16107233392) (lf 15100813471) (lf 15100813471)) (node (lf 855787295642878112) (lf 1022424876948422668) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690018337) (lf 8191147080333092323342) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11476770955) (lf 3178833) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 837764092583657516) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 972862188551864346) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 1044957169407737878) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 12080283700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353741) (lf 1022418282294476848) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958063) (lf 7674692301558441803812) (lf 1958063) (lf 1958063))) (node (node (lf 102815008776339) (lf 119855827861558) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 1144031961552699476) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 1022438075651555408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 8117423179721670639676) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 3309861) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 1144009973467955246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1022413881966198798) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 6789122476433113088020) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13758505101) (lf 3211609) (lf 13758505101) (lf 13758505101)) (node (lf 90673421238059478307651620) (lf 9371909854331165917228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1022420480244023328) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 6789149504627947126816) (lf 909355) (lf 909355))) (node (node (lf 10256632912558071889926) (lf 117658348478550) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3691421747) (lf 12080578612) (lf 3691421747) (lf 3691421747)) (node (lf 51132995625029) (lf 1022431476971077688) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175145137) (lf 7674701309857208188966) (lf 16175145137) (lf 16175145137))) (node (node (lf 14832328845) (lf 13690830853) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350219) (lf 5903597691702104670220) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826975096895) (lf 1044957172092092478) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 204807) (lf 3408183) (lf 204807) (lf 204807)) (node (lf 30239724199971) (lf 10604183636) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503909063) (lf 1022420479438716948) (lf 15503909063) (lf 15503909063)) (node (lf 1876195) (lf 8117261029244364079126) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3490145) (lf 1140973581) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 95665565122606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939847) (lf 990879885596262432) (lf 14966939847) (lf 14966939847)) (node (lf 2056395) (lf 7010609512704666730528) (lf 2056395) (lf 2056395))) (node (node (lf 2214797333) (lf 1144008872278605868) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 15301640246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 1022435875286089788) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 1044936280431329328) (lf 2007219) (lf 2007219))) (node (node (lf 990895282853150860) (lf 688135) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216705583) (lf 15033368672) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 8191102043237306908684) (lf 14832853197) (lf 14832853197)) (lf 3227907))) (node (node (node (lf 1646725) (lf 3309885) (lf 1646725) (lf 1646725)) (node (lf 3825606697) (lf 15436333158) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1022425977131155478) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 7969822184643240591382) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027071633) (lf 3408241) (lf 14027071633) (lf 14027071633)) (node (lf 131403519221903) (lf 123156980039726) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418129) (lf 1022425978070679588) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906480301) (lf 1044949473497317408) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 98964972421172) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 126456320278586) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061472918) (lf 1022435875822960708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 7674701319752812838968) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592719) (lf 1026943869403299936) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819341473) (lf 15571116155) (lf 12819341473) (lf 12819341473)) (node (lf 14967070935) (lf 8117540246923703418892) (lf 14967070935) (lf 14967070935)) (lf 3293453))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 15301640197) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 720652912837263372) (lf 1564849) (lf 1564849)) (node (lf 140202699612319) (lf 1044917586451677198) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1646745) (lf 3391811) (lf 1646745) (lf 1646745)) (node (lf 11879653541) (lf 783720896786710572) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 1022439171270885398) (lf 5167996939) (lf 5167996939)) (node (lf 131407277777063) (lf 8117423158830949711894) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 131953073193006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 1022413883576811558) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735143) (lf 1044956070567182368) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270064576834265106) (lf 1008905279020367879) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1515577) (lf 963882476215369804) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022431477910601798) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 8191246182614638837816) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624713411) (lf 990868890479984652) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1044943974731137038) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476885643) (lf 3375445) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 738678306463055904) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 8117504225823265783834) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 9371909858729212428340) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1022431476434206768) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792661942320) (lf 7969930278730879074340) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 120409073868947) (lf 139647037456438) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 1035953265466703956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 990910671921840216) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583224) (lf 8117540273311982485564) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 12080889908) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 1022431474152505358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101304993) (lf 8117306064141126238228) (lf 15101304993) (lf 15101304993))) (node (node (lf 9961448974183116652550) (lf 3440987) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915728511141) (lf 126455380754476) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 882793494539173920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 8191102054232423186464) (lf 1958125) (lf 1958125))) (node (node (lf 118208171532435) (lf 1294343) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 102262634922038) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 999900278990553144) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 8191246172719034187814) (lf 958563) (lf 958563))) (node (node (lf 12684894349) (lf 123151745449991) (lf 12684894349) (lf 12684894349)) (node (lf 1548475) (lf 139652339056726) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029609626) (lf 7969669056758351577100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544365527102) (lf 8191327260602071187536) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598033) (lf 3277113) (lf 598033) (lf 598033)) (node (lf 783718705347707014) (lf 117658348355670) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 1022435872601735188) (lf 5436416069) (lf 5436416069)) (node (lf 64328208785445) (lf 7674566193072293806102) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 26941189316623) (lf 102266258800686) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 1130525562998865952) (lf 16040845455) (lf 16040845455)) (node (lf 7584194661) (lf 7674701306558673305632) (lf 7584194661) (lf 7584194661))) (node (node (lf 5973155865) (lf 95666571755566) (lf 5973155865) (lf 5973155865)) (node (lf 6936804533563976614036) (lf 983094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1022424880303865918) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 7969930285327948841008) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326807) (lf 1080981567373705302) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325087) (lf 131956697071716) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701915) (lf 7969822179145682452492) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3293461) (lf 286727) (lf 286727)) (node (lf 1297089471455625232) (lf 15435874311) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685025441) (lf 1022408384273760268) (lf 12685025441) (lf 12685025441)) (node (lf 17114587295) (lf 7969714093854136991758) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 15637815465) (lf 7527082324569524437036) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1130491477735243802) (lf 13758980291) (lf 13758980291)) (node (lf 8781695141208057757862) (lf 8117504223624242528278) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3422773267) (lf 3539315) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959233624260750) (lf 12080037940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 1022424878693253158) (lf 15101206729) (lf 15101206729)) (node (lf 1974511) (lf 1044931881579446308) (lf 1974511) (lf 1974511))) (node (node (lf 12550660251) (lf 12080021509) (lf 12550660251) (lf 12550660251)) (node (lf 66524279136281) (lf 123158993305676) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 1022439174492110918) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800679) (lf 8117540271112959230008) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3293473) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 94568603631660) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 127558583681036) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 1044953870335934478) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 42334217707533) (lf 3490133) (lf 42334217707533) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 1008900880974118956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1130494776672829472) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 1044956070164529178) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879686313) (lf 123157382692916) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 1022438073504071728) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 1044931881713664038) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805797005) (lf 12483338298) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 16107044948) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130525566756962392) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 7969930293024530235454) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 1294390) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1022399588717477908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101206689) (lf 7969822183543728963604) (lf 15101206689) (lf 15101206689))) (node (node (lf 10671497359) (lf 3195229) (lf 10671497359) (lf 10671497359)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 1022425977802244128) (lf 14027415695) (lf 14027415695)) (node (lf 1941675) (lf 8191147090228696973344) (lf 1941675) (lf 1941675))) (node (node (lf 963857191877664902) (lf 810742499986800684) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550824083) (lf 123151745450038) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 855787289937690684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 1044949473899970598) (lf 811091) (lf 811091))) (node (node (lf 14832279693) (lf 126450682986501) (lf 14832279693) (lf 14832279693)) (node (lf 12685058221) (lf 126458467762266) (lf 12685058221) (lf 12685058221)) (node (lf 53332555817045) (lf 7969714092754625363980) (lf 53332555817045) (lf 53332555817045)) (node (lf 9408965512754617893054) (lf 8191345279398627213400) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 1080983767940464730) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 127558583746580) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132933) (lf 8117306065240637866006) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 95665565368366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065159822) (lf 1022408385884373028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693613) (lf 8117450185926272122912) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877015) (lf 11677319173) (lf 14563877015) (lf 14563877015)) (node (lf 9002857884217955877012) (lf 1008908577555513402) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1022435875420307518) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 8191345257408394657840) (lf 1859763) (lf 1859763))) (node (node (lf 122606218076311) (lf 14362402902) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 15436021862) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195735) (lf 7969840193544191967244) (lf 123710025195735) (lf 123710025195735)) (lf 3260681)))) (node (node (node (node (lf 548875) (lf 3227927) (lf 548875) (lf 548875)) (node (lf 1297089471455625232) (lf 16107044869) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515697) (lf 1022420478901846028) (lf 1515697) (lf 1515697)) (node (lf 53332690051153) (lf 8117315068041846112270) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 5033385995) (lf 3375437) (lf 5033385995) (lf 5033385995)) (node (lf 3959791659) (lf 8855247897879028072492) (lf 3959791659) (lf 3959791659)) (node (lf 1794251) (lf 1022424877887946778) (lf 1794251) (lf 1794251)) (node (lf 128108608659657) (lf 8191327228716233981974) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688721) (lf 1008905279020630068) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948497) (lf 1022439172344627238) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 7969822192339821985828) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 1144013270459334708) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 13691191372) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 1022435876628267088) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 1044957171689439288) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 106501) (lf 3195173) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 95668115259438) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1022405085873045518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 7969669061156398088212) (lf 15101321433) (lf 15101321433))) (node (node (lf 11610988683) (lf 3473751) (lf 11610988683) (lf 11610988683)) (node (lf 33538393350157) (lf 8043744281021662281772) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 828750299010629664) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 7674584212968361459744) (lf 909411) (lf 909411))) (node (node (lf 12147957909) (lf 10603642887) (lf 12147957909) (lf 12147957909)) (node (lf 16174686353) (lf 126455917625396) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 855785090914435128) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 1044936279760240678) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684845205) (lf 963882479503720524) (lf 12684845205) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 8265123247394833252438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357895706) (lf 1130525567025397852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056411) (lf 8117540274411494113342) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 13691502668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 1022408384810631188) (lf 14430036163) (lf 14430036163)) (node (lf 843875) (lf 8191210134026410508308) (lf 843875) (lf 843875))) (node (node (lf 11745353871) (lf 3375457) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 837765192095285294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845521) (lf 972865487086747680) (lf 16040845521) (lf 16040845521)) (node (lf 1958059) (lf 7969822190140798730272) (lf 1958059) (lf 1958059))) (node (node (lf 2214797335) (lf 11543814188) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 1144031961552699446) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1022431477239513148) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 1044956070969835558) (lf 2056437) (lf 2056437))) (node (node (lf 990879889287708812) (lf 9060679764) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 1567305453124878412) (lf 7674584201973245181964) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 17047617760))) (node (node (node (lf 1646727) (lf 3195197) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 1144037461258649696) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1022418280549646358) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 8191102048734865047574) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14026940559) (lf 3457387) (lf 14026940559) (lf 14026940559)) (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395977) (lf 855774095798157348) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177901) (lf 7969930276531855818784) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930775) (lf 123157785346106) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 127558584090686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 7674692312553558081592) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014031999119) (lf 14630838362) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 17046683768) (lf 140200551768223) (lf 140200551768223)) (node (lf 123710025162911) (lf 7969930265536739541004) (lf 123710025162911) (lf 123710025162911)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 1089656) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 8117396132835138928654) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 11611234467) (lf 11543167020) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1022435873004388378) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 8117288053041151606810) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 1144013269855010868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085556881) (lf 1022420481317765168) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 8117414159328276348964) (lf 1974385) (lf 1974385))) (node (node (lf 120407194820755) (lf 1089590) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 14630469716) (lf 34638710399003) (lf 34638710399003)) (node (lf 123159866687640) (lf 1130524466708447312) (lf 123159866687640) (lf 123159866687640)) (node (lf 16577781975) (lf 8191210156016643063868) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3227943) (lf 1155205) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 98966650142772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 1022418280012775438) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 6936696429023057936404) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13758734477) (lf 3227993) (lf 13758734477) (lf 13758734477)) (node (lf 90673421184014633310388236) (lf 119858310889516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629901) (lf 1130506871300915232) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 7010510433512864399392) (lf 811083) (lf 811083))) (node (node (lf 10256777027746147745798) (lf 119857371734106) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1130517868027969592) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 7969849215037097885734) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832607387) (lf 13691297868) (lf 14832607387) (lf 14832607387)) (node (lf 1423171021246464044) (lf 126458199326806) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610379350171) (lf 6493893502061884063756) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826438225983) (lf 1044949475913236548) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 335879) (lf 3424567) (lf 335879) (lf 335879)) (node (lf 56628540203047) (lf 1294420) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 855765299705135124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 8191048005539336503318) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3514795) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488437388) (lf 11677384750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 1022438072430329888) (lf 13624729743) (lf 13624729743)) (node (lf 2056363) (lf 7674692299359418548256) (lf 2056363) (lf 2056363))) (node (node (lf 3825410069) (lf 1144008871808172039) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 126451891093558) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 990895278759051324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 8117414165925346115632) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615255) (lf 1106004) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 1144037459111116896) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 7674638245168773726220) (lf 15101305037) (lf 15101305037)) (lf 3260675))) (node (node (node (lf 1253521) (lf 3162431) (lf 1253521) (lf 1253521)) (node (lf 11342766245) (lf 16107421808) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1022431474689376278) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 8117396137233185439766) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3441009) (lf 14027202705) (lf 14027202705)) (node (lf 96218744414351) (lf 125356003328046) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 1022431475628900388) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8117540257918819696672) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707987) (lf 98964972666932) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 131953878499386) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 990899676805562436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8117423177522647384120) (lf 7852564533) (lf 7852564533))) (node (node (lf 7010483411371519295630) (lf 1080987064797626464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 1022395190134030348) (lf 1564861) (lf 1564861)) (node (lf 140202699612375) (lf 8191345237617185357836) (lf 140202699612375) (lf 140202699612375)) (lf 3326221))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 8191210140077751713934) (lf 15301910628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564833) (lf 1022405085738827788) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 8117261024846317568014) (lf 17114587351) (lf 17114587351))) (node (node (lf 1646761) (lf 3490115) (lf 1646761) (lf 1646761)) (node (lf 12416524453) (lf 6862972516317008347180) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1130525562327777302) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 8191210135125922136086) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3422724115) (lf 3424627) (lf 3422724115) (lf 3422724115)) (node (lf 8781442908838841073806) (lf 11677925422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1022418281623388198) (lf 14027432137) (lf 14027432137)) (node (lf 7449927727) (lf 8117315080136474017828) (lf 7449927727) (lf 7449927727))) (node (node (lf 1270064576834265098) (lf 1035926879268028468) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 31339772813337) (lf 13690896460) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769429) (lf 1022435875957178438) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 7969930289725995352120) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204363) (lf 3211553) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1022438071088152588) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 7969930266636251168782) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624369291) (lf 3391829) (lf 13624369291) (lf 13624369291)) (node (lf 11745452171) (lf 9371783753541599313964) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1022407286104293408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 8117540254620284813338) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 8265123228703135580212) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 1130517867491098672) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792527724592) (lf 8191327236412815376420) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 120409073868939) (lf 963872583899070522) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 125352379449428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 1022438076188426328) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466033208) (lf 8191327249606954909756) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3440943) (lf 122887) (lf 122887)) (node (lf 125906229436579) (lf 1144013272002838580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1022435872199081998) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 8191102047635353419796) (lf 15101272273) (lf 15101272273))) (node (node (lf 1215997189231337478) (lf 3473755) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 97318390243469) (lf 9371981911925203976236) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1022424878290599968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 7674638256163890004000) (lf 1941731) (lf 1941731))) (node (node (lf 711652314142883974) (lf 1294471) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 12482723894) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 1022439173552586808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 7969930279830390702118) (lf 958547) (lf 958547))) (node (node (lf 14832377997) (lf 123154362794068) (lf 14832377997) (lf 14832377997)) (node (lf 103916399665325) (lf 8412724223781565628506) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224362949183415074970) (lf 8191029985643268849676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457101795695841518534718) (lf 1044953874765119568) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335897) (lf 3309881) (lf 335897) (lf 335897)) (node (lf 8486285992611741450374) (lf 14362591318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 990873288526495764) (lf 5973286981) (lf 5973286981)) (node (lf 13134604257418382426180) (lf 7969714098252183502870) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 5435957261) (lf 3506533) (lf 5435957261) (lf 5435957261)) (node (lf 34637904994319) (lf 9371783754641110941742) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159878) (lf 127554087051296) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194637) (lf 7969849211738563002400) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893333) (lf 837765192095219719) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759972) (lf 139646433427510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1022431477373730878) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 8117504237917893689392) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326799) (lf 117656804851798) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 15301804132) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 8117396131735627300876) (lf 69825498701911) (lf 69825498701911)) (lf 3178761)))) (node (node (node (node (lf 548871) (lf 3326229) (lf 548871) (lf 548871)) (node (lf 158336117121048) (lf 15436144742) (lf 158336117121048) (lf 158336117121048)) (node (lf 1548465) (lf 1022413881831981068) (lf 1548465) (lf 1548465)) (node (lf 9371954918371161194654) (lf 8117288046444081840142) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1812045835) (lf 3211591) (lf 1812045835) (lf 1812045835)) (node (lf 15637881001) (lf 810742496564248620) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1022408385213284378) (lf 14698520779) (lf 14698520779)) (node (lf 9076843046387410583718) (lf 8191291199919214952470) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 1144013269854765108) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1022425978204897318) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 6936804524210208047140) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698143899) (lf 12080685108) (lf 14698143899) (lf 14698143899)) (node (lf 66524279119897) (lf 125358016593996) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769369) (lf 999907977182560326) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 8191327247407931654200) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3326241) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 11544018988) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 1022398488803180558) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321437) (lf 8191345238716696985614) (lf 15101321437) (lf 15101321437))) (node (node (lf 9887652990688889487364) (lf 3359063) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 1035922479140995116) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 792721501991600160) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 6125057710773940551712) (lf 893027) (lf 893027))) (node (node (lf 10182981059645284720644) (lf 3539327) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879686289) (lf 9371954894725486215220) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1022439173015715888) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 7674674288259443916838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684894363) (lf 12482723847) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 983124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 127557845147736) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 8117504245614475083838) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3211569) (lf 1171591) (lf 1171591)) (node (lf 6641602578041397330052) (lf 12483543098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512067) (lf 1022405086275698708) (lf 13490512067) (lf 13490512067)) (node (lf 8302034753247350751392) (lf 8117396136133673811988) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11745239183) (lf 3162463) (lf 11745239183) (lf 11745239183)) (node (lf 103915460010125) (lf 810743594062610478) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966988999) (lf 936836690067718176) (lf 14966988999) (lf 14966988999)) (node (lf 1958115) (lf 6936804522011184791584) (lf 1958115) (lf 1958115))) (node (node (lf 963857191810515078) (lf 918828887084204039) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 688182) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1022421581634715708) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 8117540261217354580006) (lf 811059) (lf 811059))) (node (node (lf 14832607381) (lf 126450682986503) (lf 14832607381) (lf 14832607381)) (node (lf 1548469) (lf 131956025983066) (lf 1548469) (lf 1548469)) (node (lf 53332555817037) (lf 8117288045344570212364) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089201) (lf 1044956074325278808) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1187975) (lf 3473723) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 14631026778) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1022405086409916438) (lf 14564270279) (lf 14564270279)) (node (lf 130307766132901) (lf 8191093041535610290198) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3457383) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 11677630510) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065127054) (lf 1022413883442593828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315497005) (lf 8191237162221244547104) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780629) (lf 11678031918) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424645268) (lf 12482936890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 990896378270679102) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1044956071640924208) (lf 1728691) (lf 1728691))) (node (node (lf 105014032031887) (lf 1144031962022789206) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911243935) (lf 139653412798566) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101321435) (lf 8191201122429109239820) (lf 15101321435) (lf 15101321435)) (lf 3293449)))) (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 1319071) (lf 16107217008) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 855760901658624012) (lf 1515681) (lf 1515681)) (node (lf 53332690051105) (lf 7674638246268285353998) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 98967589650476) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 1022431474957811738) (lf 1663115) (lf 1663115)) (node (lf 128108608659625) (lf 8191345243114743496726) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 1026919677798547508) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 1130525563401519142) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089199) (lf 8117396144929766834212) (lf 2089199) (lf 2089199))) (node (node (lf 14698111115) (lf 102258474139655) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 139651667968076) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 1130522267685158992) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 7674701321951836094524) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 1035923582410866734) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904068) (lf 1022407284896333838) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025179297) (lf 8191029990041315360788) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13758472331) (lf 3490135) (lf 13758472331) (lf 13758472331)) (node (lf 59927477755949) (lf 963864886311043116) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323533) (lf 1022418281220735008) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007727) (lf 7969732118148251156512) (lf 1007727) (lf 1007727))) (node (node (lf 810731505810817156) (lf 102265185058823) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8855234388183685070992) (lf 9371981916323250487348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972369477) (lf 1022424879901212728) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057660081) (lf 8117414160427787976742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832328853) (lf 1008918475643289676) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584816600607743361050) (lf 127558584336476) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056379) (lf 8191327250706466537534) (lf 2056379) (lf 2056379)))) (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 117658348077140) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503777987) (lf 1022413882368851988) (lf 15503777987) (lf 15503777987)) (node (lf 811075) (lf 8191246162823429537812) (lf 811075) (lf 811075))) (node (node (lf 6420178585566483398790) (lf 3440993) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 95663149203502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988943) (lf 1022435873407041568) (lf 14966988943) (lf 14966988943)) (node (lf 1859787) (lf 8117396142730743578656) (lf 1859787) (lf 1859787))) (node (node (lf 3825410071) (lf 11543085063) (lf 3825410071) (lf 3825410071)) (node (lf 64325255864341) (lf 14630469686) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130517868296405052) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 1044957170481479718) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853200020) (lf 688133) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638576148527) (lf 126458870415456) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890977997) (lf 8191093036038052151308) (lf 123709890977997) (lf 123709890977997)) (lf 3162371))) (node (node (node (lf 1253509) (lf 3244349) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 15302115428) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022420479572934678) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 8191147084731138834454) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221927) (lf 119858445107246) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 1022421580024102948) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676941) (lf 8117504229121800667168) (lf 15906676941) (lf 15906676941))) (node (node (lf 14564139161) (lf 1144009971319816199) (lf 14564139161) (lf 14564139161)) (node (lf 65425170178103) (lf 125356808634426) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571222) (lf 1022425980218163268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 7969840217733447778360) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 1144034161046044762) (lf 122606218043535) (lf 122606218043535)) (node (lf 1144019321196232862) (lf 124807724097604) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114603743) (lf 8117504218126684389388) (lf 17114603743) (lf 17114603743)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 1843361) (lf 1106040) (lf 1843361) (lf 1843361)) (node (lf 5570601027) (lf 1022431474018287628) (lf 5570601027) (lf 5570601027)) (node (lf 53332555800657) (lf 8117414147233648443406) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10403045515) (lf 3244369) (lf 10403045515) (lf 10403045515)) (node (lf 12550774955) (lf 1144008871808253996) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 1022438072027676698) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388457) (lf 8191102050933888303130) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795094032) (lf 8043744285419708792884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 855780692867924016) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662171728) (lf 8191201135623248773156) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 102815008776331) (lf 1105974) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064422427) (lf 1026943867054456916) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311374549144) (lf 1022439175163199568) (lf 119311374549144) (lf 119311374549144)) (node (lf 139654554501334) (lf 8191246184813662093372) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1220741) (lf 3260711) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 837768497341087796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 918844288368394372) (lf 1022420479036063758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305049) (lf 7674566191972782178324) (lf 15101305049) (lf 15101305049))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 9371927868729675431980) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 855771896774901792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 7674593220167616217120) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 131951999639664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 102260219002934) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076869) (lf 972878681226281016) (lf 51133264076869) (lf 51133264076869)) (node (lf 16174948529) (lf 8117423167627042734118) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805747853) (lf 13690830855) (lf 10805747853) (lf 10805747853)) (node (lf 173726931255340) (lf 131955757547606) (lf 173726931255340) (lf 173726931255340)) (node (lf 122610245001371) (lf 7674485122781442850828) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 1044953873959813188) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598023) (lf 3473719) (lf 598023) (lf 598023)) (node (lf 88858040197222780681601030) (lf 981902377114878038) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1022424877485293588) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 6125039690877872898070) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3375461) (lf 3288473615) (lf 3288473615)) (node (lf 1433647) (lf 1144009971319881774) (lf 1433647) (lf 1433647)) (node (lf 14966939791) (lf 1130524463487221792) (lf 14966939791) (lf 14966939791)) (node (lf 1663147) (lf 7969840204539308245024) (lf 1663147) (lf 1663147))) (node (node (lf 5972893717) (lf 1144008872412823596) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 15435874358) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1022438074309378108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 8191201142220318539824) (lf 2023651) (lf 2023651))) (node (node (lf 88521357615247) (lf 139646903238740) (lf 88521357615247) (lf 88521357615247)) (node (lf 1432179320012849198) (lf 139653010145376) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123160135155916) (lf 8117360102938608271372) (lf 123160135155916) (lf 123160135155916)) (lf 3293443))) (node (node (node (lf 1384593) (lf 3309887) (lf 1384593) (lf 1384593)) (node (lf 11879653543) (lf 1144046257351671920) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 1130517865746268182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13208400242012121219142) (lf 8117414151631694954518) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 9371972905825460846638) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 1022435873675477028) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 8191327234213792120864) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707979) (lf 98961684070407) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730989123407855654) (lf 12483231802) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1022438074846249028) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 8191210153817619808312) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191075032088930599054) (lf 15033475168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819308721) (lf 1022398488668962828) (lf 12819308721) (lf 12819308721)) (node (lf 122610245099679) (lf 5903633721598635327502) (lf 122610245099679) (lf 122610245099679)) (lf 3162383))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 1130491476795719692) (lf 12685090993) (lf 12685090993)) (node (lf 14967038111) (lf 6493974567954688507918) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767374980) (lf 3195205) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749925) (lf 95669054717996) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 127558583762966) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394310) (lf 8191237156723686408214) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651726) (lf 1144009971320422446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 1022420480646676518) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 8191102056431446442020) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671579283) (lf 1080962875541815348) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136309) (lf 117661435084876) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1022438074980466758) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 8117504242315940200504) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335435) (lf 3244321) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1022439170599796748) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 8117504219226196017166) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 112161729380396) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1130493677161185312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 8191327230915257237530) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702673) (lf 119858847760436) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 972874283179769904) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 8117360117232259432486) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 981886982408585274) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124557991190806554) (lf 15301640276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398278171) (lf 1130524467245318232) (lf 51133398278171) (lf 51133398278171)) (node (lf 1693419988264353848) (lf 8191345264005464424508) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 188423) (lf 3457327) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 102265185058870) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 1022438071222370318) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709622460577) (lf 7231952420594004721684) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1215997189164187654) (lf 3490139) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 130304007577765) (lf 131952938975276) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1130511269347491872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 7969786161343779700768) (lf 2056429) (lf 2056429))) (node (node (lf 7895918115861830975622) (lf 810742499852582956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 1144016568389681206) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1130525564609478712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 8117504232420335550502) (lf 974947) (lf 974947))) (node (node (lf 14832607393) (lf 125351037140997) (lf 14832607393) (lf 14832607393)) (node (lf 12685107381) (lf 123159932829786) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 6493974566855176880140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114718431) (lf 8191345275000580702288) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598041) (lf 3359035) (lf 598041) (lf 598041)) (node (lf 1035920284480454790) (lf 1144031963700510806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 1022438071625023508) (lf 5973352521) (lf 5973352521)) (node (lf 13134604257418382426148) (lf 8117288050842128351254) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480043151502) (lf 127558583844896) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194605) (lf 8117423164328507850784) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780631) (lf 963865986829303854) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 17046683702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1130517868430622782) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 8117540266714912718896) (lf 2056371) (lf 2056371))) (node (node (lf 87421577519247) (lf 14362386518) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 139653278580836) (lf 12819226783) (lf 12819226783)) (node (lf 69825364451415) (lf 8191183108030599725068) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)))) (node (node (node (node (lf 155659) (lf 3162391) (lf 155659) (lf 155659)) (node (lf 158336117121040) (lf 1144040758115811430) (lf 158336117121040) (lf 158336117121040)) (node (lf 1548449) (lf 828739303894351884) (lf 1548449) (lf 1548449)) (node (lf 1843297) (lf 8191075022739054264334) (lf 1843297) (lf 1843297))) (node (node (lf 1812062219) (lf 3260743) (lf 1812062219) (lf 1812062219)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1022413882771505178) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 1044949472826228758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 102266661453876) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 1022431475763118118) (lf 16175079633) (lf 16175079633)) (node (lf 17114718439) (lf 7231952429390097743908) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 12080021511) (lf 12550627475) (lf 12550627475)) (node (lf 11511025036863824265240) (lf 126457528238156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 127558584156230) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 8191345261806441168952) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597603) (lf 3391779) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 1144008873956327468) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1022399588314824718) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 1044956069359222798) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887797105876965343236) (lf 3408215) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538393350181) (lf 94566053740588) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 1022413883174158368) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 6789140497428692369440) (lf 893003) (lf 893003))) (node (node (lf 10268876947) (lf 95668115193863) (lf 10268876947) (lf 10268876947)) (node (lf 16174686381) (lf 1026919679140855860) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 127558583975984) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 8117396146029278461990) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832378011) (lf 12483354682) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029082) (lf 139646433427540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961290) (lf 127558584303704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 8191291221909447508030) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 1144016570537721914) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 1130491477332590612) (lf 14430052551) (lf 14430052551)) (node (lf 1859683) (lf 7674692292762348781588) (lf 1859683) (lf 1859683))) (node (node (lf 96217938911371) (lf 3244383) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739076749) (lf 98967723868206) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730823) (lf 1022431475360464928) (lf 16040730823) (lf 16040730823)) (node (lf 2056431) (lf 7010591498306157215776) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 1035922479140667399) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 117655797940278) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1022424880169648188) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 8191327237512327004198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607373) (lf 131948912214021) (lf 14832607373) (lf 14832607373)) (node (lf 1548461) (lf 14630715482) (lf 1548461) (lf 1548461)) (node (lf 51133398294605) (lf 8191075021639542636556) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089185) (lf 1044957173836922968) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1253511) (lf 3522875) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 1144034162723766362) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1130491477466808342) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 7674593214670058078230) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805715087) (lf 3539303) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 8265105211006091182126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978770662473870) (lf 1022418281489170468) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177957) (lf 8117459193125526880288) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416393365) (lf 11677319175) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930803) (lf 117660227125306) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804116066455) (lf 999903577525436478) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 1044957171152568368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076303) (lf 1008926172224684122) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551866543) (lf 16107110512) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195679) (lf 8191210129628363997196) (lf 123710025195679) (lf 123710025195679)) (lf 3326217)))) (node (node (node (node (lf 548883) (lf 3293463) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 16107044871) (lf 15100813471) (lf 15100813471)) (node (lf 1450145) (lf 1022421578413490188) (lf 1450145) (lf 1450145)) (node (lf 53332690018385) (lf 8117360104038119899150) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403029131) (lf 3490125) (lf 10403029131) (lf 10403029131)) (node (lf 3959775267) (lf 9371756731943835041836) (lf 3959775267) (lf 3959775267)) (node (lf 14698504387) (lf 1130517866014703642) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 1044956069896093718) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 98964100251700) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 127558583894054) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 1044936279626022948) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698373275) (lf 117656804573238) (lf 14698373275) (lf 14698373275)) (node (lf 101716906541208) (lf 14362001492) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687688) (lf 990906273875329104) (lf 123159866687688) (lf 123159866687688)) (node (lf 17114783975) (lf 7969849227131725791292) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 3260709) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 11678236718) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 1022408384407977998) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321425) (lf 6051252713483388846100) (lf 15101321425) (lf 15101321425))) (node (node (lf 11611021453) (lf 3178841) (lf 11611021453) (lf 11611021453)) (node (lf 33538124849165) (lf 117659287601196) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1130504672277626912) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 8117306070738196004896) (lf 909387) (lf 909387))) (node (node (lf 1237015) (lf 10604290132) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1022425979412856888) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175145169) (lf 8191201136722760400934) (lf 16175145169) (lf 16175145169))) (node (node (lf 12684845197) (lf 1008918475777507404) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 127558584352862) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 8191345265104976052286) (lf 2089087) (lf 2089087)))) (node (node (node (lf 139271) (lf 3359031) (lf 139271) (lf 139271)) (node (lf 1368103) (lf 123155906297940) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1022418280415428628) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 8191327227616722354196) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 981880382318624814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 1130522264463933472) (lf 16040730767) (lf 16040730767)) (node (lf 1859755) (lf 8191183119025716002848) (lf 1859755) (lf 1859755))) (node (node (lf 5972893719) (lf 11543830572) (lf 5972893719) (lf 5972893719)) (node (lf 33538661720085) (lf 15033172022) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 972880880249536572) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 8117396151526836600880) (lf 2007251) (lf 2007251))) (node (node (lf 990895282853200012) (lf 1089620) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705591) (lf 131956428636256) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 7969741114352389636108) (lf 15101305051) (lf 15101305051)) (lf 3195139))) (node (node (node (lf 1384581) (lf 3277117) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 1144039660281905252) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022424877619511318) (lf 14564335817) (lf 14564335817)) (node (lf 8707908163813707907236) (lf 7674674279463350894614) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14026940557) (lf 3375473) (lf 14026940557) (lf 14026940557)) (node (lf 105015240155279) (lf 8486511175887282241582) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 1022424878559035428) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 8191291205416773091360) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822190145161576596) (lf 1144009971924451374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772698647) (lf 9371972912422530613306) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1022431477776384068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 8117414170323392626744) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592727) (lf 1026943869269082208) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819341489) (lf 138003205611608) (lf 12819341489) (lf 12819341489)) (node (lf 15101321375) (lf 8191291194421656813580) (lf 15101321375) (lf 15101321375)) (lf 3260685)))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 139646903238776) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 1130517865075179532) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332555800609) (lf 8117423154432903200782) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476787339) (lf 3260753) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 7527109346167288709164) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1130525562596212762) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 8191210137324945391642) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914660876304) (lf 8265105214304626065460) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1022424879364341808) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792662171696) (lf 8191210142822503530532) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 120407194820747) (lf 139646903238710) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576115739) (lf 15033172052) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008925627905540248) (lf 1130525566220091472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528305946681) (lf 7969930291925018607676) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1351813) (lf 3440941) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 98966650388532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 1022424877082640398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 6789140490831622602772) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1022421579755667488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 7969741125347505913888) (lf 614443) (lf 614443))) (node (node (lf 10256777044238889312262) (lf 1294341) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3959873587) (lf 981886979388424246) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 1022435875017654328) (lf 51133264076821) (lf 51133264076821)) (node (lf 8892402629997261095088) (lf 8191210143922015158310) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684894357) (lf 13691314252) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 14362280022) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 6789068428839538032652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529086) (lf 8191345269503022563398) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204817) (lf 3522871) (lf 204817) (lf 204817)) (node (lf 96218610196643) (lf 1008923974879150166) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 1022431474555158548) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 6789122477532624715798) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3391845) (lf 5435957263) (lf 5435957263)) (node (lf 26941189349415) (lf 837765193840148526) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966907023) (lf 999887084851019808) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023323630321834) (lf 8117414157129253093408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825475609) (lf 810743599364210734) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 1144040757645852726) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 1130525564877914172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 8117423173124600873008) (lf 2023635) (lf 2023635))) (node (node (lf 88521357582479) (lf 1008923973335646294) (lf 88521357582479) (lf 88521357582479)) (node (lf 1432213954964701230) (lf 126459138850916) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1826911) (lf 8191147079233580695564) (lf 1826911) (lf 1826911)) (lf 3416479))) (node (node (node (lf 1646737) (lf 3350935) (lf 1646737) (lf 1646737)) (node (lf 12416524455) (lf 1294456) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1022435872735952918) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 8191201127926667378710) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 8855473078959908634670) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 1022438072698765348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523751535) (lf 1044953871543894048) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270046982567772170) (lf 98965106884660) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 93696104730989123407855638) (lf 1144016568390189114) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1022439174357893188) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 7969876246530466807864) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104918) (lf 15033491552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819308705) (lf 1022399588180606988) (lf 12819308705) (lf 12819308705)) (node (lf 17114587355) (lf 8117243010447808053262) (lf 17114587355) (lf 17114587355)) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p30107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93601f824c84ab00fc12a4251807e0942129c03f04a510fe020843e887b010421e44438082110a220c04108810eb63da83ac875f1ed41d743b18f6a0ec21d9c7b5076519de32c86768cf3196433c509d8f664272836c05120d91f563ea80188143035404f80a10dbd44a63b781212245449e36b82a9054e1dbc892c52d0a5e00c2891c6d70daa029c82f512183b2075404b80bca23f1c0c33f511d809a0144182511b8f5a1ebc5b842b98dd608dc15c511994e2445e2f18a6ca22b1eb43d58bd0a227021c809804d09d94446328865317bd443e3c5878d1775443638387031601442e24a80d1014d4426385848909d5441e49088dca20b194c382879304b619fa881c32f05b54406197829d05a9210647f8840a1ff206c0bf50fd8bce1ef287dc7af052a0f541d050f9807a00fc87bc343078e0daa87ac26f1a2d43a6874806aa1e701ac87480b0917f22fc49188d30c49238e47f88e28ffb011448d87fd018143c6381867ca1df20b428150ed913e23d441447e9921a1fa4035482d9142082c43f882ca17f140c85f806aa1d705a4043480f9236203a481c91f12061d3a3f5c7eb00d543361059017a19a204a45cc8b9100b247440247f38fe6405c18f50e9a1921f9a873c82704254396080813aa1c7438c8728b8b0b9e2e7a872c5cb0b9a2e12871cbc7171217445cd50e182d6051286fc209206f40dc3f950dd87b62b8a861cb4521862d9a86dc78b0f262d9a86cc33b067e2c2a86bc92710b7245442d50d58ef6241648a89050e9d22ee48688baa1a7208c868c91b0ff9433e10588bb219b2434413486d91da21b2865c3d516cd432648e87f2a18f0f6c5a250c587ae430e1ec8adaa183013402984e8917b228c2a347eb8fd604a447a88088d0701ac34188bca17f1fa4486889ca17b01341854835921a20d285dc0f3010d42e61998331010d42de19190b58e1a0c1a859c275047142c684e85c50dbe14cc298829f215f0a6c0184ff983163fe2856c34b06924192437c86f11022322855c7af07ae2362458c915116142a607d8086a14f220443748ed91fe23b2822c7af07ae4112852c5270bc216ba851c3c3032e423a850c3c3211d427e3c587030f79427636a87690b89426e24986dea1331c6436f5097891212f27ebc475010d3f4e3da8fd307663f5c1a4834b20d1206e48d881aa12b20a4849c68300d53f4e3da86dd054e0aa47e94861921a2182432c8d110c94246293855c91e71bfc3de46c191e61b02833c7b50eda0d241a590670b8d423e3da82a307c20ec2846c2a30dbd422e06984eaa113141c326507ba0f622c2842c6f92109421e14e83c9210b02ec16b5083924622fa3e1c7ab0f8523663c787c08fc31f8446c5081822e05322cdc6ff0f1e1ef22cbc5970106166a83fc7b507e21f2a2bcc7b5034241722b9c5790ebe15ca3dfc7070f561e3c1ed87bea0fb1c2c36f507b922a249a83cc495092200c283bc4590f361a3c27784e505fe03cc06a50758f561e2c38187be8d03194c34050738cb61c4422c879b0d1d41c62449058a0df0a0413d8674a0db196c32f8264a0d73f6c3de48c78fc2231a460c91f118141a624c9067892e00c2832c48f091600c2831c7bd0fbf1f7c460506191d6249a82fc65d0cbe00c282ec52b0bfa171a44ac8ff1129416e49088f690871b9c827871f1086248c47b50598df2408a82bc5250b9e16ba82ac6ff20a71eac3df422d845a09aa828c0d305460fb418348498cb21bdc81147e38fc62122422c84511d72454475504f85220c3c17448f191e21b02826c6c1118a23fc479504b865e0b4a824c3cf05a5411e05d82d8a08b0cfc1d05043852a0cfc1d350418a46156a3dec7ab0f7940fe278871c908f23fc423503d821e04d2341c8f50fd50bd6028868305ea09921b6c03f04f60894128436386c61d641b6503b82b2040c093820d2073201481bc91d1049061629585c0830706140078182822b03841044113822a044c3b75035800e00240bf503386860eb2818c7610eda15c2817c03d02de021a80ac68508de4052816c225049d40ae13e827b05a540a611582aaa04f1364812845b099a108425e502588d211ac25e50238f6a0a7436f50218e22407e24486de9d5b09c413a8eaca02b014480a501d80a209fc043501b84f20e3a2dec5bd0dbd406624686dea02f2474426501584ce00bc22d501380a611bc04350118cb61ec43cb876ea01f06f40e1836aa01b11e439b86a690672474419500b84f6402a000c011000208e4375823aa01701441128266a013014413e8268a00f004c003800100d6111c3f2888b9236222a28ac515010d401623c8086a0070f8c7fd4feb8f6617b47f550018a4615fc2ad419f8e3213ba0cdc19b033e00c2433c92310cd3ffe3d5833f0f1e0e9c7f387be9fe33fc431247df8fbe2492350c6a10b8d3ff622980309ff71ed47fcc29d07820ec27fbc0d3060d3fd61a1836a8ce719643394ff381a608027f8c92111a53fbe21c80309fdb1ecc29585f91fd7124c2df4fe98f6614ac2fc84930b8d3f9e4928869923e21a27f2c7b507860eb27f1c4750d4d3f861c387a49fbf1eac3e089250fbe230424086ed1fba1d2c2d74fdd8f561c1c14887bf1fb71b0449288f1923e23c27ecc34904cd248649189209faf17143b683b29fab17442a24fd38b8a1a86298853300611a7e34f80850d41) (ReplayFast.packedGroup 6 0x3b247b386231ec948368928574a4171e2c83a906112113ffe2348ffea41323344935207843e08e2902c2c5049d480e63583571a0148062918546a3ff059c0a551fd824e47ee4028810a3f31c1c3e251d58dd247528fbc7f7101147d624084a8a3e71e0c3e051f1822e051a8f7c7490d6e16ba8f6c33906fd47ae388879b08b21a1a8f4c47b0d51479e11b877b0ccd479619c8904a3c70f048c751e1877a21e43ee51df85320c1a8eec2990dbd476e07080b0a3b314942d851d78e2e0fbc3e551d5886219a2893c3c7236d40ce1a191272065474e22c8be8a3a31f7c2d951cfa0f21b7a89ec77f227947364528924a39700fc01e8362a393141c8e3c489230b1c448c251c58efe19ca8e1c6bb0b5d470604a8030a3331c5c8cc4aff8e0e2bfa8dfc3e1236515762c0855ca37b05940a251bb849619d28dcd061220946de1a183aea36b0aa41d851b38546460a8d8c0bb0df20a6419082d6a35f05348408119075d425684a8208a35b021404085a0a3571b7416b51a984fe09a28d3c6b30f79469638a87caa34701ec28f51a186860d9a8cfc4930b7d45261e49148a33b100c3e5519b82ce05128ccc3e90f95465e40287e4a32b092c37b8678a32712348be5191832e46328c7c29d0759463624685d90b89462e1a1876ea3130a748c1518784820b4a880c48d2201461622c84e4a3070efc8195181884a10f28bfc3e1228145f637c80bb098545ee49085af0d6e1ef28bcc4450ab545de4718664a2eb231c2d85173832e0eca8b6d06f22da098a8b8c57d0f4145be0cb83c31fa545b6112867491532254454516b8172021a8b4c7730a4e16048aa51678502098a8b2c8c10b5d458e219887f00d5458605084e8a2bf1e848aec8ad121d10ee37a843b0ce5456e4818924a2b30a8c185515787060d928aac43121e1454e04e80d4a2a3045c8a7c169028945360ba85a0a2971dcc3d15149853a0eca8a3c3c70765451648887a4a2870c1c18482a104cd450615183aca27f1f9c429831ca0af1ba482b50f18b9e43c446f513d84960d9289dc9251182237a7eac4310afe148c3bc8fd4a273141c89bc48909c90c9e1938325010d44d62e6848111fd44ce2e69102a26319942a2912f91562392879c49321e5447e2c285cb0c49440e24085aea20317542df50f38bae16fa196c28b0d450cae196832b010d43c62a288a7118543963ba90b38b0a1e82858c7e710a60c7a852c5730ae214bc0a250778a5616fa82bc4310cc9413e2c187a0a08f196433986770ea61dfc14186df057a0932821c28b0d4d409e458855a89cf1b442734fff8842116a491c5810f41237e24088de923f1c4483b491d806643ca48dc7b32161028602680a090870c3c42146a18f661a8248ac053204d244e1eb8ffe921b194c88f490b808e4392484c65321e1241e379910292031bcc88048ff8f5a429247ec037216523d6380904e91cf1be482348e187aa410a46cc7ab11b1237e3d690568ccb19443324127806a049a33ec6530cf908f601b823c847700dc11d4239806e08e2219c039086502b601980ac815f00cc05740b1806602c209ec047027904ee023813a827f011c09f4139808e04e2095c0350255030e02280c28183011406040c7808a031a062c04501890976024825c825b00d40964435807210d211fc037047d04a601a81288893012c22444478096111a225c04b08951f063d587c08cff194c33f441f923e107a111c91f0445229648f88a491b7247c46f47ef92461fba456c92311cd227e49188ac90af248c42b401991ea006241ec8f5107920de47a88368fef23d43fb485191ea2142447c8f5113d220647a888e8fb324343ec483b921a20ea409c90d1025201e486880690bf220442f47ed91b61fb245ac8db116922ae46d88aa912f236c44b46c191fe1b02468c8ff11f9233648a891290ab245442a48a7922a229a444c91511c121fe43f8888914321fc450489190fe224243ec8d110f921e6468887890a72344429483991a220e23ebc91d0fad232e48e88ca910f24744434873923a21ca40ec91d10391f5648d87d4910b246c466487b923621ea3a7c90b0e9d220e484874e905f241c3a747ef92021d3a20fc883083d1fb6442841e844720bc111406b8fde01aa3f3c7ed00d51f963f3806a8fb71f9403540198fb600623eec7dd00311f663ec80188faf1f5c00c512d88621ba43bc84a901520b64895c2330cd10e863d783a0874f1ebc1d343a38f5e0e8a1d2c7af07491f163d587c48b671eb42d945b78f5a16da2d7c7ad0b5d16c63d685b08b6b1eb42da46678ca2199a334c6510cd1438602790e0a213142488450878df2421a7fcc7b51ff142de14c90b6845b014411642f584fa0bd2837c65920dd40f601e903ca0a31c648285081809e420282ec7b320b906163d98184a0671ed4819502d84f640b280ac28120294036146900c84c70144131426580a20992133c05104cd09ae028826a88b7014c22d47cb8f621f2a134c05104d1093e01f824e9fb301447ec45c38f66170a2e0c7b30b810ed63da83b48b8f1ecc2e345bf8f6616fa2e2c7b30b8908c632f823088531974214468f8cb61a3a0a3c04f028d05260278148829b013c0a6414b809e052a06ac04d01a902f601d80bc826b00f409a4145809e051233ac6590ce91a3632d868c8d17196c34546898cb61a22343c65b0d0d)) (q (ReplayFast.packedGroup 6 0x6240a253759a72188c69f537398a233bc698835718ad4dc606d8c42a68b11749a2935ea6df0b649a682d6a6db31340ae8cd48893222c224536b893e0394058536983720714644536786a2056c093536582a2040409c536386e20e3a9b0c4770b414d7e6c084631b4143d687a8d00a6bb0d5c903535b8e721a7a9acc16102b2318a815c6d70cb6197c8158266a6af03b49aac09501a94d4e01f803b05b14d46070934f811a02b29a6c6590cbe48c29a5c1710b414d2607580dd188531469a48c59069e31429a4c35106a633c29a3cd0706a2314a9a2c64124b94d0e6a986231ab14d0607080e918394cfe3f487e50fea492e402924aa67b12dc221533b8d9a1b54272533986be4bea99bcda10c4636ba61bc049008a30da954d2a90e3d4cd669782711a2d4cce0248d16a61711b49855331a65e33546708617199d4cbe9978d930c323672997c6230c3636a2996cc630c46317a995d309104949de3719276a6534344061532781c20234992c0ad264740dc1055321a4ce208a97dc6590cbe4bea98fcd391a6a127c608531d82a604ea98dc04b008e31e298cc0e721614c5e3ae87690aee13342ba5305a62a336c9828cd4a62b4c5431186211b494c566cc861f1b254c4e32c865f050e0942898c6e9086244c2988ccc50a823352987c5e10a4e16c2986c6590cba1102985c65b0cba158c22d5309a19202b2983c4af08e210fa982c61d199d4bd601e92f4a607340463583531a914c0623880f70962147a97fc2670605497607b925ca5fb0db4181511da23a417a97dc28504a14be665a8ca506a6313297bcd8b1b52155464152f58222025c82f52f3832a064401852f18dfe1e0c82951bb8efe46ea341c6830b1d4bbe36186cb060d4bb61b692dd0dee19ca975c16b0ad20522974c46d0b394b9e2108440a5cb124c27552e3842220944028126a5c309fc13352df821e05940a4503d82ca40f296ec225049948862939220a5b70d2415383aca2cf1a3c8b38686a5b319e41438672a5af1bd421c8678a5ab1be416c4f5d834a46d278ec7730cc9145e6f68f1d05623d7221bc6f10a2e10dc2604fd38e7a106239ac1970bb23f4a394c7350e521b7a968c1a120ce4b42969d2cf0765175624685d50b854b460d092cf0769419e3b69066a59f1b7415382a90d41129621884a4a59b1e3c82952cb891214248c252c9891a16fa963c28504a94b1648787a4a5871c54305907ea5830ce43ca87eea57f11648f592b50af61a3c87082810056098a95ec5fb0f954aee954871ca57305a40a552b780f60512833c5c70932419a95ac4590f3615c287ec78d21f9439e3f490e6a5671bdc16b45798af2068436e83b4a56306841d750218cb640822f5d0a7125a414a0c2c5eb03094abe0718319015a432442652ada50a1e8242ac7a122ba19f229bd0530d720e821acc855119a24141ac85370f494aae3d192a9919a23ea953c3d307414a96360882ea547460421e84210ae14a8647188c4a53f225c25444a58cca129444bc89711c94a761438254a5370ce43f752998856129294bc6ff252b1b9427b871ca5270a4c1d05291861a1c7a93bc6ff0f0649dc829528f8a0e425a8abc929124e238c46686670f4608cc8ab528d8ec20d92945d27d12514a2612586f705a5236e46d88f8a44b489449352878cce1e8c942c8db122145de8bb8916a5070d1c0988366a50304cc195527f842a075a93ec8d10e3d49ee82d87bca25710ac89552798a5646328ddc6f7237540ce3da9032a4ef416c38e485fa20a096c477885f070149d655f8ab10b962aea939c0db0411046e0a48119823604643b7487f89121c6443f52718056077c8cd44c782d615a40a344bf898e1b2425f44bb897612b436f482d81d220b427f526f86920a9c1d9526d824e0e3c432880a901b117c20d8129101a10ca935c0e9113a13fa934c16904fe0e5a80fc441087a1bd480f5267901e04e2932c6cb0dba130a744d0cf0b1d25d61af813492cb11ec35286790d4e1bbc35248198efe19e2276c8911031139e27384ec90a7012c0238e888fcf1c3c3e5431b8fce214c18d496192ea25941eb8960a4c702042cf526181f6147a92fc07b0b3d4976259851ea3bb04e400a825c956b1b0c36884c2955f2abc2c2858315512abe557857f156921fe37c91dc901b21fc406525b820648e23fec08f0ff9496636486dd05a5495e1c98418a4ab12ac25a86dea4a71224261525191da20ba927c0ed2455047608e876ea49b040492047f984f6098a033c06700c601a411c883910161fe4925c127001e02b2922c06700c6004400a9244a49320e43fc52478fea02b2922c0ad23ee04a2921c103025149064858811100a04a291dc08b247548fe86487fea3f7049c8fd813aa47b022c061523b818248ec3ff481f8212060409d8813103d48ee86480aea4730234056818110361fc291bc7470e9a48d68298fe7074148ce24986010b8d4836892920d0ae2050c7fe523185060942917c285049d3f5e0208fd6802f424c0358815112204f400b8446a45b119c31180e9217d48ae04a80bca45312242ed917ca44f22944885225919a1e8a58bc7790ef61dcc58b52238a4e148c5cd52218f0e160c2f0855aa43f1e243c38b50a43b1fbc487521b9abe185c6aa521981ba036c7625217811e030290ac0e901be381a909c4671b41484629f8128a41f) (ReplayFast.packedGroup 6 0x3fbe3bf8feea8bb29e4525825b146d516e292945aa50f1b8c943545b890216d2950c5cf2541516646d871ea8af1fbc46e54558912422aa29c47308814a863bc86e30a4a10c42408665254216d2a28c7010e3d513e1228364a89b076407a91209fdf1bd43398fef0ce9512e3c385810f4951260b8813488af014c22b803084cb09fc1325447915a23da8b0c6d30dae1b748b05383a70616faa22cf8b1c9a15047c05443809e013410154418a8a489e91387a0a1c340c4870857aa5b34b643538672a87f062c1d7543d8f0a1bf433f915d0f4550ee48894398f5a14944815437a59e419c1da54358bee3fca7f7c2451fdd50ce33c92d90499422e38c908aa8630a8c1f683b4a2cb43f429385e722ca249242ec25b06fa0ba4423885ca51b1d4494651878536461aa17c8e311a2199c157871e8e271c4c9488302a85b032c27352d383424b4aa15c10f028d50a605d821703ad41a63b6834720d2171aa13c5d7284b508c97985c10b8614cc24c8030a84714c424b85bea843123405d86f90989507e018805327d54e0e3b486de90c7062c28dc3432291145628d851486271b8c47188d11e3a127438e4311a5164bc418883131252218c4238049008a0bba431d2f11252238c78e8927119a4a2c3c1941d0f42058c9c188632035507691292f0a8371dcc5d6528b8dfe1b8c94592f0a8330a6437986dea453141c91454178ef65042918c6f925aa48c416b52aba5561c7aa0ac6eb0ef6504494291e6a8270f6ca08920925e14a4e19d83b9252550461c3940b8f121e8a001c04700054836303920c923f196c48f4fdb8f563f6a9f8c15927e13a260b08e88a7b711a49ed435d82de0d72815c6c5205540160ac9004a4db056c936522d82c248b22f5c78f0bd54e761e8940aa477036491d50cd82124332939c615273925960af927290bf0a344b247938f26217a91bc6b3246d43c629290f0a2ab1de48aa48438e02210a81dc03520750e8619f83a0a7d71c3c9f552cd8dfe4b329f9c15b27e54e3e0ad938ea723055c9c8535d84de4d72a07c1590251452e3c2914a8447195c11147ed8caa1fb220fc655083d500e3cb9402802f0a1c00b44b581da12d21adc28506b5136e3cc84daa40f09bc9034437891610da78ec6e31e394dbe362936e92eb05bc4ba52058506481290cc0df243148560759214a3630f3c8d8490d8f162432485c151121524263c5890891c31ebc470532981ba0c74994884aa5cf11a4973540d88e64c323f3c7970fcd46563bf9194a05b00fc81650458e32034c18545eb87ae17ac82243a185260f5c1d053eb8f2e459a7edc6531fb641d2857c34727d542b683290ad031e0eca48dc0bb0cb2123448d84c50dbe06440ca8439215d10ee34d843aa8171dfc12588e725ae0a7c14d8031068e04c41b55409891a17642e15407a7621a1a437c86f074916ce2d987df0f8950160c5908ea80718243f3540188f616829dfc28304992166481885906f91a3623380eb0fb5005e23a93be800b1e6c3464003802e0014001881502794ffe02381570fd1471612691c5049d4ff63038572a7f71c6427452118206057490853f98de61cfa9fbc0f122a54fd636986dd09dd491681b811480cf491403353f386a604b291dc4a324754fc62a19004a7df214441440fb851603ea052c0a501461b7a07cc0f90a3d4fb632485a0a7d70d1401847f9844a1fe29f4c70b09121bc436f53e7834600c28c5c7b52315408e8a4902327cb064c0c7905ea7c703c4050525fa1a2203c060800f02710c2603f925e86030c24369830085d71c0417553e1848608c29efc29512254f760c0881b1005108e21e93b1084613929edc421203d4f6686493aa823f1bbc33a411d823e04729ebc08b01b202ba160c2c10dbd4f5610587fd8ffa208a9e9c021003605c423b8086a6474c8c05753d18c4220b29e7c46d010d4f3601980e925bb054c96e53cb89364eaa9e4c04b21cd4f1e3fd88a109fd4f1604693ac8c7f023407290e927590b6e31f81730b410b4616886cb05b54f0e31d85a0a78320544408446a77f19bc35252e38c464b8a9dec175072d4eee25e90e2a773106c22353b788ea11029dac46f08b54ece0ba847b0b394c869908208a7474e8c09353b1884211a421e53af88e616629d6c0e5093e02ba9d5c08d015d4e760ac939ca7531e6430291a4a19b054c866813aa74f036491d53a58116036406053a3900a4e864128208a73f2094109539d820240129cdc41b0ab2111a9ccc01b0042021a9cbc46109fd492e864924aa5bb011c84a5243884610fa1adc35b04a10d8614686a486bb04d41ae83610edd026e0ac92428133026404d86de84f709ec96e5395904e08223f5c0350fd548ae0f69152896b12d491553938996135c36f443388be106c2238433110e223226dc60523ad0be626d84e10dbd0bc617882f90dbd47c60f591f0a723155409d44ab81ee12ac04d80bca71f040c1a98126a71b00bc22a8264a6c709cc9b14e898c3e14fc744538b90ca0e3a45cc15d0a7e04a445c858ea713045c8705387804e03529c2c26f043e08ea926c151249900164409093000a111a802c20b207204a207dc0fb20094e0e01c846521254e0604780c2a6ff1554643537d983a188c6104d6b9ad6188c6b2537b9b5e18646db5379813a417a64dcc9b0c4632529b7c6d726dd4dde027811720be))) (q (q (ReplayFast.packedGroup 6 0x1dd4a1c94d7922250427ccc5252aba2f5c7cc86530d762f543f385df0b5e230c538951f28062eda7ccc3cd069a14943c48775120a230caaf8abf29ae2e2c2ee848128c61b9446f8f99073a177c95287e70dfa2f52a6bc7750f1250e447491b115f24414a638bd529ae1f9aaafc5250eea24144358293074e29c410a93a9176e165c2c088bd20763b92aaec78921c62f5caae865317aa29c4a018bb70b2e16046b4555d93fa27fc292877528721fbc48888dd2aba2afc9ce94ed17a55576482886b05261b9c1d385a914e24a9437e94c517a914e629c92ada55a3c72aadc33f16e5556629185811ad22412aabc77520ad55567f383a6aaa71e6c22c92b52aa34e242bd4845908a0bbaaa7c28104d1553612d867e8af306842fe90670af1552e3c188f2aa931f7c87e55478dfe43f28e1c7ad0f7a249c8e18924a98f1dd429194c6aa8b1e1c45e523587b21c1c14a9234917b1dd429185810fde22f2aa1c30f0e3d55060bc927eaa7f241446185aea93f19443c187ab0eea24a449388e3119a527c482553d81a61c6484586dd060d523e3d586530e064a92913c60703fd44be37284810a4a4a84897922702f2523a433c86711b954ee1878d26aa7324944349292aa6f0634a9ac6011fe5405e1948300827f405c09f5027a04e249aa99cfed035e3fa2a98c5d91fd954be36982d6a5931764964552d831a543aa95c43908510e363ba8589071a1e92a94c1950932171aa93d1712569549637982d6a87f0f0ca1f46818e061a02a91c3c3075e062c53455218bce297a895c4c52256241aa8fc8cd1245547681e81d0aa3709f419a55198eaa19648168364aa2f065c8a455158532426aa88d2bd031a5442a89c4710e7d54463689508aa1f124c30085c2aa1b010401e8f7eaa1716fc0dd85c6aa1314ac2fd85c6aa0f1b742e25505832e3fa2a81c03f007a0daaa80c5ff23494af63cc92bca9ff05e47f454fd8eea222482b542b82ca50aaa7dc4590f361c448b354f988b2459a7edc7031fb551ee89d87c0a25b1d843e55107912a238c32886e928f644b2831d06311bd20669789107103152b612194aca9ef1a448f551698bce45a2a03c691280e19caa7ac0d3060153ce46388dea387241446091c2a9e31c2c284873ea9d31eaca7440c5a1a20312a77c70720a553b678e853d0f4119a611b86eb0cd153ae06982028a6f21ac29b54e9a46e1d3c48290a70a6f249c29b54e7a0ea20e449252378d7a48daa72c0bf05dd538ea1c8924a11b1c3484654198e1a5062a70c4730b41537e378804100765352a6ec197224d479659591e516ad536e348873ea0ff1e64304907ea9b351c488454938c060634a044531891a17648c6909d0a6214cca4986dea4a71bc42849252a9af182c3028a5ea9ab1424a69c489098153461478295210a0c8c57c54cf8a1212248be54cd87a20d0c14e902311ce09048564f638c423d8a8fec10102a247f2a65c60b2349532622b9166a5371e2494d54c78f0e521690e89228e2f521409d43f38f321c5c1f954c58c161f9a1f9c60907e5518e2929462a987010401f8678a9830fc4a5843f387e61f2aa5fc45909cd52f616881cb06c545562929154a977123426154b982de04d2a5bc201207a52d692781d0a9671d943b493e8a963062c89354af8daa1dbaa56c30d05a541a61a29068a9570634a54c5d7292951562fb9454a88b148ca2254a789e219323f8c7d50fe11c4e1308712a28f0d0c8a354a58e3213aaa2ac50728a90bb6024804505d947d621891f4a947523c2a554a18c9a07542be948aa93f1e8429a8f1c907b0144029868e84bb097441e8814a93b1bf438f43598f120ce41ac467f8dfa1e1433f41858bae065c0c2482d82a620b2991c08d01c24c8a8fed1fd027140e60818126841740e4105549b806a00e42a554998f0a1e8a44cc5e9110a2262a22c6532889525e0bc9495892617b42e15493854a0a8401854918926422a8fac54b23ea523e09180a903a1523624c8497215e00c41208364a917048c2a354898efe10ea064c0b9019203f2a43c7850cf9521600c8814912f225c8fa543b8ca250ea441c5451156220aa41c18d0bde17028fac5cf23e9520601784392865248e3ba8922a7071c6424985ed284a0a849c1544b8eea512a41cc7751071426e38c909a903310c478e4549903210ac3ba836902461522491c787124551fe07490cca53f020c04086a8a44f10c494f8f1c8a93489c2a4487d90fa205a897c77508623c74897854a91b7236c38e547d8bde06342ea486f90de5182a3bc1ff040240f492781d2a8c7518ca3054458f222412a14c1370af541362ed80bb288a51da41cc6530f0a50e23eec5db28511d3641c87dc8e8f149438082950f5e1b94a30904d0e8e1d34a31547b851e1b02a3cc1110269518e3d788c31192241485386bd074d0d663ba8358a8c3173ca2d544587a2086c09994609eff3dfca319444a09b173c240904ca8ef1be43698ab525aa4d4c1238514a8eb17d48d25473807e00ec1685471817202d406a455d8f0e1572a27d0af289d51be8ca91bb08ea10f2a36c6e50dc62e32a35c50724a551a601681a6a3670fb48d950198de240628f2c78923c9519e07a80bca09b4134a2d546591da44127bfd4450a7e150c7bf54639c8e14f472554618bb602ec0ec543d84b650f2a2fc2a307614b3e96790670765) (ReplayFast.packedGroup 6 0x24a4493892511a223344608b71289e2da42e7912f11be1b945ba85df149a507438f93eb07060c3420c83e715c650441878b0f17a62a8aa27c78925e224a44688927119a176ca278b750eea51dca088b0ea89f1bfc3ba86e3289d51de2ed89ab135e4bc449388cd1252234437f87890eea4e7455186e7289f17c49f542318eda08c2a0fc0b50312075aa03c6f50efe19cc21c8675048a3fbc89290af0262061c0a18120a7d71e8438e857d294d123e05a848f0985479637a906523ca00c2959c3e728694aae5ab92ad25552f7e14e92b28d331a645ef52ad832e52a2955cb570bae54b452652a18efe4a0c37a84c3097a02d421c944f006147b62eb8feca3cb10e425e4b57800a2d5a8ebc38723d9210e12d8842a32308cc0918362a237112c22c8cc8a0ff0e1ca2546878e121e6c3488686976f1bd48104aef8f3653e2011c77529d90016002802307c629c2107c6550cae083c66c49fb90460832011c00513f6008c5778bdd000a0f4c5e38bb70bce27bc46c4aef95de1f4a6b7c38707792f4e12594bc95df008c5b9833f0f5e1e2400283d30eea2f745e3852529ce29c45ea83e715f2541449389050ca253dc5e94023800a008c4fdc3eb14e121663ba84312559008e3e98789000a2f740118bb714e20f9c57c89ef2a09008e295953110b20cbc37983cf0f6600141e9877507ea0a648d882d3171608cc011892911c647545e98659213527de12b837c80472f7483a802290b329c400283e707d61e245b98abf17ba2be442c9505176e27bea8f892680471a645ea401d8a5646eca37919508ea0074011802f092e2bbc35049b58cb21bdc84d44d9919a5042002c00516ad0fce1d886d320fd00161f983c307e635bc8c4800516560e1c8f187610f9a2f5c3ba84d90fce475c5ea943d15f113661f98d6f1ff6064c8c4800516560e1c8f187cd17ae47940bc834b0ed64b6c3ba89b515f21364a1e8bd4936b0fcc8f28bc71ade478c8c48b2b1ff605e419b87890eea46c4871856b29ad136638793eb09b211544249059283e27dc4da89ef254227ea6b7cd6f23221e243ba911b157e2be45eb8b2b061e1b9c38083872555446e88d83f2a3cb0fcc0028197075e1d84a80519187e60014a608a709adf1f340024bc580f60cd2577d3b12aa24a8a2b5c8c10a4a16d435d9438800b2f7457787750f5a14945e291910b4600142ee90e30f122be41ed95051ada15aa6a5c21528ed001600287d28ad74794493400595de46445e287890eea501c8c88bc515de14943d687890eea2cac57c838706720f6ca8294e7124e2f5442d88cd120a1c243488d4b06fa512c6b78257176e1a242b58004a80f2cac57c8bd30672541432894e2a3230fcc1e1911ba11e062c5384bc587e60d0ca1f8a709767114c2144af7809e01340fd4aefa9322ecc5e387d30dde0fcc1e1819707620ebc84786d30eb21d843b69191280e2f7419b85970f121eac88d8aef15ee148c329948497670fcc3ba9567222a2f145d9955b0ca2548c59283872536243ca2555238686548aab3c3f30786065c1d7908f066e2f742cb87890f562be488dc3db2a0a249c88d8bb6aa0b0f6ca77549987e654145e354858eea52124fec32113f920e641c8911293154e6a7f88e0894f02a42535237aa724bc21acc38707ae0cfc3c187af0a6e48dc1ac5565a23621aaaaac3d7067e16fc2e285df02f255543e05563a93e4bc2ab0c2930bd5556e29285231765554e3c488eb119a19fc1b887a2a2d7181c069916aa9a305aca0046998a5617e4aa98fe887e72d5c34c8b7329a21ebc19f83d514e22be41f98bb72ab629c4a6294d0aabf334c107c019041d55761e68366841f20a4106c20d00be083aaadcbd52ab3194ca635531831a48caa68cb5707ae2f7262dc45918b550660c68fe8a81704640a652cb86de1e8a8b5c71923d611640cf93f509ce1224183847906524982389c2a10e25316e3cd85fd0a5615ec2b8868702825002436c8e110da441234cc69916e5305694d92c490b32d5c42c8d3317a92166381916a8d331a6442c87af16ae1e2460a8bdd18b62edc2cb911b124e414c3838a7115f20854a9b4c5b9a6630545ee87d316ae1ecc5ea870320ea24a447188ed22d62afc1e7832f2596555c5e9865918b6441457c52cbaa622e2a8b5c29329fe244a88dc7752ab134ce29585f91fd20634aa94c5b8e1a506414c925920160c0a60ac859182a2f543f3860314e130563d78653298e4ea45db49fd85324a2242cc33f16ad1a6688d8b57182a556c5e38b730a4a1f4c3c487750d322cac5ee838729ce53a45ea83b90e122afc6998f990bce352c5db85dd08b21e6c6b6868f04ae216234cc5250fa61e243ba83cd13fe27f45ee94e714e22f5410a8c5b1f32177c2f38bb723d6116439c87370d2e1a64a168419072a021a7ccd0ab2386249c35989049a972f742ef85e725962eda62dd0e318b653441498abe98b71bc42e489fd13fe0d346a586510d6632f45e9891320761dfc21d869102f2316c33a81d7026609248b54d4b8a4a50e4482892510d642ac2d283a69a671724a6790e2982b2d5c88d87750f9a556c5e3852516e63e6460a8b2b070e557432986bb17aa1f9c2ef85af11862334a054c158f9a3e642e790e316560e1caae8d33082a10242098cbd1a9634741dc80e7157e083c05d8825182a4324058555d8f12)) (q (ReplayFast.packedGroup 6 0x90c14b817902fa05ec3ee89d913aa52f45d347dd855a0f5c9788927119a216c49286ff06b21e2419f87752ac61494a1c8a03140e29d4a7486bb0caa195c3ee87d900322e3443a88150b9e0ef48b28387071a04ec1bf429787ae4bc449288690f120cfc1d392890d7a0a5c3ba9438995b08c410e824307ae1e2419f929102fa05ec6568ab125022e9a656d2f1124a1dd4ab194391582280c5038a750caa195c3ec8827041a32f420183e7195a0c3c57d529187ae4bc44928869067e0e9c9448293052e558c560528987ae4bc449388cd125923f6948928884630d641cc823104862e6c2eb944f15624e0ca4b829796322ac41eb92f1124a21a449488e306b20cfc9ef83a3074e2bb41de86b1052e27f443a88fd174d4e0e2eb83d725e2249c4669417174e1bdca4b85d70f66275c4ed93df27062bb2a27c359073208c45cd85d7289e090aa5ec3d725e2249c466892911c61e2419f87af0ca21dcc945941d24ee3c74a54890501d60e2c1c484650a4e1a0a47ec8350ee64a2c47e8666a94714dc53a546f8a6e290a509c33f0f5e54149ef89291426249a88dc215031a0752577c6510dd253b250bc3d7067e1ebcaad9504942724142d694ec848752f4a9194a306b20f5c19f8b5729ce55445f48a7b14262b1c50b8b9123621f741218b02942f1dd43c4849b28f6179c5de85370e222bbc581802f2a0a51bc49384d9166d284e5ab952307ae0cfc3c487752aa2087453d8a17142614943d7829322362e442ed9553124e249448288690caa195c1d3817d02f6006410785a510520834a8f8cdf0be62ef2aa9c7892a0a515458155518fa22d5aa51d4bd2a460d641eb8789067e1dd45ab94e7294655443289439124a554c85554a3843a14943d784810b9e518c0bc95510ca210c437487ef1126228ca5184a8aacf2ea48828aecaab73f749ef89270b5a2412aa9c5e70fa22e445de91c917d155463e88be2aa470d641cc8231297b2e7c3e88baaa5031dcc1eb92f1124a21a449486ff0dce52f25e9d1bb0496465423a87a307060d8c9408bd28da31b4426254f98f121dd4a5f54ed8f5e1c1c14a86c0a9c71e241be837f0f4a09640ab871689fb1e24313862509fa13ec3d394d787160e2484a54c18e9616b48b1c7af05261b9c360441d87ae4bc449488e3124e1e2419f87af0ca21dcc945941d24ee3c7448280eb07160e2427d841d22c552fe19f87af0b96178c2928f98a97b50bc1d054a98ee61e8289dd13b0f89446e37682930902285c50987af0eea1494a31948f02f205f40bd8be90bee4acc5818707254a195432b87d50fae208c446820d19be179c88d8bbc8b670e9c35c86bf0b65494619f83a711c20a4c54351dfa49e519c24a84ea98b71dcc37486668a6f034c1f383210e32477a1acc359076e0f5c19f87890a6e2334a54892d8eee504237dc5830c490d661db92510f120cfc91a860f05260e842f590a70e0624b485585e50bc60d6488c8bb515ea45ac5e5435986b249441db82930bd61c0c1d090a7125a42ac2f286fb0c1e2ea45cb8c5b14b54ace10c92b2a9530f341e78a94a94f0a643868323060552862228908a4a30d641db9251173e1f445d586ff0bd60a4c1e88ab0a86b1b74182412ba32e04aa928c35916321ddc92854278bc644ca9f5c0d3060945ae1f3916aa55713dc93b5251876e1e241eb833f09b214da83fc4590af50d661e687890eea0edc1eb833f29d2148c2928359164e2c841e783b7152a0a4c2f587031a662cca441c29906090b1e03e807b072d0af615e82c70dbd1a2e38f871d0d1a1e822f7c11128911756384868a8b83194c928910489330504099839502ed08c63db8b570fa24aac11884990b822f322e1cbb520fe2c9a2e0c3d725e2249c4668923176912663e88499179a0f5c9788927119a1dd4a088b2689330f5c19f87750932558c5e489f313e20f5c3c4821d14da170c9ce8abb0dce17022e1c5f3043a4bc449388cd1252234437f878917121b94a0e871f27d617041c1830d17a62aea2e0d2f11252234437f941d0e3e0e0c186830f08320f9c57a44998fa22f32121c17927bd08c63db92ab16ae47b424c83d70fa2170c978892510d2249c466885b067e558c37f87890eea175c10e85ef0baa220c49185d70f122c844f389eb14ca2ee455b8387284e06341be829b0486170412b823091070f5c15682932526244c521817903ae0754927903d03f9170e1eb833f0f561e243ba8b37177a0e1c291944b1222243c48189210d66414a24ccb570f6e4aac8f6849889571944218888289330f5c19f87d10f121dd42eb821d294e1bfcab192f1124e17bc2ea942309325284a1a44998bae0ab4149891302f2075c0ea85c30266126425580bd0c9a01fc2ce45ef919a17bc4918a64a94f175c53d94a1831a52522eac33f0f561752a27c6ff0526525c48945d5a20217542908179120a1af4489543594ea51bc51649f7870627da9efc70727bd47262f891c8a5574aac5ab87d1286a2e045bd86ff16e22dbc4f7c9ef21f950d69558b57289e2e041e987d10eea0f6c5b88b7b149a2b8c37f85f3043251545b486e501a650d40bc9461118a230c46895530e3a2de427894bea93305e4a1a40cf8312033c1005477830e050c0ff544fa5562d5ca278b80894f52840eb84f1094d0d0632b83410fdd513e3e887890eea08745bd86ff25e2) (ReplayFast.packedGroup 6 0x7dc11883a31252249c466833f052e092c2d182ad0f5e136491a93df077a21c41c48651120a42cc086881b170a2bbc241818087130e245d344d995f62bb4a7e8ae684971e24063824b07470f5c82990ab2a0a44342f28d3315e50a5e11881f7018e0d643c48927119a0a5c1d191bb232a1dfc23a80410f421e8c2c2838315da276c1119283052a2f4c8c0948d2aa90e8e0638b19071316143f84297924e23340638789070e1e942c2858315da0e8c5cb424b89b2249a118c29903ee1ecc4da81f7018e0f5ca518231215641d42f28537047f29e46998a64846346c4063835907ae1e24494892711c6233411892ab29fa0c8414c8bab0de60b4c1198c5a846342cc5c241f7818e07dc3b887450ee61dd43bb8b9b0bc642ac49288c122662e9c37b94c316322e14111c9db273907de0638789052e223449388cd12d61e240638297111a24944348927119a216c27c866111fa08c4156860f06b20f5c19f87af0bc653e42d98f9902fa05ec29085290a4e504411191bb0496465423a80410f421e8c2be838306c64a3409985dd13b621dc52d8b9727620cac0de92a30aee07dc20c4223867e1e241eb844b159e262c14a923529c60ef41c48875106a1f6411f8222852f031c30788bb09f20d644fe80c70c1e0f5c3db833f124e216c46682972822290a27cc231018e183c2ee84f88447096411142978f12085414b87d289f323f411880c70f1213e45e48b8913ee16b444649f784622e24063860f117616b649394fd173513e6063860f06b20f5c3db8789067e1ebc2f194f921563e644948927124a216c43485b30b5a2e145d38a5b15de2bb43c484f90fa523f611880c70c1e438a45dd0ab0a6e4462118c0c70f1246c44468927124a216c4668869046223f445d833f0f120f5c22591b1018e1ebc2f194f90b663e644ed89d513ae2bb40be817b0a52149c9ce94e3070e2c6247ec2310f12031c8d8888d124a21a449388cd10b624a447688fd12d742cc5cd48fd867e1e241eb844b0df202ec8d8849b018e0d643d785e329f216cc7cc89d513ae2bb45d38a5b02f205f40bd85290a4e559c20e8215172e538c5d581d10f360e1c1978709163242148c38131053e5322118c789018e46c44468927119a02ec2e4823110ee22ee4f889f317364e742c28fe1164d21de063835929f22bb49ef817924fe296a118c5c90f12031c8d8888d124a21a449383d7067e1ebc43b86b10d5a0e9c48285a7179208c4a678bcc90ef17243c480c72362223449488e30df202ec1ac83d710ee2f2457a8651046253b45e6847f2255223685595050bc62bd243bc5c9017646c4a6785c9018e0d641eb878910ee19441188a13160521de57d8a752a824f7a3ffc70929b5126610a84988fe31e243d047dd8e121a4433984af0e7d1d3630787178f6e1f4a27cc3e7052e42dc0f28fb6874753fc9ef438d8dee1ecc32c951487174fbc10442ed8e16473a14bc32f07ce529c4fb84188487124c2e3423d8f66426a118d2f1124e233493b861d2951031e0638005173d031e1eb824325e2249c466892d047a08c4176817b02fa031c19f878907ae090c978892710b6112c494884710821bfc14b87430ee62ac452d82930dce458c2428481170a515457682eb04b223d214bc23d04620bb40bd817d018e087419f878907ae090c978892710b6112c466892911a21bfc3d78ab113aa530427c8904847b08c406383d704864bc449488d10dfe0d643d7823d0e861ddc14b86e509020e2a11ec3d704864bc449388cd28220ab411882ed02f605f410e833f0f120f5c12192f1124e216c22587af052e1b941c694e9120a0ef432886550cae08f443a8a030fb10a5e063829713b6275c58c939d17090e3611882ed0b5a1d2c06383d704864bc449488d10dfe0d643d7838b8d820a3c14b88fd16310bb61eb824325e22494434892911a21bfc1ac833f27be0e9c14786b105da0e2c3b98777071a23f4a378ace871b528c57d438b867e0f5c12192f1124a21a41d382930d7a1ac41d180c704621e2449388cd0f5e24142939411077a21d445d838a85db090c06382ec87174bc449388cd1252234437f87890e3a1e84a0e84670716163a176c33f07ae4bc44928869074e0aee1498ab0818f08c410e833f0f120f5c12192f1124e216c22588cd124a1bfc3ba95630a4a0a5ca1c94e90d7a244c0be817b018e504411ec2ad0cae19541de887510e620d43ec8825047a262c106824b1945031e11882430dfe0f5c9788925067e1e243ba94390d7a244c0bd817d02f2195c32a852529d2558c10e892710b6112c46688a712522344423884106b2031c15d8387246e0e341bf944b12a21c5a15dc6570caa1ab435e877505da0bac27c80370066526c4c5896b127e0aec2e483e7061a075420c8cf3026225d227cc6570caa1ab43c480190faa20a41068cbd080232cc1c583890d150bb64a884f885d70c3c47a82eb05da0aec01987f127ad0bb601b874d2709031e97889250f121dd4a1c86570caa1aec35686bd0a4a539c493885b08962334453892911a2211c37f849b0b9e4594a4d8019041e21dc06382ed1ade538a225c049008e0e02063c6570caa1f5c3ec888d104a1ffc3fa844b041a031c6648c310c824ec49278ccd19864eb460142ed861e0bb227cc95523c10bb639082eb05da13e43eb87ff242d0a5e65682ad0462)))) (q (q (q (ReplayFast.packedGroup 6 0x1dd40638789067e2fc45118a27172a0874124865317da15f42f891eb08b24ad432686950d2615cc8c08511010e35ec0b2854118c9092637284810a4a1ebc3f789051126228c461945b0be209221d1c33f0f12031c1d1841f8eea2f9ca1d94a887471ebc19f8789018e08741d1841d17ce2fc48978b94883b15f41dec21d07110e8e29287750a7a2fc45f38f1d0ca2515a1c4c5f121110dfe48890e486b3194490e94a885d306340fe42b5820247ea12cc775107109260bc84a683ef1e6c83f418197ae178c5e6410d884210fa064c583172d031e1eb8789018e183c0c080c9215641d444685e30bca44645e5916b176903260638789021a03241d194f915da07dc32887730dd6285a0fbc0c9018e0e8ca7c8aed07ae2494434810d25262c641de892711622e9c37a877f04922e5c2c19221088a09643a182e9175646e40fb8ba884b323343f84249818e0e8ca7c8ba701922bb438383d7067e0434149892510d2296c9498b19077a126c1d38179125223b41ac82b50e8609641748bab04921a441c44249a9121dfc37a821513b6275ca0386750ce602d4a0f824903a212bc09990b9010e0bae06580fc85d3032406383a329f22bb438389d507ae0cfc0868293124a21a42f183a70f12249c42d844b12561f84466892909fa16a48b142598e861d142a68ba713aa0cfc492886905260e9c0bd817d0f12249c42d844b125223b42c5858d0f3e44141bf837d175204ec12c8811110e1f5c21a8485083e458c222868717550ad63c48927119a1e841eb892510d2043494980c7074653e458c8ba70efe0ef437a80c915da1c1c19f829314b6276c4eb83a707421e244938929108e1ebc2be849905d61ab437382b5120a2eac17485a72912096c85c8ba90fba1a447b642eb818e0e8ca7c8ba707ae0cfc0868293124a21a452d821501922bb41d3817b02fa178c1de849b25261e24493885b089624a442388410f5e284c329874b0caa195c5d48f9905d6187c5d5869119c90ef6064810d0302031c30783d70f12438c1d185e329f22bb47ef8b8487471e2449388cd03020e8c06342bb8e1613a2064c33f07ae2494434810d05260e9c0bc8927119a060406387890f5e03243288773120a488c1d194f9083a2e5a064c3d7124a21a408692930302031c30783590f6e1e2415d83bd29f22e9c4eb89db1632296c3e983e7042a0ca4a44841924ae0e54043851d01910aee0c080c705762e24a7c8b848577249c49288c1119a06040638425057653e489a8b9685772ed415d8b9a884b0604063833f07ae2494434810d05260e9c0bc8789077a53e420ec19114b50ef649388cd074743945cd438d87ce08fe06981fa84471d2c8994191842a0f9c3038ff2821b060408680c7157653e45584181818e1e240c083a307ae04340c0892510d249443d7833f124e06443b987890ca224142908179231a3fa491982230a46296a111cb8729fa2e5a0fbc69122da17520c8c3d7021a0604492886924a205e449388cd11621ecc063860f0f6e1e240c885d9231a5024290852b0bbe543c3e986f10a12494ca5980b903ee45842c1917883230f5c0868181124a21a49288179018e06441498fe90e9a1c2c49388cd0302031c111870715e60aec57642238302249c466892911da031c11182bb15da08fc1c4d105175108fe5d38691047d0aee2c182978eea1fc211fc92510d224a44238181021a0f5c5768389071a0c349d882e904ae1752111c927119a1e240fbd0e5172d06460868789124e233406390e51561060606383d7030242ac83a85e5047e08540c683e72a6906063d7833f124e0a5c32887890ee6241429083d710b6112c49288690f660604386832903ee1764246918d2aaa537c0ca8191051e447480c41f7924e0a5c0868223052607da111c92510d20a5c3d7833f124e19443c48773120a0f5c1d3817904460a5c1eb892510d20cfc1d381790f5e249c32887890ee62414290923329fa296a0fbcaa729fa2ac20c0c521021a031c1eb8789067e060424d85d9091a55541498951158e558c20e4181821a0f5c19f8181158e0a4c1d3817903ed0a5e49388cd021a031c3c490e5052e0aec49288690f660f5c19f83a702f22e9c4eb89db0dea1c642984297821a125c14b849706521c343c480c7124e2334872892510d224a43d9810d07ae0cfc3d783a702f22e145d38ab113ae276c32c86ef0dda0e243488ba90ca61c0c360847f21360a8415286a10c02296a1c4cba70dde2e1419f83d7124a21a41d3817912561f8408680c70f12109421e873f0b9213c41c483bc892f1e240638927119a439449488d109072e1494b8baa88831bfc38e443d87ae2e9c1c684250dde555439f849708e210f214bc7b3052d10965d3838d0dde544c8c043bd924a21a4494889515620e343769298871b2e9c55886ef252619cc3bf8b18871311fc2e385df0c4a16142c18fe9172d0a5e147829315821964377909a84971b945534231811a0acc9574223970a148c7f48b8683ef2eac2918fe91779060606383d7067e4aacab189b90839043608687730eea2e9c08687770eea1dc40fb80c70f121bdca61838d074624a447688d116322bb48dd82230e0e2e148828ba90d224a545d5410d83ee1ecc063878904620e8c14b810d0bb21be42469421232611c49868441084a508caaa828f09a61b7a086c789018e) (ReplayFast.packedGroup 6 0x34f44888409080223046ab8d6911fe0e6c5e58a79031a326218ac7750f120cfc3d785b2852f1e2419f87af16420e1c3d289111182240c32986bb1a7a2eec20087e70bbe16bc5328603176904661e68425003a12a42cb8005019e1dd41bf81190d76355c6d184fb0a3a1c3c3cb82971222243c48c88c1114a227c3f088ff2936151c2a2842b232a0fa43f38d690bbe0e6c2ae8c99008e0dcc2dd8d3d179a0c5455d43e987d20fac20185ad146e54ec51645ad87d629ea28ec4250952001400e859706fe04641e68d570d76194c06787750fe2244446088ff179629e40c683eb19320e6c6b444fb8d76194406784fb2a3e230c53a88ff0c062f2227dd1110ca21f9c1f58a7486ff109400e84a9000a033c3ba8789067e1ebc1bf86530d762eec3cb87f11222230418b85df0f9216bca808bb4862f1f9c1f58a64862b100420984150f96349c66985df062a0c5c0ac862509f64252254c7cf019d109606785850879033e063801d019e148c5e1420f915212a2067c20f019e00743ba80c70f120cfc3d784250b0214742cb8b9509562f9c2d6865317da1a446d645ad8f121ebc19f94848a3b1f440674425818e2f0a107c01d019e031c28e85ad2aa2183c2cb842517a217646d1820e884b178421286bb0b5e547c46145b3920624443f845ad818e00745e1451d8b0a554222bc8c111fd0dfe3ba890306fd033e3e980cf0bae031c1a3d495031a2a02107c775018e1e2419f87af120622f4488812328960e1c59d83cd22362a02067c0c717a20cfc3c480c7003a2f0c2c08775150228845128bf1043a033c5ca820f16120d1c59d83870f4a24442b581792565083e37284810a4a183c19f87af07aa0a543a3870102fa05ec952820f0caa195c31e955e868f0f340638b95150200745e185811442289410e83e7068e190431e84570f121dd419f8d691b22334c6ab839b01d213d42b594d72289115e063801d1786160421243478b021e243ba833f0232368c66c8d5b1ada19141cd8d970ad603a427a891129ae512a08cc33f0f5e531a067c01d018e2f0c2c087890eea149410e860f093610942ed8da319b219141068d97105203a444784ff08c6510200ec51d0f9a033c28e85fb0f32466400e87750f121f3c2d680050b0a04641a384f70dca0ef46998a78868f033c28e85fb0a564b2457384d91a662e3a08cc78916062cdc1c387a5122221a4a9c401d8a3a1f3428e80cf0bf61e648cc801d0a561ecc3c487cf0b5a0014a9492c9079a16cc32c877f0ede04641a3834500a617a433a868709b21b9427b868b0fce115c20091ca8d171c045618a09061e41a4390817911f221a4470468780a60d141a38a151ff919d6581896d0dca13dc22b83bd160117a65c889bb15ce136422b8b8e8b67033c28e85fb0a564b242c287890b660f542f4858b17c62b0442186988bd32e445c68aa728da0c3c38092a929510076067851d0bf61e648cc852b0f121f3c3e680050b0a16b4a9492c9003a16cc7f4817911c221ac46690e48bab29ec42c8a748b672c0c57d885915cd16b61f595108a3b14742d3c0c71501163634886768b17555c94290e48a731f54345453181a6067a294c5d117291476a0c80ce877b1bf41de44a78dfa1c7212cc3d515a1033e06787cd04b1112e12d884522090e763ba853906b109662258005019e0e745e689f304b22f242538af509b22f2c27c93a90e1e19643cc87b10c0a47ac22c94fb257e1a4c347802f004e08941158757203e13f648f86c90cf113e61f5940289b31e24aa684afa2ba4392253c497019d09662c280cf073a1dd43c486e310b252a45c489171222238c46888690cce08cc24b8af50e02096438f83b7285e0c3455d80bb05a1125e1f493a888971f3c06741198f621e643b7857b206205ac08c8144873b0e742e5843d8f9e2d5a1cec5250f3215343ba8789067e1f3c0028585086a250c49f839d0ca6195432b8a790e1e10f4488890f114a15ac42b854702fa05ec3eb93a908b220441e9868f1216095c1c0443d8f1243921cec775073910d61f593a8877b4aec87240cf818e033c5e887d1000a031c1de86510ca62f9ca7b8bec877b1e243ba833f073b50e41bf40cf818e2f4406787d28493243c8724191910a17a2067c2490bb617243ba80c70f120cfc5f88a23144e2e5410e86e50322194c3598bed0f360e742b5946311f224441e983d515022c242f98713019e51dc892845722e215c21cec6570caa2884512860f0a9a05f40bd87d91502209c46785f3041a17a466f41918dca120406385250eea1e2419f87af120a21ac46185b502f22a040c8825925662c2212cc33f21f5064629287af120a230c2da8a8102f20e7495281910e022c22124c0c7067e09241de85cf04b22e521dec249076e183c2928775018e1e2419f87af144a28841de83cd079e08745ca8acb052621bc0bc817d02f6083c54089050be6352c43592a6877b0924063833f04b30f3459d838704b210d2124c0c7077a09242e7843d17290e8e32b865502fa05ec2d287d513f6337a124c3bd07461dd40638789067e112c5f88a23172a087412486531b462fb432286330b2616546cb91eb08b21c4434a84e70846444c6bd80ed093e308a225c3bd018e10f62128653086b47245f644258eea1e2419f9439083b24443d043bd818e15f420e85cf077a2e5220ec41d0746)) (q (ReplayFast.packedGroup 6 0x170411e832316fa2eb43a686510ee214241ad8bcf14fe1494244945501a6422c5ec93fb0bbe181c2e58445177e1e342bf855b115e22c44609439124e476447f839f0d6e1f121adc23d0b8214241ad8a7e847b29fc2da85df0e9a2e4c3748bad06462df411e85c10ee21d5c0699531179e149424085e70bc62efc5ec850f16c6139c3c7833f08b2523c5f545b597261d345d68757078e1126a988bce878f237c46288e3073908f611e8ac905260a445be8b0506470f1ca028a7e847b0f442e085b5160a0c8c3798bad047a2f3c358828f0e9a0b4c16b8233015211248428b92889310c444b84488b6b08f45e78bad1436287414a8b7d078a16d42e585cf17b221145c945b5852a2df428d8179078a17043798bad047a2f3c29286bf0d720a3c3d5874d0eaa1d4c2da88c5220e4fa45c9423d847a2df41e3823d16fa1d641479172847b17041478295160a0a4c56487550de608f21c0c381088a50a2420c3bf10811fc62bf8bbe8b8322ec3db87d30b821fc45e745c19176170438b48c38f1e52fa2e0c7710e9a22ec2e0875911862df22e0c7ab0ca217045d68bef16c6149437f878f07ae0cfc48287ef124e23743e285e7177e47241ce8b928b831eac3288bad16c62fac292878f067e1fbc2e08a7f11ba2c141ce94551725230e1f48a7e917b1bfc3e148bb94fe1d4443a8bf29153040c449c1592745223629291f4910f08540e848858eae54c2254c757095121de302919890eb0faca6548718bfe090a437c7710eae549a422c6f910891aa623782870d5121668f587372309215e38892be908b4134a6648438096012420f484187c64ac241dc75907d11fc63ab87f090730f948c186d30f9520ae1df83ae904321e441547ffa1fe200a3f8c5ed21e51f7639f86c909c91f5e3c2915f12191e7e2b385968e9b1dfc5f28ba70eb22d640028b7507d229d23a3c00516cd008e494892711c623340114745a5ce13a23a1c783244a552a389d05b20a51c265b88b6d16ea45545b440238f06008a35ec71509c91ab6236845a8d330f3c19790848d2b045c345c09d034d1a1e37f91648d0314ac2fe92c88ceb0ce43be89028caf0fac8d24655902620ec8ee45fba2ee452a095c15d020604aa2f4c39d0862225a2e1c4890a1212f22d9c4550f39006600c882102fd16b615190988b4f43a49a8455d89021b022a4c76b2a3114ce3da908c8a3b1bd4a4044fb8dde1ffa254c5d7290511263bc91d4883f1e2c34043e987c650fa1d1c6f129a90e763bc905686b71804a4843478ef2506a1a0c6eb23cd08a6114835a862f404c043804d09cd0c563b99156852f085420c424582b21faa0bdc3d51471033e46188c9120a429c35e83a4803b14242724005819e007419f87af02f609143e790e3000a17445c3955914a60a5c5c7424582f6033c06382450a520012122c0c7019e05ec2e48b950b9e0d1c5e8417b832a033c2e4801d0eea1e2419f87af02f61ec43e787cd000a165c2c282452926107c2918a431282251453d83872ab20e74a258a7914ea244438786f51206246c69e8a2d08120ee46ab4245819e05ec3e780050b96161400e8597032a1dd43c4833f0f5e2c9c5da85c3070e148c4888a6d12060fac69e8d6908120f546ab8af5077246c455d417b832a033c2e4801d0eea031c3c4833f0f5e288c5138bc31676148c2c083872896244448186510ca62f9c5f686f502f600142cb87d30b962fdc69e870917a2102448d8d5702fb0ee4565417b818e2a0410a947d17a2183c00e80c71786148c3d78789067e1dd40ca8b3b070e512c48889030caa243c1a088690b02288451280cf150209141d1817d02f618ccaaf424591c251545844195832a033c18b80050ba2161400e83150b921e2419f87af0f9a2e448718b87137e26ecaac839d171e2e34122860314a509163bf83cd284a1f9c1a2824508020d920cac31507d217fc18a83e925921d7c8cc83cd0eae1db4a81844929261f340678317000a16142e4801d0f120cfc3d7894514f628dc1ce83d5052a065453a4449862a0fa420fd493003a29921f4c315019e0c5c00285cb003a0cfc3d78bb52ab22f2c1f4860b14d90fa63f383eb14d90c5e3e78315819e0c542e4952d0b4d065637a877f0b02148c3d792c9281250943b6853302f2065412285491fde0e9c20093b32ac90c5606780c7062a00142e58bd0862b031c18a85f715010c5606380cf067e1e2400e8bc30b022f4420f8a23144e173c5ca87af2ab22fb410e85c9211219141e6871109121394950839525d104662ff919e819f0fa425480050b0a007408c85230a4a148406787750f121f345de8bb516420c541c387a5123217643f08b8709ee1b9431283bd0bbe0c5c5dd4425845609aa1f4c4a9000a161400e81190a46149429080cf0f121f345de8bb5062a17645c384f70dca21641de8bb9177617fc3bf9011068a1e5c38789e713d654a48cc90af06ff11548b34315a33e180c53242978e1e1e5c1f586030f95046606787cd019e00743ba8789084a12a4002859702320a5c18a86530d7619541bf83e90fce177ca8f88c311aa23fc312862701d213ec488890f114a227c2a385450ab6056423182090892208a27dc7750f121e942e183870c06290a1f4c3eb080234f41c38a4286ff109400e84a90b2e001408c8775019e0a5c18a86bb0ca61e2459983870f4a) (ReplayFast.packedGroup 6 0x73c2604535804608f441d84878e8e2e02188c7570ea2181442b40238622008a085c10b16f1112e81f908a86231d5ca98831086f329341ec8a368047008c2a6848680472994188844b0046177c11e877f0eae17945ab910114a617945ab85810f061f442ea43118622008c1bc85e7090f008c2ef823d0eae1d445258a65018e232416e87bf10ae24a4a328a7886f329b4188c23d06f2031c01185350bce2d4411e844b004614d42f18b5706f2031c3a6834d0ee21c245a4945515b6121c383829507b20c445b04487804614d411e8379018e1c245a4844b0bc62d5c2ef84868e13008c22585250bbe1d342e78753102e2d7229ac23d0a6a0de6384837916e246cc57a43798e12112c011823d0bc6179c5ab882b06f21f5c8d9893f15cd1f5e3eb844b0b9e0de4384882b0a4a008c2ef874d0ea646cc58047d78e1220ac01185e70fad0de6384882b0046179c1bc87d7a3662bca1bcc44b0a4a0de42e7881686f308f43b8884106f20a8c1f6904504ae1f5a1bcc8410e9a08f422587830ca21dc43d087d71222243ca1c892120ea0de456d48418e061d3411e844b0046178c5ab85df0f0619443b887570ea215f42b884450cfa23a447588ed2872249c48b884128aa2b6c3c192cb20e921068df8ae6902f1d3411e844b0046177c3b887570ea2205a415c23d0896008c2f18b570bce14942ef874d0ee21d5c3a88ae316de51545b485cf0ea62de440bd557226223742be88ad294215c23a9c7710eae4ad42be91308e13008c41d87530e120f4c5b885e716de2d14383823d0f06414c494892711da2334882886f16f11c263a9821910761f4438447539076112c011823d16ae178c5b84709847a1e0c3a6877116f61c24186830f15460f2c20c8b4507060f6ca0e4709a18e4a2a225c709047a1d645a680c716da112c5cd884114b5112e11e8b4d018e2db41df8aed07b61c1c4ed89d70046177c3ac87510bce296c5cb83e31056460c96d8199033a0a3c36994c900622ea4229844b017e4fd2384c23d237e1c22358c8fd16d5121e3bf86b0890b4e2c40b40238046121411e8759090d1c265b68313818e2d32011c485047a1d64011831307d216265b88535818e2d52085c0c716b9008e242823d0e9a1d6429a810b004612a2085c7710e9a08f4085849b0e12183c29287830a72237445188f7121e526c49187a10afa161c2c487532a961b8c37f871d0e3e24a4333827501d623b427f889d0fd2210c50591c913d11d4e08584850eae1d445de94550bee47242b88b0316c22fa422283db24151c26292878316ae09262e58539049114d6085823d0e9a1dc429a871b0a4a126c3c187d116ae088429c88a311a6151c2a2911f0c4e0564217868d81d208242d8d0ed0a0114e6841917a8a6b08f42e5955089530fa4241cb61018e2dea085c10b0fa2121411e87590906121e5a680c707d22db2241c23d16ae1e0c3a6858b062608f411084850efe1d641f48709085b031c5a44313910a1212085c485047a1d343ab810b062610b41108b9122aa54c45e6442d97560c4e0858485047a1d343b887572a961b8c47087431252058c471866704ee54c411088d109060c4a110c58516ad042e11e874d0ee2183c25485392a961b8c37f88e10e8624a4492816311c623444608f1d0cce1c7438f803904ee0c4ca4f8023073a10b429a8221137a2e242d785b10d1a121c08587d486271bfc37188d10e3a1c7c07588e31e3a119401c8b8513b22e6c34184810626459229cc485047a1e0c3a687570ea22f345d58b9122aa45a4831857d177a1c0c2f991d30ae112a625484848a33058407490ee890b08f445d8a5b16ae2464242891f11aa249446088df14a6176c28c448594b624642928753112e08f43c1874d0ee212144d689a916f6552c37186ff11c2527c3a18929124e24942c488e311a223344608f1d0cce47642d7842d04ee0884049810b0a71121611e890b14b624642928753047a22ec3c187ab0e9a19441a687711252249c49288e311a2229c48288c12936476446f85af0126042c35786b7090a46fc53d88e10e861c7438f86670b0e03ac27f82790442227441a87d904720c3c4b7490baa9629ea3a9c23d14b6172444b88bb16ae1d5c3a985cf12163fac5b8490b94b61d4c2e785c90eae242c53647538e9a08f452d802314f6294c2e4891f047a22ec52d8b570a331464378877f0eaa1d4c9f4946b09124a3c151947125ce0aea49fcaf323922c0248fc8971499246644b89191499008e011954a923329b411e88bb14b62d5c3ab89189237114c27249198bae242e0cb9507228d21be2f8886e91fb031c5a548e18f06552c90494a8917722ec52548d5912e08f43c187bd0e0e232245dc8971176233e3df88c9949a46fc51b48bb847a1e0c49388cd21ca296a44bc23d108b031c525429787ce0a5a35fc57f24011ae60dc84bc8d63122438585190de213942ed92e7251d170656c83d715c10c8e1868306847b170411e87cd17e508f611e8b0506460f6c5b1432394fe0c8c41d8b7c86470c8c53f45b58a4a10c42e7854a86b717dc273432396c608f45828bad0e9a1dc41ad8323177d0d6e19f878f047a2c1438387ab175a1d3432887710eae148c482886b124e23843e281790bce48cc5e743238f7e0cfc3c7865112522494434943911c22f3c0bc905d08fe12345778b92847b))) (q (q (ReplayFast.packedGroup 6 0x25de32d865f12ee264e6838267050235824bbc4af1a620e141a686590cbe0ddc63a899312ee02040b2825118a1264e1a684af1a62043c62893131ac125de0a281e903c207cc6488cb9187a036c9c0895da1a2208c10447fd809e01445624297852e0bbc36b86c50cb60c14584832105a6402c4ac8a80860b1b5c3b5817d22fe25741d9417d970205f459d429785de12bc3b5875506ca0c143fe8a810eaa12bc3b5836514060a5a4acc6cd0dae4faa14bc29716111ff625786d70d8a1ff416b876b047a1d544f447fd86422c22182c65b20161b3436b86590cbe01c40268977049e0c841824547846e33ba177c2ef0cb6197c16e826b0a8e096c684840307f62e046838d030dae1dac1d989930ffa302c15989588ffb341c2578d050ed6196432f87550ffa06c41b38253152e0abc67549938ed61b5c1d984af1a0a1b14156935305ae1ff43b586d7076612bc3aa8993036246823fec1b1268d151e177865b1422283c5bc87fd0a8d2b1663a83771a0d151e32d865917c21b5c3b5865f2306478c59a8ac504a6151a4b2c6d70ed6100c20683ac8ffb0fec55b42ef98b60a5419f865b0cbe0b7413584af0e0a096c8828d051a1223a44778403080a21a43f18d0319520e9c17780e70ffa259262dc65b17d92b761ea897396f2096c57244af8ed6102436b8401075a1b342098c03060612bc68b8d611a5e35cc1708ae515ba25cc1cd837b1942321c0b49376890f121c5d84c31a42636ba611c6590cba4c1a601c65b0cbe4b825fbc2b3056e33b25edcc19184215045fe4bd3978250c24d1c9a31422096c4bb4bc9a62231325e0c199033a417a509ca131a512ade36b876b156d096612c8b10974f1b3436a90c0895f196c32f828d04ce1b3436b86590d3e104c3e88401060626d432d8bed16ce2fcc58484af1761219e1a0886725252e8614689d497230a2c3a34a038cb2197c5014b8f99f6302424f8cf6971b30642508d76971332bc1578cb8970f1b5c362904a93271b3436a876b0d8a2c444c99023152d2dae6098d4f093e354a4aec97312ee4f924acc95d12b24f925a5c2e319512cce23d8746964309f48364aef9a3233bc1588c1095c309dc13c8cec95b309e4073831e9587196c32e856908b52ade9f283b294734d0c65c4a21861e2c2250bc76b0eaa55723a6c6d50d8a1d32503c65f0cba281a509cc550a82347a505c1c50979281e979909c8587196432f82c314070a0c12749fd8daa1964362865d08e227de26184428b4f331460c8c9301c205642d349e9a50602cc82f49e7822e4de24ecc35106a63c6a4dac9b517b1275623c8746937b008ca8190329373056410449b596ae2e824d6c4772175107e84f9061083d26a65ab8bd89317062c0fd442388ea108a4b7c7830bc6172c3ba82210a724b124b5c2210f4925460398598927f1c5424484ee923f01bc03985a08e1f1c3c3cb883c923301bc039859c92171c2c24987b309ca1cfc274860127c523f60d085d72a1d162e3c2858a91c3013c029857a91ab1d8487043818f16096c3df83db1252249c476885b0702107a45dc6171dc522b63af91a4914b043c8de489f80a64f3a44bc48909621084274488581de0b1e163841890ef0f0c39a487583d24e22437c3c32809213e06a91532369210e24494a4907741d4830890c906b11ac22d45c78f6652bc2e347d98a461e34a74477f892a0344277474d816a13123a3c65b0cb21a92354c3d725991a261468396850f0a1c1274657a4de0ebc1d887590ec20d2c36586d3055250cc8b384210061156e24d85dc8a8f08dc67a44f987c63fe221ec09700610c461108bdb0afe2f0211ec023007e00f41b441958d1e1aa434441198c363eaa011c23d06221e1c3b886570b021e8408c8023069a06542a3843c832b08f418887870ee2195c2c087a1121e227c48b88ed0a4613e40118751032a2934464883907ca46fc1df92db220a177c3e38a790ab611148b345478b9617842c085230f0e244448788a5113e151c8fe90908c13111491041198c1208f432b83110b02148c3c380230e9a1dc43ab8751023254043e683fb0b920f9420088410dc652a448b891111c6229433391910a8d182627c8a6c8a6b201c3ec8059024d13e6011875110e90ef61fd93a8803b122400e43118a6a008c30293a90e2a195c11e84f9000a0e643bf822116ae20ec16e874d0ee21f341f5884106221b8c380884f16ba0ef43a3885509e22d24222913689f314d4011875109f220d45a244f98a6a008c3a888430c1220e429a8023108608f432b883b0efe2d5c25784f916f1210e11e8657004621bc43b8842895f1e24257910490ef14d401183e5275121be11e86570efe2d5c29a883b00461d4426c88350a6a20ec16e802306222de2427c7850f122d7229ac83b0cae008c11e874d243e20ac29a8bbd0f9e1b8c38083e516ae43948c48917156e2344aa1482b90562d42421c7cd10832d840028b7a9077195c011823d0ea220ec8df884110ee2d42420c00510ee2dba41dcadb15e6001457188358c0a20e2415c00516dd205e13a8319109e20d43f487d7801608e2332c42f0cc91dfe3e780228caf296c011877f0ea2195a3bfca5b0c16008a29ac7cd0047008c29a8bb08ea71e1c8274535804614d23a3c39d11c6245c2c285d121ca1d248984709844e0aaa2eac5d5097914d629a8a808bab) (ReplayFast.packedGroup 6 0x34d40ad8209015234d45fa864f047633dc083834d0209041e9898d80820b02a469a81230c9e2fd411d8cf70586347c13c882710c22094402815b006a049c0968391071e002408381050f121dd43f489030b0e107211dc82710c22094419880502b600d413b835327e6049c1c8838f0012005408381050f121dd43f4823904761fbc37588dd0cc90ffe32c865f050e0f2c98940a98cb62b1405443df89aa30fa1dac1ad198902a61ff8833024600d43b4876b0cbe19744268c031a16012457283b51a3e09c40548cc502b2151c6b189a305ba0b8c61f804d113a0f7c01d80ed012a00c43fe80d487bf22740548c031a160ed468f82710092213401a8c1907be169a44ec3b51a3e300c685803500920ffc4198ae504e202a466281591aee21342a38d6313460b8c61f82dd15ba1fa444e922b00fe01ec91685031af2183c2d049a395ba213489f454784e201241708add227d02a61da8d1f07fe20cc6018d0b15ca201486486d50d8a02a460c81ab192607146be84bd213a48444d190e2815302a41ef934f0162324c5c681af1af90f7e32c865f055a0ac49178cf6876b0ffc4198c031a162b948648547187e0f7c60c808b076a331405682ad14062b4467b43b58a8e30fc1ef8c1901160ffc4198c031a162b94024884d219200d40ac83b519ee09bc3f4880101810f7e203865f0cb2481467b8c031a160ffc41988051a9e0d5c9ae82ad07be025c6498103024e056452243df8daa1b14a3384bd037207146498cc502060f7a2a3c3ff1066300c6858ae5100a013459a8cf70a8e33140ac8afd0076025482f80ff0592353c5e9c357024d0b2636a86c50592073c25e924e95fb300c68583ff10662b9459a8cf718322bf42038d4e97832e345bbc1bb1af92cd6026828907fe432432c865f007e4bec1279205069a0ab460c924b269e054464989e718ed151e1ff88331806342c67b854718322b465688d4f15fb0adc9ae4ad198320ffc4198c031a162b9486481ad038e324c6be8b8d2755151e0e1854715a2353a572cd770cb2197c07580df01ca03a468f8c3f183233140e192050a8e353c67b8ad1855a4d72426c45d10990ffe60183fe948b1044662484d8cb2196c52243ff909a358c1ff83fd1a3d0ffe4268d6315a2039c1ff4ad19a1609c44268d631a16012401a86590cb62b443f2845d06c23602568c15907ff0ffc6624a4586c24d7a426cd0b148a342c42684131a3e09c45688d7701d60c7456ec6590cb61c6c34f8d8095a3196c562d00d1b0129161708a44952f079c8a94a4f88de1392522cd1f141f25cc6c046ad8a9a196c32e85530ab235e43568d7494172b0c6ba42c38ed61d5416183672699268e3248d7892e7196432d935a92b311745c8935e90f7070c6a745478daa1b14505924e87bf056409343b594060ab40564385809e448a182c18920bd0a5e32d865f05ba0b9c1358d0a84b3036c0738c3883c331c40878c5482f7196432d865f03c22d9c562817b148a094c12c82dd12e60f7c43d8823076a0c1414b8267132601dc4ac8b1116ee2a942a38385046e08546768ca5095f039c104430584b20b745228ac5076e0c121dac97304b229140bd8ac516ce07841e984af0d9a1b5c3b5825706f60dc4185854718e6079c1da497384b229145628b6703c20f4c25786cd0dae0e640be897304ae0dc4181840d1a6125ce5228ac5073205f40f083d304b205ec36686d7052e264c7fb429784b207841e986cd0dae2bf418142598cbe2b1432c8a4504a62d9c0f0865b04d6268c675897307320f5414b82589347197c5628659148a094c5b381e1095e0dc46778ad10cb6268c0bd8b6703c20f4c36b876b15ba096c1da8a0f178125ce4b9865b0cbe09ac5628659148a094c5b381e119d60f0c12c8a4f046e2a924b9c65b0cbe09ac5228ac516ce07841e986d70ed60eb40be89731a0d29160f083d30ed6478c5228a97166a2b9257ec40d1a0d2a5e0f08b67148a0f545844a4f96ee0f5457e4a4583c20f4c5628c5a82f719640f08b6718a229dc56283d3095e2914527817b17a631945178237152d31960f083d3158a2d9c6288a4f02f6316e5e986d70d8a0c848244c5183c20f4c36b876b1fc92b4614b8ad097c31b3436b804d00a20c2a5e9c6cd0dae196c805934d06052b1656281e107a61b5c8c18b09166b2d9c0f083d517012b160f083d3095e1b3436b876b0cb61d54562830320160f341b24ac583c20f4c2578321081a2b122a3caa50cb22ddc257865f04a6151c5884ac58d9a1b5c3b587550a920d945018302952f33bc6808371047a33aa508c6590cb61f4434f41e183c22d9a177cd6b197d07860f0840d05dd264e32d865f04fa099a4acc95900a21b3436b83ed217a25663b58bd285df0bbc36686d712b20f9c7fb495983c225641e68a4492b325641a681e10cb2197c1e183cf16ee094c5528237132525de01e865f0cba0274088803092b307844ac83fb1ae5256632c81e1079e0bbc11e8959145e219c53b42ef83c20f3c4bb82ef0cb207841e68ad1052e264e1fd8cf492ef19640f0865f079a094a3fec1f302410a5e57e8237151108f632d865f0502099a0f0c2ef052e35342578d310ffa1dac3aa899318ea25dc11e8367114a043c0f081f320be32e461e808902be036c4f4c95d018525de4bb8ad107ce29124c9c4af1a62196c32f83771325)) (q (ReplayFast.packedGroup 6 0x58431e8d78852f005462e81c1198a072c60c81b5192607342d28d4e8153005462e803d01520a5c3fe887b07be0594087858f036a072c89181f50289163e00a8c5d07be043c14b87fd10f600f46be8a0710690f7e14b87fd10f61b543628c7707be163c6be90e3262e12f243dc75d0ed2013c02985768ffb36043fe886180e201cc3a3484d8b8a151e36a86c50a8d20d601e905f0e9a438a3fec2970152159c63b858f07be35f400a8c5d02e21b5436290e326c212f22d3cbd51752172c5e54297852e005462e81710ff90a5e00a8c5d052e50ac63b83df1afa00f46bc85a7140e427402981a91aea33142aa861f14bd1ff600a8c5d052e50ac63b83df007a1ff44a88a068ffb005462e8297285631dc1ef8d7d0daa1b142cc84772775169e00a8c5d052e50ac63b83df1afa1b5436285a7198a151e0de85468b4f005462e8297285631dc1ef8d791afa02a4362865b0c3e295c5348a5f0b9e155452889151ae90f7e00a8c5d036a0f7a2c7c01518ba00f432f865d140e4bcc1efc1c11926169c66242978152005462e803d0daa1da436b8297009e059408791f103ea417c05380b5039635f42e290e2852f31dc14b83df19250a5e054801518ba00f408883b5031207c482f8c3f1ac601445f08d0b052e0dec4b143df8b1e005462e86d50d8a0f7c0e081bd1afa151e26290e287bf163c05486d50d8a33142d38d7d07be151c9dd47f7809a47022a3c5a71afa02a400a8c5d099a35d43fb90cd0aaa151a3fbc01518ba187c2a3466582a6042499043df81d2036c1ef8d768a8f151c6bc45a782a6005462e81cd0396353c60c85a581c2041c86f93508b1f005462e85a3031a324c84e8109039a07040e58d4f198a306407081072471161e17293288a8f05c420ec4770b3d08e6087905e82b707d42bb413d8e6e1a7a054c6d50d8a02a409e84c51afa1da42df90e2827b35fc0548d7d027a324c2d286d50ed216fc00a8c5d037a331430a8bc6827b005462e813d0362306209ec01518ba0ed461f80a91afa35fc0d48cc50c2a4e9486889fa815302a400a8c5d035a04f46bf801518ba35e430c815a827b005462e82391af206d40e681c10396324c6a78cc51832058409e43b5809a25da1c7cd75059b196c32e8834847302a400a8c5d035b05c49b040a9815235dc6bf801518ba186c0ad40a9802a3174054815b83823312054cd77002a317407480a91926056c0af8d35267233dc0e681cb041a353c60c8825056e43249a7415b8152324c00a8c5d039a072c6a78c19027b4c9c083c2ad056e0acc67b8a031a3d04162c782210b2102a600a81b518b9005600a80a91a6a048c13c82771a3e0b0c67b4015820a35dc0548d3502b6005463b8101027a30640d681271012041c41b841c835b02a469a86590cbe0d341a9835119ee353c1668252827b005463b8101020a35dc0548d3502b603940838127069a06b2083c101008e35dc0548d3502b600d432d865d10062024407909308ba4d7c2308d7508b6153409e8377047a342a00ac1051aee02a469a815b006a013c1c783b5101212bc2a38c3f008a1f948648833020e33dc1a9938f024e324c07f8015047210f460c93d7056e2e345bb8d4e887b197c32e803b0879041e0828d77095e00d41c780a91a6a056c2a38c3f008a1f9486483b51012013c091876b0cbe19743aa803f020e0d341b3812701fe040c0188c93012e30645e093d68a8f0ed4404804f015234d40ad854719ee00fc4f38c930206049c1a681068a8f0ed440485471a3e04146bb84af071e013c0548d3502b600d41a9938f024e324c004801513ce1f9401d883318320ac411c4547809e02a469a815b02460b0c67b8353271e049c64980ff13ce079c03a8144895f03ac0748d1f082e33121dac1051aee20dc1da841d81d6037c5728d1f187e342c1fcc27d05e641b21dac1051aee0e3c0548d3502b600d4849804b1aea0ed42378d80876b00d40828d77071e02a469a815b2126011461f804b1aea2b0c26f8d791afe185c0248d0b015234d40ad8bf50c9e19641da836d19ee0d4c11d89830426087466243b582461dac32d875520160da21c7c45d08ce11845058d78820b04146498103015234d40ad838f069a049c405886502461dac3aa836906ce196c8058d0b26c6358c1da83f919890ed60828c93020602a469a838f069a048c3b5875506d2056c0938805104a0b0c20e438f820a324c08180a91a6a056c1c78127100a20941da8cc5141e10762578d1e876b105c1da8cf7020a324c08180a91a6a056c1c7812710121fdc68f841d18320ac41c8441d9a3e0ed467b81051926040c0548d3502b60e3c0938809106e1074157887a883b481c685823d1b010ed60828c93020602a469a815b071e049c405886502461964161836d1a3e342c80d8371080a358a1c8c08d01c602b21c7c0a91a6a06b61a9810719ed04160548d35020a33141c78351035a353a1c7c105198a02a409186d50ed61b1432f865d0eaa0e3c60c83b519ee0da41c88d4f26de0adc4a58947035e4bcc6be84c5151e2a342e78a8a876b0414662838f0152048c36b86590d8a197c16183b504a606b416b43b581521dac091875506ce0e4608283b4871f04140d58cc4820b02a469a815b0246041407380e101b6347c60c8c3f058600ec0db804d09aa279c9b98d7f18ee1ab415a41058152) (q (ReplayFast.packedGroup 6 0x492c9cf43df8026258c99c8a168027004c6d7406b83ea2292009c963002a094461180bf1296188c00980e70826348a009c0bf1296258c00a8251184630c41ef89cb02c2196432e8743006a1f9403590c9100a2244221801504a2308c1ef80bf0c46360c24d84b7183a02bc0078013281e15fc2234743817e252c3118963002a09446118c3107be272c0b083830cb2197499e8443138e1d0c60e849b27b21f924a5c0150cb219744a58251002a308c618896307be272c05f81610706005461180410cb21974986844300e612dc9a087430fca01ac86488a109fe360c60e93ab192a02bc9eb9007188615544f38c7a8e8700d401b80330e862ff24e5cc030aa5272600a82510cb2197499e4963802a094432c865d1392258c99e8c2a939309b432d865f1a9209cc1338d1692c7258c05f8a0b002a09446118c31017e038401980150cb24b9c9e48d8e938f317c0da8c9492c702fc00a825118464cda1efc3df0029238e13a82791a024ce46a4489d851a3f5a3a1cc092672304211cc04f0471094600a86590cba4edc128426f84de340a39dc21327de0c62128c0150e760942356c0e701c23032334c16102a631fa2fdc5550d050946366801504a222722a9c04b009234321c4c60d09c9094612880bf262a0e245ec443f8d5a361a1c4c0bf040e1d743268389138e05ea1c4c2510cb62fac05f82070c9a177c00a909f125217ec471843f009a4c3404182510082283c36a87690ed61b1432f865d0eaa0e242a984c3091e00c4334813106d606dc4fd81208cd32b241a386691671154e2a980148bf7258c00a43898cb22f92128c0bf04a200541c1843f141e4c54103875d0daa196432e844322fa12bc32685df0bf61d0c4e3817b213e249c466944b22960e245dc49c78f9251d23a1c2070c9a0e0c3a187d1138d1d0e3ba85df0e861f3c0bd49c78cb62fa22fdc65d002a1964221849b017e196c2fd89cd13962ab45d18c311b5e3684680816101d249ac11a87e88bf7197400a86590886126c1c18c31017e17ec4e489c71b5e36840b080e924d61fa450bcc0321e917ee3b985fb0dd62ac2257c9a9173d094612884ae941f1b5432c865f0cba093c8be8442941705844fec15f1a7d1d16136906d21e914fe0749370895f196436a80150d9a1d12128c0bf002a010436a86590cbe01341ef930d010a09442a9917d049e12bc4f3853e93f707d42f8814a91732f645ab8b128a7f30c46d78db51a9232846c78da118d63404981804b01d200d429f8277025512be026801500821b142a9848f20be03fc1ef8c31017e4c546d78db518d6077445c4251802a0f7c05f93150daa1964362865d076a110c261917d039212bc81e825093ef1b3436a80d5134707e4272425199423684643947f03bb36bc9bf8d8e817f00544fb89fb017e094420a83df080a0772257c76b0cb2197c3aa8365049e10fe042930c83bb105c10e875d281a07740df81bd0d9a196432e84af08e2135421f87cb123b494c3e944af986236bc6da8d491ac2363c6d08d2f1856058c13c804b01d60acc250891c83bb010436686d70cb6197c2a9930d010a27f40ee9471082e101497f425193ee00544fd86590cbe07140e081c7261a021420b8415142e09446978c2b1a92358468082b3134631aa05fc9f7017e00542578553185a1b5c32c865f081e105c20a8a17187a30e48428c3b04a60d4461a82af152912be39d84ae93f71ff400a49f7802a196432e93b719cd268e36b876b0d8a1d54119835306d20b5454a4977997e32941fc8ca901fe31343b4876b18da04841bd81b724ce32e44018bd292c71b548be855292a30a3481741dd8cbe1974026809500621da43b581df03ba04824a5c49b0885251e0a882b492070ddc93640bf802a1cec05f4305830e0c1205fc015017e1b3444ec6d507be13a2257c1bd038212ba41ac6cd0daa13a2196c6590cb60cb239dc47126190cb639d832c8ffb196432e93b68d5b36942aa8c808aa7196432e8442895f1b5432c86c50cba27da21ec2af240d0f7e32c92e6871f36c46c3855919010a5e97b82970a9e154c63c42979b0a156463f4107809e045c21e40a9a47e02b200ac107015218cc08380a90c8a00540d9c6d50d9a13aa00ac0a9020e00543198d7e802b06cc6bb84af052e31dc356804d002a31744bb8c930152183c86683df19890a5e0d98d77009a005462e8107052e35f4054860f007a043c82f8089012a30645c680e5015e1fec45093971aea0e162368ac28367041c32280a8820f02a43078d7907be33140b087fd020e324c0d98c7702120e3c09d880f13f506ce00a8c5d036600f4027810f20be025461f83df198a036c0838c930152183c6bc816127a906ce08383df198a005462e803d183203840d98c77021e0e1400a8c5d07be041c14b8769198a306407081b318ee1b5436284c50b8a35f436b858f021e00f4026910b20bd06ce0838c930ffa0f7c6628d790152183c1c790cc820f35e41ef8cc502c202a4307801518ba0ed40d981b1187e353c60c80db020e022c99247fd9af20f7c66282971afa02a4307801518ba35dc23380e90ffa324c1da81b1187e30645c693c727ad1ff61ef80a9052e193436286d5097a1da46be81790b8a17dc2c745a58aaa43322c7ca5314b6173c53643df843a02a21c7c54d0aaa0e3a14bc0a9002a31740e08cc5052e) (ReplayFast.packedGroup 6 0x4c3b586590cbe1d540499205017e07d40e1900f013631146168c3d186a15040f0c3571631026e0308093017e07840fa81c501be087c12e809b1b5d087e3b486d50b8a004c21586c5097a366487182170b1d026e98b82cd04ba31ac04d8d8e83eb000402f801319aa313461985410202037c0948ccf10064c5c166880f2722332a0f0c0010356060e61980df020e333a05fc65f00c21964902803b0002017c06b87690ed60134055812103560c148a982f712ed024e0008093195e335462680dd01d630cc66784d1262e332c04dc5550135024e03087690ed606ac09080ab0126060c6228555017d060e2a680df01ba348c69482cd0aaa3482049c183017e037c06e8d23262e024a05fcc39188202fc9a441838ed21d74222857701260374616809b188902ae01d865f0cba1fda04dc0130a822e5a049c0130856284c5cb40618002017c009842b0dae1b1403080e30126060c98b82cd03c234846578c711a52155404d81c1038e315450982d7020220340558aa88137004c21586d50d8a131404d8d2a83c3060c12e8001082e339a0c1c18300c1024e0308093030703940008ccf01c6105c691409383ea018407180d9187213440c1817308ee024c0f041f5882e060a0f0c75d0ed213542bd8598830701840718001195e0004083409380c2038c00080930306191c0b6418381ca00043248cce81271d743b480930be215d2049c0610126038c000864b02db32bc083c25d19cd024e049806101ca0004009842b0d9a1b5436284c1199e31ec6c18d930aaa041c31784e4820f364c0098d990137128c29e8b8281270184072865b0cba0b349da8da080c3018460d809b020e000460286490eba1da432d865d0aea024a083c001180a18e408340bfa62e0b3204dc001180a004c21586d50ed2026c0e081a9109a309204dc0611836026c61380bf059a041a05fc0130856018460d809b184e4c2c5ed8bfd017e2ffa083c4df183a037c5fd40bf8a9a040402f92408137018460d8001180a1d743b485df013615d40b9846d0b41026e32d865d01274ed4615406197fe026c5fe810100c21564009841b0125018604d8bff017e2fec0838c1d01d630341fc8c0b17fa04040008c0500c2104420582c318224dcc4814107984e02fc26a8bfa817f037c06e81071839026e5ff8001180a05b404d854d0ab215546138c210c6a02fc5fd80df083a307205fc001180a02fc60e80eb082e303204dc09b183a03ac6068001082e301204dc09b17f60374083c1071819026e009841b17fe0ed4600810901250006070809b00024d04083c25d185502fe2688c1b0ab213546134001813603a402f80d7002610ac36b876b0cb2196c32f875500764814000853f059233ec026809507f2354c82f8d0f01fe368408381e1192a0ecc05f8239065a060c1b58c5f1aca202c1ab839b10ca40ec51e936303ea34e442f932e83c3197c32c920519f6004c21586d50d8a4bd462f935d055a1ae405e40bf81d2000463d809b1b420a2c29f804d0076025482f80d70ed21dac09080bf101e208c106812f0396021c23d9314836f0a2c04a803b0eba1da432d865d05ee03544fb81f9276a404c0b88574817f03a4000809b1b4214fc026803b012a417c07f83f91a1e017c06b865b0cba04ec09c854d06f64ed405f8d64820f03a400080130cbe026c32c920519f614fc1fc8d0f009a00ec04a905f01fe10ac164805f106220dc404818318f6499c08383771aca0ff469c41839aa600ec11c8bd318bd041e02f837b24cd024e02f8063071d000604d825d01b63124268809b000206dc02692f5020e097432f8659240a036c02f8c871a0209446358d611b1e1564048c357056900060f0804d0076025482f80ff01360fe412e865f0cb2481402b805f00c6018406b801300721d74366864f09aa13446db8d8f190e345c6508d0117f2106c11c832d043e31ac3e58d7302f61ee43dd86ad024e200c404888b10361f5441b84470126024400093850aae179c360866303060e7c41746ad98d6197c32c92051a020d5c98184071ac10cb60f982f701a9097623c832c83c3026c04a804d0076417c3b4876b026e048407f81cb03c20fe402f806300261354268825d1a26343420d8559071f4f0409d425d8ed21dac09b812101fe026c02f80d704ba4c7409c829706ee4f4c1448d450ab234da12ec09b00c620544078881104609746c586150419097609b80130836111c2ac82971b6e11dc196425984ba04e20f0c13700be018c00984d509a20e3c6c3813b08364f0204dc0e701d21da43b582590d5a348c02680950076417c04d813703c234ac0dc8443839604820f0c0e70d5a09640748d230136013401d809520be03fc0f084d51a59078630a820d1046203c98e854d0ab20b34690409b809a00ec04a905f03c231c40838c8f08861d0c04d8805104a08323a1cc71020e1dac3aa875d0ed213542e3804d0076025482f81e10246004c2158543142634ac259863b0bb9110e63884d51a5a041c3b587550eba1da42e3860f0c2a34ac1efc4b30bb9094662484d51b6d04f632c865b0279082e070809b23ee4eaa096c103200902fe17b89f6802b082c0964013802a503400a87fd0025019632c865f266a481487a401387be004c032806104da258c00a8251184602fc32c865f266e31ac50b92fb049e0d3415689c91856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266a020c03b142a0b24020830f056a254a020c2c9143601d402088f680eb01d401d8a1505921c1c38f40758076285437286e71376254ca39825105aa26aa020c9210f7e266a01dc2c903ea06144c6803b14361e0c19683c3135500ee0fa804105ee01d401d8079143601dc15887d113ae16841108dea80ef07d40c28075007e01dc1cb80ab1e1907d617b803d007e0edc50d82a3131a008c7fa81f485470edc151404180820edc01e803f057226340118ff5133626ac0638a1a857301041db82f705470ee44d582a31281010616482f70522061415c8a0500820c64504432d867648d218cca1b0f062634383899b01560f6c19c885c857306144c682c905ee0a4415c883f11120d020c2c2c905ee0a443838185133617ac4d542f785ee00ec01f890712a50bde4a98a1b007600fc16a890113550b563c183b7059248d419d83d113190b2600d896c856b0f3ca3942a3807a00ec0c5888684a300ec01f829d07824b5210fc78d0bca1ef2020c6ef007e01042c64185804643e205fc92911a21102054c5690b31016e37f871e8037016c00d803b007e26ec4a982990df20c8416a405b9436087c4c6801b1376275c01d8041015226ac3da82a3074601dc03c899b282a28145db805a81530e6405f401b93ae286c3ba801b0f06126c3d58075007a00ec0208077133602fc8df898d072e02ac0c280a91bc236fc607853b0a8230520c2c07500f21684a8690a30bb902a64eb8a1b017e46fc055807700ea0e5c01e804100f202a47bf859d04a23e042e7818513e1094601e80411efe128c24f86451f0d02a64eb8a1b017e46fc055807700ea0e5c4c682510c7a0ad424f803d0592150405442c98c82392215ac03d0082391c1ab83c31ee1094650d89d700ea00f401f804100ee01e405f91bf072e02ac1288e3f1e1e15042a1849f1e263c549e18f1084a301d401d803f00ee0e5c0558dd0843f006c8df81f59356031c4cd41e18e9223ca0dbc65121a9060e1598f0882db3abc1ab8ecc821b034c9fa90448037286c00d810793ae02fe4cd80051355006e00d807500ee01e48df839721420f0c0c587cf0b4224dc50d80ab044200f401f8f751e26392c1ab89308157266c4c683871435006e50f89dd00ea00f401f807700f2267c8df839713220e1c00d89ed0b3a16047898e4b01530d5c1e18f748037267c50f89dd237e26441c3807700ea0e5c01e803b008201e41e1801b1efe4fb40ec401b93ba42840cb89f502f2287c3ba91bf133e26441c3801b06721e242e480a90ad62444316896a803701d400d886f028902a603a8079078645fc3b0876d0aea18f42d0409381160364054923c81231dcc42a405d8ef244c202dc03f00821bd43538676801b01244298e730122003437886f500b90156078951a801b0244429800d0dde02ac02a8e8d009239cc0498091001a1bbc8168e6d00b6371424f894d056239d43978e9880ab0244006872d1d3100360228e0110a6003474c80bf0126016c6e280550122011470080491ce60a04335866d1d0e39b424f894d056239d40788334817f0124739805d10a5024e04880491ce6024c429405b81220124739885300b6024e37986f700bb3a64140846f0d0a1a8a02dc853008a380402a84d11d1a03b49aa80910d961b0c6428c83249e126c25d8e9500b60854734405b80b201749e84055808a38040248e7305fe3a141798e7505ba0154004800700ae016402e805b0126402c73680bf055a041c73f82d10632205c4258357103638d40d88e5b073605fa083c3cf017f01247398093201639b40228e0105e639d4048800900ae02fc15882af1b8a39fc92784b9096a073c0e181c91d0e3a3474a8e691c6a18849f840bf8126011470080491ce60bfc04886c310a6253c05f895b0f961e6480a8e98817f0124025841e81270124739809310a502ae743809b88d20432006c4d11d19002e02a800d00160024003805706ae14d4923409190a60124739809101271a1474c409190a601247398091190a01147008c83084a0be2048c0451c0201247398853190a320c17d82f880c74824a2540618dd2129202fc0010ed21dac030805f18da06f40d58121015630bc643805f01be037463d825d18e1017e030800101ae004c21586d50dae1dac362805f037a06c40e581c91912336c65c83b300c6024466784bd01be12746198b690736339c0db8cbe81230004030805f037a041c031c06100be06c400081bd03921da436a81cb0b8a336c0098caf01ba03ac6198ccf015604c4048853d19aa018c3628cdb0dae0b4c6528b890c8a49d2048c6d70d8a018c1698ca517122ac2031d31319cd017e030800100be018c0098091035606e46268cdb0202150c09488031116024c65780dd01d630cc66784d109aa332c9cd8ce08127000405f81828123018400087690ed6048405580911866037c06e816d199d02463b4876b0242024c030803b00be1b5432c865f0eaa05cc0e281c30b8a026c06f80dd043e191c23b85990a9a0784902825d201e07d46338d5d012233fa0fac0130856438c24d874d20be31ac02980130202150c406897f1aa20d5c67c41e18026323c6958c550212150c920409b838a004c0b980ab0cb2197c6168c470a86026c9028c392692191c23b85990a9a493204dc013015607146238543038630f43b58755201e078461a409380c2) (ReplayFast.packedGroup 6 0x26f6671861719ad1f6e07287db21a24e924ddc2e30566024a4d6c6cf0db213924d5c9ab135a09c479949ad9eb226ae13982791e55267e76082731da9266e0b587b890f3203c9c8480b84fa098a242d0390736202c43c83ba807b05441b98485007926468da80308b6b14942da458d869616324c6c3510ff9262629286548f87178c8e887c286fb0e1c12d837c8caf0ebc1d886570ec21b4c41e4657a11e3fec32b42df85be527240ac3e122fe15ac96d8814888f194c223401185c60042001c1570005261e35991c2930b192c82c49818532196437b86de91f346e43df42238f5a13dc240872111f2230411188f092ff1e342f287c08fef01343fb466f844e093223ac6cf0db213a217ac035267d0af611282f500a211d4337902d057a192c921497b82024c724a0c081178923ce38c894091ab235447949799c123af41718ec492ef25dc2f185e5156525de55e85e1157123ce4798aa4862f50b418b494b9222252c539496f8cde4a724b6c4890e2213a249bc3d9126d25ae469862692c7014414080869283034c8a142f7867e0bda0f8c1f10c1917ae2f58940874f0a4c1d3495f8a22142c043495b92b6178c2f28b1c92b72c942f38b1e92a72cb459485e1164525363bc877d1661252ea908a688a2f145c0c1c183055e0adc6ef41838306375203fc07f010a0cd24a0cf19056237a249bc3d715a924c606992ee9223244453785e114cd24462f285e314b9240e51d83db146123ce54283db1531235646a88f292032b3454183b915a50df63c7837c91e72a741ea8a8891ab0f641eb8a82913f1c2c9724891868a093a445c4810b6d1d0e300874283330d2c0cc83ae91130f8ca5847a5870e1e243d242c7858e02f22b1c5630b2d1f663be833b0fb1221e1e781d0910b020c8d144a78dca13dc25348818bca178c5da487d962e2cbc3be8ba490ef1c0c37f8afe90cb0a6c9f0485f81c2199242ec365068a098a1c7c38f2729215e080936690ab03949d547c38f06178c3de46b38d6e1acca9f4147a752532c0a3474f832e1d3a32ac84b0bc645d22cec84b0bc653ca12cc3bf0b39030e2f1884b0f821f0c46391ee802309c432a88010186003c008825890a70f648fc46758f1e212c46385e30f56172c29285af0d6e1aec3e28675124921368f98bee9097178c49591f316c6178c49588d8878b026405e4077878a01da41fcfff09d120c618794508abb1eb42ae482f891610a240bc3770cc9147637a87b50dbe4164154851d0061200e2409164841f00cc01c85cf09021b941078802902b0d2c327480da86a4fea03bc34300ee44f2401c52529351ff61bb91fc8823039c3324305a6ba0d5c41b88090821006e00d83048473006c11c47f7803626b23eac01b156d1eee00d8a068caf006c32b47b98036227a3ccc01b10ed1d3e00d9436862f006c18b42ed80360bb23a1c01b25a11cd600d92ce8337006c0cd4579803615e2397c01b1fdd1cb600d944c8e3f006c96946fb803642b2360c01b215d1ae600d916e8d63006c39a46ad80364bca07dc01b01f51a8e00d90668d43006c906468f80364492193c01b064d19de00d91208cdb006c894466b8036448a195c01b0655198e00d90b88c9f006c83c464b80364192324c01b20bd191e00d86a08c73006c80e46358036404a018c01b0061021e00d80868bf7055c2fd45eb85660abc6e945c18b820f6c1ec8b42888f24b41f9c447121d0fc60c583f107e517a63b4875f0eca1d5ca0545c5803611dc85445b58c1e25ba2d6c0f1110914662338518871f0dec1c7459d868626f22c6c76d11a915ee5ab86b0894b1bfc4f7439f8db61292051c0a3073d0ae630382b883d317340f4456b8f6a16b22acc7790b6914fe37485e888230544208453b82064d9a29ac45f277100b6236802c80ab0bcc02a400b856e002a296c52d176514c601191a08a2b008c8c544bb80464a0a1b2c02306c90dae011836a86cf008c1b3400d808e003218ac023062912ae3bc84aa8973173c89744b58f16523a252c6cb22c1128e3cd885688b7008c80744478eee4a6a212c773250d106e3bb94128823040409342c580360b14902809728ce06e48f2440b893e0ad21f6c9f30b96276a1eec5430202054440643d1893e3baa1dac61d1ded0e7e00d82a727cd0e4608b92b722a50e3e17082710ca90da60118368820b433c082432d865a08845ec857f14c50cb652b8a550b06296218cc2b307210bc6078915309120bc217bc5250f1e1bfc1eb94390e9e4a9449290a70f8a16ac1d3412d81b604b216ac6e316b104e609c887d07b90b26069871907da456215cc01b0e321e6c22c868f0a621dfc1309079224a050c2bd42b581c24eaa151c7870b0652a2128c2e505c63cf20face171c260b8470f41e989ee44d42f0908311a61bea0edc15702aa3e2a0c2c1e922a1041e0ae80e925c502ae0b3811703b6051203cc157027501de20091e280eb006c28a917c807f006c02790ea805b15a4975802d08b500f61b99364807700cc07092dc8037006c011803d007e43dc0838a1a803700ec00d8a2280831d841f4401b9282010450a801b12da01d41f5860b0fce266c50d80ab14121ddca1e4075926200ec4c887cf1302262402089870036257c1f594c512f2261426c897a80831f34511803b80762854164803d007e0104206841306c6263450d87772826)) (q (ReplayFast.packedGroup 6 0x39c0748f6494ab0fec3e543ed87da27fa2bdcbd90af626d2173c0d91bba385c1738ec894a30dcc09f437186e60dc47384a4995f2172c57a4a479c1a4e9c6e64a4591022f424dec7191379236e06d80e71c2d199e46d8666946b0bec8144a338b8228cc5bf83d516c928ce2e08b069463415482d805a9447039c06d8e18943f057c0a98e7a8ecf03647168f6b1bf63e3c780815f0ecd286e0c581970c19157e3c687bd20f6157a50bc153102120fe4b6883e942b3944726834f1c850f461e88dcc8e4349ec3904a0f8dc61b9c560483f89122ad441f84be86ab03cc8a940d986aa0362505c5db0b2d28261158262940f12249fd4a058dfa1c0451a49fb8eaa1dac3b4866c8da32d2c619435581ce0d52367c6f905ad1b0e36186d08b871b3c2e149f78b9a2aea409c07300de167a173c08b01810946538881314a507d612881f505ce3d7a4fac5cb14d927c624984890bb927be0aa8010812f025c05e49ed8b7617724f3c4bd0396271a25ec6c50daa12f24c8c6c50daa13121b1c36306cd224696d819913210d8e448836285cf0b9c79348078ed61da440349dd8536191a4ebc6c106cd1c963e7859680230ddc0084345868a0da2391c7230e4a3d6241ac08524c5094612881f485b34c2c41a42cb8d8a1b5c16c42bf857e0b2c36f49cd8d8a1b5c16b47a98d9246aa3d3c6c32a5d1d063d387410f51089e1138252859f193c27442c1859e0b024dec3070dba13a20b6c16d1c6e38e41a78e3a935b26f44d68e4f06a63c624dec9ad06a20d3c720424b8dce092a4d6cf111c920d5c7b9481f804e207a4b7c3cf0831059e23b81668d571aac4b747238e4a1c8a4bdc71b0cb61a7c67346ab81ce1aaa4b7c6ab01d6038c6e4495d805251a24adc48909d1255e4ab8f791d020ddc79c495792ae39dc1b88e6e92af0dcc1bd8f2c92a70dcc1bd8f2e928f0dcc1bd8eb890ab182c9ab481f8056069a182c3051d8a3acc1578eda902717345364811811e0302403c1210c911b3e07386ce8ffb0dc472e45c38b861b3a39dc0e70e7504fe0a9813f0411170e07585c2860b398c71e8edb1d660c1475e472584ea09e43928f168feb045486993a48ecf022c08a89e9104a0c3c98447238e4a1c8a052c0a500611c9613692ed13551c8e13b8f0a8e27064c0184047808e1c4a0b6c16d06a20d4c7584713808a37f20f6c09d03da069a144c28305120d8a355c6ab01c203a46ed46ab9b8e0394762419f8c9e067a06cc6ab1c0e03646e346db8db61c4c07280df1b711c4e6e480d91c111b6e07080e901b636f2367d219242a3852363c6c71ec63d9a363c6230c3e3d92355c0e101b636ea31fc7250d561c8a220c6ff0882443c38945fb8dce255a261c6c70db2130a2e1c0dd1c111666353870f010d11a60298469010d156e2ad86210c463f322adcfc90c3e3f12058c2b1016111b60a9838e86ab03740718db8818b031441142b5808e17ea0b3c6050b3d03064ae80c08277054c0b08e32802b056400a4129822e0522080c377082102a637885c2807b1ecc30789ad007a02a408086190c36201c6ca8c61039606d423681710bba166460f8c97093615342b482b518fa1fd4084881326390406054803d135a183c6cf8c690c4636ac236934a815300f44d6860f015204a46cf8623020236aa094c60f0c32186c6ca810188da4532054c03d0152351c30d8d3a815300f430780a90202186c403813b039e06ec094413b82461ecc3d887671aaa0d9c1a881508253186c60f80e10f66183c4038c970252156c9d5412982b2437a080c0a9007a183c6cf86230b2e36aa054c03d02b226b42a680a91b3e03a431186211b5636cc2b48c85020204a46af8351274504a60808159039e06ec6148c9f011a04ec40f894710220d548648805081621548788128815315343d9860f0c32186c4038d950ad231f44bd894710220d448648d55039e06ec60f8c970bba03849e5403d935a059c3078cd119c626f43098cdd015200f20a8c95b12a502a6236814f02a202a4637415182a24d2c627403d88da00f46378569139100f601e940119d100f636d817502e232dc627804719a21ec436786c70fa600f439f863f128e1ff42a69015195518fe01a834d06a60d446538cbb039e06ec1e78c07191625bc31f8cc6807b100c2068cc1007a32ea36dc46d0f6216840ba8cb704f232c436d8ce8939305ac2cf48078c3618546cd46db8e721f4a0b3c6db0f661ec43078167042a252a0b3c6db02ce183c4eb89cd139236ac24d861d1b6606bc0e081c5038e327c6348c292436040c072808d015e1fd44039367082a351a4ebc9d70f661b6436393bb1b65275e3d986d90d8e17740e284c0939b05cc9d749c98f66183c87185dd1b66185c6d3403d86a200f236dc215080a1b6c3d88a808db71b6436784e5088a46144e48d71139a0f641eb86db04ae107c52446db8db61b3c5198417060527366b887b516f2107c20a8d4706e2291a4e4c7b3222d08c61eb83d915ad059e10a816718fa1ecc36c86c70c1e08c464b81af0356130c275d0e31b3508c63da8405082a103c6b38d3b1aaa0e6c1b98a4682cf1d943ad8d9f0f661ec448888e10db21b3c0b38145004a045c64b84eb01de035416e84e50ad2113c6ca9399064e18441368d251b36103c0e2921b0462307a275c6d90d9e13aa31fc4630c7d271e36286d50981) (ReplayFast.packedGroup 6 0x7b619a828b0ab504fe244870b015213a444b8fff006204fc244870b09d202a455d8aad0d8e106453784fb055e2274342825f072a07d494e89011e0a0dec735408b95761f4c38580a9112e00c4045813f882605dc09f413b88e218340f78047099204ec02a8ab524ca12fc26193db107d04ee244860d03de07ac0c481f11436177c0d880b900aa2ab455d92750276104c0bb813f03da01fc5038719088a4094228844d0d96169c4eb830b02fa095c20f41ed810e0c9c1448a4902fa0f6c1ec8b44827f122438580a9066211a4274413b955a1b1c20c82af0fa6122438580a914de1cac274889d122a0e543488685258e04ec182861d1d6904ee310861f1e45022e46a825f0fa5015628487d2808f1324238804715520ed457281d90222024c1c580550316064c488808b01e6132c06a83e12282205496d876d0e6200c4235851e81173c047e5816101c20ed471682e701160acc4f482bd05ba1cf45684055808e13241da8ae501260e2c0ec8111155211c409d868b03da14b42688611027e0acc15e873d00aa043456842bd9ed63d9c30c8ec8827f25dc7808fcb1d2a3efc070855515722a841eb813e8277011c26483b515ca024c0ec8111155211c409d92df05790b9e4bb8f011f9638b4070816101164cac10442bd8716080c200840303b60af415982e6871737ec6fc86191b990af638689771e023e3c7b58767071504ee48881a71e023f2c6fd8e2d01120384062c1610181024e23890e2808f1324238860d143607c40c381eb03de2b1455d80c50126104c87181db0db6337476a8ef51b9a291c77d8e0d008e119c1e880330fb609dc4cf855b057a3ada049cabb155a04ec5618aaf11aa2bc471482dd01250b960a9820882771b1c4fb8aeb05662b5a062c47103e213245628abb155a18340f781eb030e06240d89467012e1b1c2e1807d21c603143e985c30d8e2aec3858aaf055e04ec172893129ea405439f42e588da2b649c682e500620894708413b8b861b1c55d89bd09d211b456c864f044a0b9470840c59df638a409d820905ca0312150c2a10e320c1a562c60d030e07c4562841303e23f4c3e94ac588322b4c3e94a3582c2054c74849f793ee2a9a36dc1db0db6082441190d1158a188c7458e27146a3e1a562caf1274a38a24bad24523b513263e98471065e13241da86c70c1a07c40c381eb03de1c2ca6785371576170c9fc90e308da25d480a84e892eb4964112864e88db07d456c8efb1d2211b47a644c98a1211c48718af9158a0cbc37984710c1a13540f884c909a6061c29b89750e6e2bf41698ac703ea2b647e64afd8ff20b040fa8ad91b4d2be62388fd303e22b1639b90e3148a3f4208ac115206e4d42308c61115892b5e30e861f1b911b1e363920f15ae3b124bcc9790d8e187c7a282e31c492b5e30e8ec6817f02fc45e437986f22a5255dcad71576187430f8ee29587483c57582b315863732575caf105662baa578cdf31b9618846fc4aeb8d8e3b1a2adc55b1df23c0c30e8efe95d3378c6e183771bad184657486190c223b9a574cfb30c2a3b924bac1d912ea0b42294c52917612b9607b809695bb05547324ad995b216142bf8af095b32bac2c18ae895a301fc9304acd9eda3e447a98e2f00223a5a238c6b9159908be38482ab045e0d92235c47108d610a2566cad11599026636f80990e112b36a878acc95af2aec7d586211dc92b560028b5c95a71434289867702de40bc1c9813495a30634566c845090d03f605b80fc958f09fc5044487890e2fca216cb69085a2e4a55dcfb31f5a188c7734845908a29fa4aec95d21c52ac637f95490b6d08b68b3822c876b0ed45584ab79cce3bbc2aa8efa955b2ab455b4aa995522aea562cee91f6a187c7db431186222e642c1857f175d076e50f81db1ccd2aee7d18edf0c323e9a55bcfa31dbe188c7d04ab195622adc30c861b1f812ac677d8f010c2e3bd21dacabb07692aa65588aa8955b2ab430f86211f3d2b0e3118df4956f3f1c3118fca876b2adc1da8efc957b294c2e88a5a9577184430a86131de52ade30f86211f85285e55b8ea51c52285c7484ab782c2188c75188111c4d2ace89a88c7109529164408a4517852ac630886151db92ab676e861d1db52aa6770861f1f4929162f08a44954b394c7be83531e3d2a76379907c9533186c3108fb6908b21145264a959612432c5c04a8f86a60ac4545498787c607fa4aec013085602ec4c8481f8bc6172c2928986814b207c4ae811701490e2e1c58ad8951b11ec23b873e95131c2c2774a8581ce03846ef470d8e1a3b240718dcc8e1b039c0708ddc8b132f3c2c48bd084bf0c04386826104be450a4fcc17129c12716009845f1b1d082e24f820a936f27144fc8431136d2a0e026805309cd1f7638587dc94e71eac3c5915b213d29be37894f094d314e44694a6796f62f8c59b8867158d298e009842b26be339c6d08c2b279a321a52fc45300612976295950a946b0dcc92f49898baa1772446cfe90bb91af624486bc81231e1404845198c461462058c0e3016120c62e589888d2b1b9c418452d83ce1a5204fc09f14690b6616c81b28277056409d448b891654aa00ec70b00390e460f383908923124429646e98dd2223252cc70124f904ae01a812a86b31dcc1ac46fb8dba1bea4faca7113ea296a524ca4915d908ee11d89b894af))) (q (q (ReplayFast.packedGroup 6 0x170e0a9815f18e50d1696f836885170a2c5b642ab8e120d1415545678ace170a2dec7b30b7915de26f85768b872a344e445b79d9e0ddc75d45a7804e007c012829f05d9020e0418085072d130e3e4841888bf117c2328d84885b10b45ca4079a8a6130a023c079008e2b7476945a5906a4ef20c3c18704f50676448819d00610c769f7831c8a331e2428c45878da232ba2aec93715bd14ee74a80dd1ea10dc64a983711cf50a26584828915c5138e3c1878f09c514d63118ed88a331e145af44fb82de1a22090c34b0241138e3c58b5a82b7056c2b844dd89c613747e244ed8096011471144e388ce138a03cc16100f113ae15582f889c7118c7de44dd88ca3eea26cc7fd1cbd13267d885eb11a9130e973857685370a6c347441f9c3a107c73e446d88da2de225fcaed15b6001457144b190822eaa18dc9d1139e0c6a238c53912d511b65a284d916d911ae3bb87a488bb1eac383829120d510ce3718666883f3d6c06e8f34882301340298a88834318040d043d18a4e2ac21c7c64106b50e3632987050ab901fe03f90428717257c18b43258f221e545af42bd8f1a0af2164c3e320a20b2420683251fb245020d0c1a10d461c7a15ec78f05790cd637f830486270e0c89e430b8ca629ca182c78d0bce44ea17ecbbf10562e5a173d0c515290afe86d910f17d904a610181290401066e0cd864682d305a408d42bd8f062d3a086c6fd0cfe19f412b844502190a6658580c716710a2e1898bac85132b6c0638b0484f3031c54d425f87b628c2126d447293908feaa694470d290826a23871c819f16dc3d780ce83eb1c7418681f189e254f20f6c3e3224d07ae7be81eb1d0904ee100813b040507ae1bb8f3e81bb03744f74035806a465c29d41db802610ac4e340c9819216143f840c981922eb20c4c2850499061e4c0829925f904fe0718279020904e634e869b010d023e0478586820b0acc3f98318820314ec8fb8318801f003c52140f793b617444df40f586524fda06dc2b326d5031608193dd207103063d9849313ba2a7205bc0f5057e0f12007ca2d07722932001c0c10006004c21587d5001e031400d81d503ae02dc08084bd0e9a0b3432482390262017c0458d591972354463a85a5192102de00980390cb6197c05b895d0166336c6d28649047200040b08465025e320408292dd0aaa09b46c382670c6a0192062c013129618346d88da90a7a2e7a007c0030faa0304009842b01b6006c0ea81d701ee04043a68649047204c452280c5148a036c1c68013085612f40bd86590cb6135405481fb10ee0f4c88784030f8a003c49492751492234434a8a668203438c9278cdb1b4a3274623800102c2204207bc95d0166336c6d286490472000498a8161041203fc64082cd104621e46c340db92961834062cdb119c2187c6d440c18f76000a05ec7b507c20c848bf841905a21ea43d389810451027e293888a801f4c04266800e812b1ccc20c40939db23e5c28c8f948007000c257408b96562afc1dc8b7280f3055c045400f801e01e2045c1631cbd011e0af81531cf1000e001804725be075201bccdd006e366a007ca35001d01e674d8efb1cce2adc7778eeb021214d427680788007011c23881d700062aa40458403082618440ff891113ea076c7548f011d2a3e3c1cd810906e604e433282dd01b64d5c716408b808e075c00183b501ee075405e809509ae022c0ff841900aa03540b7924f05320c0c31c850d0fa5022e0018401008e075c05e83b508e21344060898701160af4001840103b6011c2388093148a3c02049c0e70412208c4078a451d523f2c74a81871f7d022e05e8003076a135c268804703ae11c4049849b096202ec522808b027e495404f80c50c3e039c7c68ea71d26205c7a740c59dfa39a47788eed0aaa14f421940c1876a135c04a80f71222035417f82fd01823aa478082bd1d2a3e3c0808f5081830ed4045925521c502f60238003076a11c40fe891100aa09447548f011f9638b40478a230189004601c90948007011c0eb84710c1a00440fd823f09aa138c26e8003017a0302076c0e90cc903060eb80ed03da1ce42ad40bd81760afc87184eb19ba00de3118da68007004423880470c1a07ec06881d701da075420c816f0006030405e400388e2011c008860d03f608fc26a84df09c6062420c8abb03ae03b40ea87d302de4fe401b89510d2e0d7c22e91a9000607ac56c83db062107ae748837b1e99000e36381eb1dea3bec7338ab71dde3ab4075800283d7295c0f5862302c23a2c1c78f4683d73a442088ea48313075420c816f03ae03b487180c18fa602a444e8a6e806f1a249fc401188e2183402381f907ce030420084030d8e170c0088093031200dc80a855a831325b401b82690502156a01bc189149100460ed8a171d363bd477d8e671daa383423382790022485c76088010ff24ffc01b8eb683131b1c4bc86210c3a382c1718ebe818301540f5400f91b6082441190d1101e06240609217001e3a9475093911cb107ae0238471099a18340fc84010806438c3e981db0e6e3c0c46d8209104643444078189242e3aaa0c4ce051c5237fc710818782124e4209fcf690c3e3b2a09dc1690251022e6d5861f19c5011e045804700aa0ed2045c047099211c409d891d0c1a07bc0f58187031207c450d81b101720154045813f0fa5) (ReplayFast.packedGroup 6 0x2c492784ed19ce000439840b1802a036c04780ad03a21b1436680830e7e12cc2ee84af099a117c38d801308561d543b583670e4618e432c82ad170e02cc1b686490aa603fc26a88830bf2049c009803908564c645098244815b130c3e9408f8106036c00a86cd0dae1b1432d865f011e06e44f6869d05ae126c26a82851a5e3584200830704ca02c2047c0830c72036c00a81d1080202b426684b308be272c137808f050a4bec156834d20564cd40958cb9189a205c644408f8e361b5c36282d3249e42d43a2812b195e322465f808f186504ae31c80130072000484a40ad802a036c04181d108021b3436b876b0d8a1cfc3e980ad06d60a1484280b30bba201c95e8602815b005436286cd01061cfc3e9868b0c8e036c3ea81d1080218e400980390dae4bec169812b0fae02d49348649266a0c0c07f8855025a30dc04580ad0fd6425431a412b8eba54042ee412799aa161c56c40838c72036c00a801308561dac09e86470d161a74041836726264dcc308812b1172049c9a186db015a326c1578103142625f43f540838cb6196434f801501b61f543e68401027a18e43b5865f01060d341b582870af60ab451c80ad041a0bba041c65b0cb2020c1b0412d99724d0c096420d890a1c3464440db802a036c0e781c70d8e04fc26683cd0812339c009842b0eaa1c8c395820c84df1b443e9420d88be1cc209fc75d0d9a1b1439f869b0fa61f24a8040db802a04f4323869b0b4616ec0e781c707fe1aac31c84090c2204ac06d8691015a1b6c384870d06a62bba06dc9a9138619a2056d32d18990056320863d043a005405681cd036a1f5406d89730826339c0b189730c8e183c3b580010426209420190c910e6199c09f8a0306ca40f434283f904e64ccc334413f855a4dbc34b834d1802305c1cd83ba81b702b40e687d5036a005430786591422036c1068c05197232244bd8caf027e32d2106c1630dae1b1416b868b0c8e084c41290c9081608342a489ab0cd201246058d0306323232106c01308561d5481e872314c5036e36286cd14221b5c16b860f00264ce46978ce71ac2238c3e7840114c6300c81e8303069a13241068825219220cc06d843c836717ac1378cec815b00543b580ad0faa074400d81b312e6104c1b3936f001e35820d9c6d70ed61964362865f05ae06cc1b382530417003c3f941b38d8a284436b82d70ed60a146b0836b001d02b620681bb0c720054323860f002610ac32c865f0d160f341e78253081228443088ce70d0606cc109800714262f6c41290c9015e02b41588b8e82571dac1b492f9025506ce0098da118d630ac1058ca0802b183c00986590cb6197c0e781cb03664d6c902841326e636bc6738c6b0002150400a41b38bb618b43078a110fa20b7492781b285bb1a2c0e586390372073c323801300721b5c36282ad01660b4c3248807205603fc0328805101e10640f9935705ba0c6c873873b0092340a407c1cb039e100497d834d101e20449b48c4d102f121465f4811802600e487388930092314a407ccb911263162402c68b0c72191c0098039100a30dc873480d850a0d9a096c0131972356462c8c91187a15040964683802600e400090e6808b004c01c8daf1892011434148058b0e0c6e31c86470cb225ec31a831b195d10fe43d8053009e004c32c8689136e03dc21f4801852e1a223fec215001d1fce3b5836726de076c009842b1a3631646788c1316d62a3c69842b58a7a0ad20f1c75d0ec607940f189fa8d471a8c009474d8e9a339a3f8c04f190e35246b0885718d51f6e84a82739a9209cc68b440b8026354c609840b19211f5e05a87a58372201a31dc4770c7649820a8c17b0eba1da42ef81510bc6238400d8a40816330ac6358d011a2e02c4159924926b90916009803900021c7c12290b118a91cc600980390e611e4615782b318111e1632f865d0bba1ab40e842d9a49e0b623b3c15902a6312a3a6c00102aa0042398c71f21291cae0258d8e8e3f05640af8c5680230044009403b802610ac36a86c50982326c36d803b07360adc13b931f153d199633283f90aa500ee323803b207a31ec3118c7e8e1b000438641278c8e004c01c8001265a326c36d8103024e202440288370e3e09dc9ba471f8fae1f92095ccd5189a322431a812a8e1b4cb44548c9a825725f4095470980024cb492d8c9a82b7043c3ae8769009e4b7c452866b09a2056a21ecc09087a302a382c2af1a011b6e67e862319f5187e6da861f1b5d104636a865f0cba17744f684110d591b463ae87690ed61d542ee85ff0b8d1b1e0008caf01c63012351c53d0a86318a34ec9ed0372076a34dc01308561b5436289888d2f004c9a7936b19291a469be8c04850b004c21586c50cbe0a148e246038c064ae2345c001199e03ac6574689802619644d989c10862278222fc45f00251a160fd800e8cd3004c01c87e521ce43246678c89278a3012333c013085632e45b58c1326463242308c61115c209d467741578cd2055a0b1c16313fa3352332c04b008a3102323c01308c611946c94639a6b24db231ac01308562f2230ed0c305ce43720b1c16302c232d2308cae11a31055e66a815718d917ae13a827119d5147e38c880c858301cc036851e81330b0404c45d18b2e000a2e1c1fb065907be0f780f48acf1b34362856682ab170c65a815518d9)) (q (ReplayFast.packedGroup 6 0x27140288043009e0054041841304e61d32041c04f02ae218402989c500be014402180130072196499a909512f5019e008801b006a2184206813e806b2184029804f0eba1da44708813052e277c9bd8ce680370044029804f0eba1da42ed862d11c22464400401590f62184029804f03ba278a008c0110eba00d400a86cd00ce006c0e5808280cf1cf403340358036070401a801b00220054009803908561d743b486d70ed61964362865f0cba1d5436381cd036a0b5c2e38083035a023c0539339238a094c816816304da04c42ee80310cd6126c04484d1138a154c3f28db70fd2432441380af19ce084c30c8c20814f1b5c36282d719ce34bc6b0879126f62f645ab8aaa811f00d409e80838ed61d543b480110eba006c0da85c7002a076c2ee40358396006e01a8417003500d601a801b0dae1dac362808305ae029c095836b011e3582053c0350dae1b1404182d700361dac32c865f050e0dac09e84150fe6023e3ea87fc8107071400d4035838e006e04180ad002a004401a80a70eba1b343b5865f0cba0744356801b011e0b0c1b3937319ce1c7c8ce8ce7002610ac3e980f506521cf4590874512b230dc34181511b6d02b62068034814f1b3436a825d149e2e42041c035039e06e4041408f882600d2041c6590cbe48144b9841326e6339c6358ca1000222a2033d19d0fa500d636b86590d8a020c047803505ae1b1c0958ce71a5e35843c88ac10f22004c6808c6b1856480c13a800b02b20bd42178066806b023c0418011002a1d743b486d70ed61d5401a812b037242142e385dc806b020c3aa80a70ed6023c00880150eba1b343b486c50372171c05693730dae1b14169876b06ce004c21593451a5e35846808035055e2522053c76b0eaa1da4008875d0372171c04180150d9a1b1405380ad87be1cfa053c0110eba005436684010f961f4a047c6d500221da4a858083002a023c53785dc811f1d743668a550fa5020e00880150cbe197409e80830faa029c0e886ad0ed6197c32c86d70d8a0b5c143836b03a2196c34f871b002600e404787f326e6184404587cd02a233846968d9d0306263c38f84632631029e0418011002a1d743b486d70ed6196432f87550372171c0538287210a1772053c0830ed60dac008813d011e4dcc3b587550ed200443ae81b90b8e00542ee88b90fae5344998408f8cb2196c1b0846f2675020e09e8011002a1b543b4950b0d350046008841700220054041808f014e09746738001035a058c26689c50cca004c01c89930fb5029e04780110106097426689c50cca0b0c6738d491a02000413b87308107004420b808300220054009842b011e25cc05381cb036a279c056934d140604cc25d832b0bba19ac009842b0bf2137c2cb847c815b004c21580150022020c3ea808f014e279c0da81cb12e6100c01d888d0b2d00ee1658ce70ed60d946b0808b0d2200ec17740a792e6049c1618013085625640dc80a72616199401acd6119ce35246808c6b1942000438f82770069029e1619373014e1c3467340a78ed60b0c1b393731171023e209801081071034008406b82ea1fda008c0830382020c00a801308561b3436a86c5036a00440d685972696279c54685dd2a121f4a008c08303961b1c04786d70d8a0b5c0da87d5002a196432f806b014e133422f801102c602b438d80b104a604c426a866a8163004c01c8d2f0c2235843c8872b2161004600a8083011e072c3ea81b500d6029c3638ce71a5e238c26689cb08be06d40e5801102b6055a053c6cd0d8a1cfc05686c50d9a1cfc36b82d70eba4ce40b78d2f1ac2238c3c887d30f9225540588157021e051a035c6590cb61a7c39b86d70d8a072c16b865f0cb20a1c32d869f036a1dac035816306ca1844058804908321f341e9817b1076263c5bc894f10ce2802035c65b0cb21b1436b81cb05ae197c14381b50daa0d8423789cb016602c40ab823900d6029a059c65f0cb20a1c11e81b28163191c363801300721f9433490c914721a445fb8696811f0734041c083002a1b34362808f01621f540598a8d05b502ce36b86c5038a0b5c0b982070afa177c2e4876b0cb2196c34f812b06d634bc6b0808b0f22189c3e9841511ae059c9b988d103b62a4c54584a71521023e04180150162023c06d856701fe04ac4e680b30f4904ae3b586590cbe203412940ff8106005406d85670d8a1b340478a8d01621f54009842b01fe0e8c3c240ffa6164c6c02f89c5037203fc0aa86110e6232e46268c89006a32d207fc6d70d8a0b4c3b5836b26164c6c02f89c502ea167c6018607266a003c65c87670021036e041808f0162005405680ff002a020c3e980b1015a05d40b380db024f1a740e840db8106005406d86d70d8a02c41698083002a1e7c3eb82d881ff0a144e680b303721e7c40340db88ee4972058c08f002a020c0e781bb0eba1b343b4876b0ec61b143aa80b10e7e159c26a866c81630fec3e980b12752282a058c6cd0b2e4af42ee408f802a020c23d91ad0e8d020e06d87d5010606bc0e281e30dae1b1416b876b0cb2197c20a836704a64dcc04780131b5e31ac2a08b18811f197c36b86c505ae19643b5836704a604f4105408381b60054009842b011e02b404181b907461042041c6c50d9a020c00a80db011e02b439f84cd08be004c21587550ed60d9c39181d10966) (ReplayFast.packedGroup 6 0x6f430e85d700ea0a2c292911509021b941448021035a2c2c5a28b630efa0cec91b829525e2206425a8a9b12522d645ae83cf0dee53ec8398a59045652b20d6c5250be606b414a90d9053200143be84b505ee2fac328845920e647ac5f293fd05020504349838a835b2df420d8b0e804306cc2e485db02ae06f430e807505161b941448481079a12640108b4516c60a5425c8fdb16b22d7422c81ad071d00860ab85c90bb606cc0de807509320f3430e828b0dca0a2424086410f7e24a44938925112a23b445388c128c205e401081c1052a00147ed8be5037e2faa0e0cb7d16ea553404181bf88b206b41ad4075885a06fc14482fd00ea0cd20dfcb85169a2bb45cb8b6d0f1e149c2f391030fbe214a0dec4870367055c2ed862d034d06b606591eb20e61a4c4b141ab83fe080496f94b4834f062c4c383c307c6400c0f694b682af1f3c0ab419d800a28ea0abc5d702ae29b20c1c3c307c242848bf92db031e064c52f858c82df063c389415782ce176c52985d71502296c88a85250c8218b42ed83c314f629fc25284b914ca29d453f83991496055c53c88f9088e23245214157a3d6461434986c902ae05ba0bdc78923ad05be3cd8459256a53ec8f59073254642943ab802725b64a7c3fc84fc82d30f6c89d4167949a058e53f8a5b000a292a0b0c3fd080e0eb2000c0010b79057e00085a682b700042754159800205a205bc001016d030600080c08133000404c40a58002029208dc0010235055e000881482ab00044c2415180020f120a3c0010a3904fe00082f0827b00042b541318002242a096c00105d904ae0009070824f0004299411d80024f8a089c00110fd042e00093e8820b000428a40ff8002047207ac00105f1036e0009392817b00041ae40b380021ca2050c001014102c60008112815b000436f40a780021dba047c8990a05022e96d819c811329942f38a6c8107042c5f6407587b6430a033c493294901963c187a280bf179c1e8404587320b9a021c60f0621006e19c801a80770f0405e40398f06146201ac78d064900863bc86e8803f1b941114015802a470a00dc3db06f9005635a86b28027176c03a4011957a29c2000c01b00e601bc00f85a100360054008801f0002004c215843f07da26440d5909c8037006c000802102e6007c9b0401b80221eec00d801f002610ac25e90e28043004400d803500421eec00f800112ba49d420b840f1a5e35840958704806b00443dd801b003e0004009842b0a8d008600d86a300221eec00f8001002610ac3b586590cbe438c4ae84bd13220a1c5d081c308b64dcc58c401b803e006c00880348037006c0088db50022369400080130cb2196c34f871b007206fc0d481bd193a3094046803b1b32127c07293ad0ff62284010403b8022357432d86590d3e1c6c12e89d51a5609b40718104807300446d2801318ce150401c8c25027a366424f8b84807300446d2801318ce1504000876b0386357410a84151a820d9c1a88a3e8043004c232850080370044009842b0152006a00fc21d000300044308ce7000221840278c87009a31240a98051002236d402989c500be010c0098039247630ac03290948003007c00880130856008402284bd08ee4d2c00091ad1666339a000c011008a004c2158021097a11dc24d803b003e000400991ad0b422ccc0b58c6b190e150c93983dd1b6e4c2c6c740458076008400f80110b2e3fb4871403b8022008400f8035a35a2ccc6da40218042004400f8013007219646da8ce71b5e000430f84650a7a05845ce89c30f76257493a90e70cb2197c1368235049e3402010c13d00224c14257801f806a008400f86cd00a61b54026863109dd007e3078015002221840298051009e004c215801f132201944e2805f002600e46d78c87056a363a00ac861002900d65d3802180421914010860f006a284401d838519ce004c215935f1b42321c24e882c80774cec3198020806b00440108cdb1b6a004c0088d9908c6000430780390cb2196c34f847b0e360d843a38d4104da0a040af8d11009242fa010c7d10c1e004c3ae87690cb2196c34f80350036008431b803b059a13442a6857502ca257c6738daf04da0004232853d02c2011201dc0210c6e006c32d86590d3e004c6d7853d0075008600d865b0cb21a7c0088013085612f46d78da10a7a008201ac65b0cb21a7c00d8ce70d4636bc63580350c6e00ec009846500020b342a68e88807736dc3b48daf0eba15c46c7854f172d00d632d86590d3e004400d86a3002610ac25e8da1004312745c2401b8cb6196434f80159b6a00460088073002a0b6c008887b002a218403886d70ed61964362865f003607040e281c7035e0ecc20b82d7049e0dac6978d610f22022c5578dae803f013c029886110f6077434440158022006c03780730b42004400d803510c2014c4e2804f00be01440218021003e0134009803910f6055c00a803b08261cf413982c10fa6259420185d90c16069c2e1909519a900ee008804f02ae218402989c500be0144021801300724cd484a8ce6802b004400d886100e21b3436b876b0cb21b1432f8067002a1cfc04181cb036a0ecc19784130806093c01d40838d8a1b340088861002a1cfc033801b009e055c01a8053138a017c0288043002600e434e81d100ca424c40484130fe10056008886100a6)))) (q (q (q (ReplayFast.packedGroup 6 0x74c026804f01ee24ec0d181fd288605e41f380de81ef177c02a8129128901ce02989ea80df29a4312405580a627ac0e9878d00de177c02984af021a01b4278805501ee0b0431281db11a61c1c49087c107a601cc4b8405583a61edc02a806c80df014c257810d00de01b420e81d30f6e27ac2f287d30e6e3f3a029c1e100a6013c0d2891f0ae50786029804f034a15cc322806c82e70134027817283b73fc43de41d3944e007c4a2407187b201c44d741a3809a013c10a83e31315037e4d3899927be25a2039c051009a405a036c0df1506287403681db00e301c41f1894480e3251410a81a280db27fc037806d00a2013c038807314321f4c3e487c70b32074c7a58e8f1f620dec4ce41db935e1f3451380c71339074e029804d09ee256c4df41a58c0e251206fc0df0fa2286206fca1d150617c42fb85ed00e2069433d81d300e61c6c35385df213e249c466892911a223b438186330c1e242433f81e1293a18fc35786e513d6118449181db01be13fc44d88cb0ba6459449d41e180a60144026830d0a3e27ac0ed82e312e1076e026804f1c06155471541d3950617d451341a58fa228343878a271506287450c8053009a25b42ef85ed137e27ccaa589251182237c4ed41a383162bda0b9c1fd127104a6026804f042e0ba2086c10d13a6160c4e0410d844215fc4f240a39fd206940d184930bf21ecc38586ef015a04f405182a708a606cc1aa8a8881f3075c2f781d8819b03e43e880cc81f303e40fb816b280247aa07cd1eb280214bc3b687650a421d5c8f590730f361c4441e8d3300f605c40b980f909ca471c21186c90c9e09841128679253e1ce43e6822509ca1b2427380a108fe438c2ee83e90af604341e79258821b493c0e981790512121c38385890caa1f0c2e040f9a3d61cdc3b2875723d641cc388929f110a122437a84ef015a0bec10640cda3d611ec83982810f361c4441e91390b2a47a44af8317010e139427384230d92033425187f90eae19e2048c5830bc2149c2358d4307e5021629882aa80ff008c36080a680cf1be4056829f0535007e3e784af0f9a007c5f781db0961007e30587cd086a0fac38a94c529961d4403f853701a6078c0488781021a2fac5df8ac90dfa0a4c0428067108654f45e78b93061a178400f40858c161f3421a83eb298a532c3a8853701a6078c3c087cf03c22214094841701f2021447941e189e21bf449f8445041219f2086c7af021a07820f1c6e10496283c4218505127e3ffc96c410d821a23ac47d80d303c65274147832283c307845ae41e38ca61bf408688e911d623c447d847f0895024603f85370c160faca658781298a076c5bc86fd15462df4373810d11d623ec0fa949c80ff0faca6281db01221b9c10d830f00fe2de45a281e316f901fe21a807f177e08145a8407f8c161f341f594c5299610d43928091043601fc3af8449040a54c45aa420584360faca62860b040a07860028ba880ff0c3c15685e100fe0f547da8f610b06105c8048beb04b6078203fcb630b063da403f8fce8437076c0cdc4bf1609024621a87250c160faca6587810ebe1d84a6287cd03b6066c56d8ae3150e2bcc5808b050f5e0cfc2c1809104362b3c22395310a4e2bd210dc3cb2376465489e83931fc502465808b050dfa1a7c57d8fcf06b2155c048419b87d6531410d8b5d16c610d41f5871529961d7c38087250c161d8454d8b51133a160c115891711da234411a867f290e129c16a8257088a2d2443286bd0efe122c24484f1033618fc5aa82e1044508ae3a9877716160f2c115423591da2344a4384a70e3a11145a484f10d7908ae2c182a30e820c4c5ac421b87d653140ed821b08da086c21a87250c160faca65875f298a0f54102953117762f2c2c182238bc23ed2102c33f07aa0a54380886d2a9a096c0bc879311de04dc3f194e50409086e21a87250c160faca6281db042a2df45648beb07aa096c0f091a9201225ba0f0cebb1e7e186479d415f8efa5112060c6f30f66057c06041af8bc6231449481e10b5d0086010864c80bf120402f4161903a4e820aac47912c504fe7c683511cad03ee3118f8c8167186c30c8f8480270f24009908708064b6a009d08707921ac405d86f902de0a743da92310df60554009821b0642062c0c9813f101600c421c84c1098a08ac0da81af23c605841f280b30eae088a059c4390df21314260849b053a0ab43da867301f61244269814f129642040bb80b31bda37646e28dc1131a379a059c0b312ea383a115c76d0447133c245421ba10e100c7fd416f8696063c8a4401387921bec424829d11ce421c14180bb0026176c10d86c303ae10e40b7420d8e2241cc056906f141106b631581ac8417128499140b38166126c9d340b3816618ea0e1c27d0385078e126954c83bb06b432641db80824b0a076c57f0b9603b20e7c5e308e1071e3c191f324124392076c8c70fc222d498786270c4a03b484841c38ff221720dfc1bf14f907063c690fd0bce149c81341bf94c2179c53541bd96aa2f3c0028b708367193c48d803082d31e3c3838168835b1f440104157aa3a07fa010c7cf036600842eb8588804300840d9807589622fba010c1bd0366055c01080750be60f9c06994eb02821904a9e835b089e0c9a03ac6ff0bb61724216880305f900860d985db085a17242ed81570366) (ReplayFast.packedGroup 6 0x860c9827509f222940b7829d2a4a2f7c16887a701fe0db40ca869f045209bc16b86e104661ed40d48197083200ec1e983ab0fa6512405380210aea1dc4278835501ba06fc2208a05086629da06ecf931ede3a647aa80dd1c61064e13a84f9114a05bc11482d117be03fc1b6829d2a4a1e9c0ca869f04de1b3c3b683b3289245fca8b81a9036a011c3e9802106aa0364082c58f159903fe13a826f053a54943d487a705a21ed4011851b048e090408280ff026606a40c980310fa6109c13c827684fb46fc3fc42798c8a139213bc1fd004109d614e952504ea09bc10e87d284eb0a74a92826f03b2088e11187d284530a745ef82d1045210041d6426f8f4e0f94137427393763d5a137d12d231d09961d891270cdd098637884c084570a2c24341f584c21f440b880f708e60cc40fa83330f720cbc20b8597081a1c9c39984e7212e11d415d84910aca15840a8849500fe03e2029c0530456184c30a8ee284c309840b881cb01ee11cc1d142618fa2165c0da888c84bf1bc4a69425d80e2255c310812080ab015477288bb1dd103ee07d84188113022454042538f3a041211cc607019907062bf878d0bc640040e088af0d6e115a066c459019a4ff2050c70b0141089e30e8a94841f0dd401a910f16a5082e310820a830721bc0c141a7842a069a0fcd1b70cad079600f8a4a80cf1d94033402f805e08e20f0c25310f9071606692b4837b47ac839828108b2033438884ef05fe098c3cd90a500f64e1a0a3c7ad103d02ce059814680272f9c0098bd083232a6c5a283b9161505760418bea82430dc4090412b92062c32093c279154504960de8b9a82433cf41b88e8306ee3dea086d35703a1042e0ba859e81cb045c0f3914e81170bcc9fb40618e2a04aa02ec199011500b63718314802701743e88013150100663da810b05520a9c08685090de24b9c229856d212e0e8c01881cb03720482009c01900ba14242448bb100c21bc42928661129a19443d684870f6a062c093810b054e023c00994d308564b9c00e82bb03ca07e41e183e90412074419b87610472048c2a588a3057e1fba009c66100320174243808f0912142400984b725ce007415d81e503f20f0c0c581d500060664a2440138032017424386f10a12425c0e281cb01ca0fa4243801900ba142424486f10baa198404787b502160a9c093818b0eb21d843b6834b0752022c4178239089a137c0fd811b005a0564040814f0032017428484890de2175433084870f6a042c00982270e36126c35284dd167626b4346816c81cb121c00c805d0a12122437885d50cc2023c3da810b0316007407287590ec20d2c1d4808b03fe1154226811b005a04944da80431f9e17845e141258102198435240e587d2121a047c7b502160a9c154818b0a121c2c3788607021a00740d992e70696050c84b8443074501862e58bdc80bb018402e801900262e02030cacb00c2023c5108bf0811f2cec56586eb00c22fc4584870128b20d02030c05d17021ed459d8bb10a4a19844a680190ca21eb40898acb16ce0ce40308bed0682436ca2b40618f6a044c56585250ca21eb41a088dd25822f0c0f08a8080bb0e642434019972a023c59d877b0ca21eb42408bb10a4a083c21885cf0a7e0f1c1ce805d11ba239484188ab28c21564046812500c2153c2a887ed0fde0cec19e8a25003101865d885cf16761dec240806109e2023c38d852500ba15f41e385df01ca097411040e58a4a0f1c2e7805d0ef6120403084f708ce0e7447288ab02ba16440c888b6811f2ec45ca8525090214fc1e38b3b0ef6173c030805d01ca185c2338bf30b02023a12ec21d0041057629285cf086215640ae854484b716a47ee4259891204f2129c7750eee1dcc58a424f861e097a126c2a903260ec20d6c62f035909163ba878f0f56207c1b785b4847b0bac1c442398e220dfa11ac8a503a108ae7d78a991dd104fe09f8fa4844b18342b682ba80db01b47698ed10c2e3b5a111c7d10161086e2f880cd88b20332071ca851d96038c6e740b18c5a1904321863d0041028e05894b8809b0134051407f809a01fa033c04d00cd030602680c08043013401041ad809a06b20eec04d03b9004e0268012836701340d94183809a060a045c04d0115085e02682ce841b01342e841a1809a068209cc04d0271000e0268002814b01340524209809a2242102c04d0e85067e026819e83fb01344af41f7809a1d3a0a3c04d028d07d602685c483c7013416241e1809a0ae20edc04d0f3104b6026812c83a7013439a41a5809a15e20d1c04d0e5d05ee02686fa82e701343604129809a1ae208cc04d0d410436026868e81f7013419340f7809a198a06fc04d0c9d02ce026864a806301340184087809a021a04fc13702f501ce026825880e301c44a385b680e31364730406d816603ec7c4405580aa3ed43118fae80ab186408c40539f5a2a647734051a26a13dc45f404f8f9e29c2026c04f03a601cc3c6805300da13c4028804d00aa25141f38301061a0c842fd86ff0e4101560278055043a01c41f385f7288501c602a806d0a1e24f2027c05500da141c0e980730f1a014c10e804d009e25c44df870700e21f1449288c1128a17dc09481fd13e605e404f405380aa087402981d30bbe037c2f38173127205e40c59443134a0f9c4cb93df12cd037e2ef8055043a)) (q (ReplayFast.packedGroup 6 0xe600681e7001202ac29687b500ae012402584d109ae132c1aa8f431b1a362477882f305f6229417f80e5230639547c1818704763c82004c0a71fd200340728493014e41dc7f4800d036a54cc52e81e700720024024804b0832022c7a18e451d863cc4268856901ea3d240838f4e814f00e43d985a3001a001c02c804925be090c0f380d3040a48cc0ab87570ebe056403f8e531d3e3cfc3fc8aa5018901fe4b0807f132a0f644d0407f92c20f6c1ea89b0807300340f98243001a07cc24987b30092012c2958fe920ee02740c288a5072221d48f680ab05fe3d3c7618f311e8613442b784531e9201fc3118983037603d201ac9a30575004e0d685c910de062c3da83e9111208541e183e30f9a1d6419b876106920d2c1d882090da60aa40d0802f0232029c25785dd0b2e142405981e1006a261c02a815900da083c01c85e10a4e004a01ac88903c20f0c0d083e9066e177c01c8527006a004e00a8012807307845df80390026051c5cb40b7816e0b1a053c18b035a08541f183e90ec20d241e1820907620aa408c886f005e068436e834b0eda0cdc3ac87cd1112029c4c381fb09be10a488a83c307621b4c2e485dd173602cc25b81d102462ed45e791112a89029e0c581ad042a0f8c1f4876106920f0c10483b105520464437802f03421b743b687590f9a222427c87b5026e05640b592df1fa610640e88739277e086c08f84b7095e20bc22280a70bbe004c5da910d00a2157a053c0a700d9046691381410232538424841ad835a176c0d34199917a21320b1c1271591057e0af8baa82631edc00f806082270f0c29640f59c8a0d4479b40c9869203d2030c04f1501014606484ae809f013c47687cd14f6014451b8a4b022601843f383e502cd01863e785ff0c0a29b453287cd14f629c453f81e914a6013c4688051146e1a54516806102cd044e53c954d14fd013e02781670f9a29ec08984f714a6018402087151166014452583e5275254045328a6d07864b6c53f81310c12459a089c9170226177c0b38163149505be12b907328b9058e020883914fe24b4521411382c6293430788d714b6044c312822114fd044e4fa81db002101463e68a7b0226294c0b380410f9e0fbc26d8a712a022994536805114b5044e089849714c9044e53f87870f62044c51687cd14f607940b38259237e1bd45218a75070e05ba0c8c1d1096607520bec17d018e064208ac2b7022904d610f9220817b2b2405e830f160902f610c822f0e3629fc09a8401047e088c20a81990f6a062c1f481d50ec21db405e423f843204d4209822f146608fc37f8b0505221c6c53f86e71a3a1f4c11194ab1ebe2d8c5be85890f1e096c4894219876e0f0c11f86ff16c655845be41358e3629fc11782ad0fa6088c10c824907c610644a083e30332062c444813503a909265b1823f045e28cc123c6e70f1e28c211fcbf3045f007c53f41578bfe22b443840f58eda0d2c4178030808301043b083e9149501063e687970ec201041e180f522fe04c653d8a7f14f228b411f8a3681eb0f948f14095842a3f4c04a8419031a1ecca9a82010e16030409891df01ea03441178156828b07cc0a2408788f605d4043410382061ffc81c421b8e4e1ccc05b40eb9f2a14d47cb406981d6223c428850300d20c7a0fec71b0fa5067659c81fd048e086c00f819c84372ce410d8a3c848742042f48242843707f400f824683fb092458740cd819a086c83991eb0282077414081fc84931edc59c8299048f2c445868005163502260448a14848b1c6c058c0b111120f8c10c85f703160f0c4c381d50332059409a424197d62b545bc42378f060372028c5cb0afe1784028421f915e22c4460892711fe1adc10f42338bce08a20b5c16b023503663d786530f1612d4185890501b108a61eb83a11fce2362108c7ab1242469c3f741bf9e4a0d4c72b419d9672067451f41838bbe060a0d4c48317e1068e25d81a2833f03a40708df6832b178c3c1824528f5064e2e587750f06178c0a385250b6a0cdc29c838306ce228ca454171926e15741ed8b3c82df08dc212414f818e2d620a1c1430e32067c18385690ade0a9408c412d967e2d042f18b468223116410d94fb09ce15cc93881dc820b28bc51583db145103fe1ca8393010d03f63da812d055200c206ec5250bc6092206cc86b0b560e92044c9d91e2a0d5c7bb403b8316075a010c2d1007609f4114853104de0a7401087610766037443187a70f52090408891bf01b254943678bdf073206a43af87a901121f4c05885be81b302741aa80ff006216cc27240898fa6183c05888a5069a0ab406c80890b1e107c7648a1f07762084108408981b21f4c05888a505a2091c07e80890b1e14ec71640fd8fa602c4452879d020a05c4322859301fa021a082c69f008e0412044c79b011103fe04e8355123600c206ec29d00421d841d683e3045200ec29882d104820a74010876107661d7c13795250d9e1ea43d3827d035246fc29881110fa602c42df80ff013a454c1aa803100f6139422992e903b900ee14e80210ec20ecc1d6875f045209bc16895250d9e1ea45ef836d22fe0f8c13a81a90076229411185bf28f201ec0a7915301b2037207fc58f1c363ddc6f282731e5d03761118104814f2c9c5aa8387179d00ee94f947880430a74a92826f00420ec4202822303ad) (ReplayFast.packedGroup 6 0x53642748563001e024a000c331065e001c20687390de21cf42478413001a0ca419980d50fa212bc20b8001076a07d400e81d903aa100c02987cd27120de496d818f03c6202c005825d0255000600683290666001c378873d091e03543e68417081a1f4410684af0e72104c1988403000212248f5822504d209745254001800e1bc439e848f0f9a105c20687d1041a12bc3938413065e0ca420187b324f204a424694bb000202640d880850016067200ec1a306c500360068013000e176c25785d90b92126c194833106661c6c2018417003e14241138125004205e40138607244e00744cd8054804f12bc2438227109622d42f1822b0a4a014417e82bd2082087c848806f039e03a423085b105c900961208ba8801b103420b87d1001a1f34106400d8806001c3e884af001a104c39c84171fa6156c4fc80a8801b001c34087d1095e105c006832903aa05e43e680218b1208ac1138831090d0036003832f0806105c1e192db0f9a52c41f4805d0fa24efc3ac92d7011e0832003c32f0806105c206800d000e004c01d805d0052519a003c0070806103400692db0f6a1cf419783290666105c42780210e4e1ccc0a881d7031e03f422982168043003420180070fa217742fc81f6800f100c206800d25b61ed43e880070f6e0cbc1948333082e00ac2cb820d29ba065c7ae8013075e519c06a880b235e1d643b081d101460cb40238739149601c457487f51c5500363e8840d065e0ccc20b8021004e003433b81d10bba16e43d9821a801b009c01080250e7a1f44257840d065e0ccc20b80330bfa177487181d7001a1c9c0174033804e00943e880070f6e103420b86010055009e01080250fa210341978403082e08040ff924f03ae07442ee8165021e50640a44021804a1cf43e884af000e1edc206832f06520ccc2018417012e06342ee90e300561cb42a684130e4e1ccc010802700a60ed42f181f501f2079c0e18231024204b2010c4170f6e17742578329080607bc0fa8020805f07d4399802e804b2114003c3290666001c2ef8025006614aca94941901aa1cf444f40338806177c206832f082e00cc0c681aa80671ecc2ef832906661c2c39e873301424b92012c0070bbe0092015c5dd041900963e687d1004a069c2434025881a0cbc1948333082e12bc2ee872d0e7a1ccc01e83b5014207d2003c0070a9a1f343e884af08261cf43938733004a17740308417081a0cbc39685290666009c00681f50056075c017c03702a100ae0c58486804f105c206832f0e5a0ca41998403007a3c047db8f8f076a05440cf8a5103ea075c54b8e94804b1ce4209840d080601840d285fd01290036206832f082e493c00640078fa210341948403082e1f3410685dd08261cf439c80070c020182003c1f7113e02540034021844e2aea006c1ef03ad002e7e9816d135a188404440098372534c2ee400780124d5c42780f1004201f4003800b075e09943b08517234a0412005c007109e03c49ab8419004203cc96d809d0016041428b818923061b4c36e84e5031e00c40d98455084e094a005c0412349001e42780f126ae03cc06b807d25b637bc7748f9b1ec23ebc159800b0066001c1c882631d0a3cfc0a982e504e225d4414909509e613d4034400ba36e16b2004c00926ae002c1aa93f722a6106403e807b072e0d3400680e31d0a37bc7748f9b1f5e3d840a982e5056620944ba924b0942394c0da8fb680174d5c0e8800d1d0a37bc74f8ee91f36002c0a980e1011a042417281151046209478f881b21921fe40bf935103d60ee41af8a42801b013c1bc400b9d0a37bc74f885f1dd1002645283910219001e00380d31285001e0248027001600340038f3f00123b0c0ef802b004900260248027000e3cfc0048e9d001600bc015801f00fd00ae49783d5126500960ef8934800f009c024800d03e64d5c6ec804b1e8613440048e9d1a2a002c45283f51c8a00e48ff814b029a221c0e8807b00560094003815a8073100c79483bd08023cdc0808f30804f003401c82ff004d00e64a180d30ff2007c01c800b1286034c065803f01a20034025807f1f52015caa78fb880af115422c8173068900fe006804b04fe46a401f807f08a23ea201cc00d24d2250c069800d03be002c0048059009600e403f8fa91d3e3df478f8ee909a23ebc02b8f9b069e263a02bc1c9039a37bc1058fb68073250c069800d03be002c004807f00ae3a7c7298aa511523ba2013c1f3007203540138025092a09ac0de814c807301f403d826300560512003c0491e923b0c00681f326ae37640258f43000e015c02c80d5004a131c7a7862307ee3ca41099327104a0ac48648f07015e4eb424d8f410ce2026a005c3c3001500be02b805902c240d2005c0090092012c937802f09a2135c7a18f9d0072002c1d787610459002e02580491e8600340f99357114a1fe46f88e5500163c8201cc2ff28bd00be004800d211e00bc10a80ef2336009406a402f8012423c93787b5073200340038059009200e41d783b10eb21d841a586d3055206cc01892df02b2046c017808104ce391474e8f311e6e0d440814039a11e00340f9935704690026004800d0a5a00e41f08390807300e400680090a5a022c2708113013a045c0f392db03664202045c00d0012045c296808b01be044c96d408b801a00e427287190721))) (q (q (ReplayFast.packedGroup 6 0x1a60988068806b04c401a40438262010a018c131006100ae098802a803b04c400e408b826208aa044c1310479020e0988082810f04c4106404582620112042c131044d000e0988002810304c488a404f831a0042014c18d0c02013a013c027005203fa03fc12505fa089c182407d8c020042002ca9b000a2b2203cc13103f901d6098848680df01bc0988b9480df2d243db842d00be01bc5538ae700f2092c03a407b9112004203cc07900422e2a03ccb490f1e1edc5c9842d00de2b9c3df8927119a43945c240778a5654c400840758f1e093a039c01f002101c609881fd00220914010406f90de0042036d4ab002101a65f9815d16c623e458240638be6044411c91eb20e614440a0815480c30854008405f89f20042026c3e701f500c60268030808728cc1108171008501760c685dc80af07fc008402d87a6015c016805d15361b9c5b187831461017600883d307ce0f8c02b802d00be4b3449488d100ba1a54551405d80ae0174008405f950e091c56d402d80220f8c1f3802d051200441f1830f1546015c008830f153601761f380c70179015e016801107c6121a026c0bd05120c3c093403194422b2a016c3eb00210056108890e8023059c00a80611496296c0088a53005a249c4668a7f0f1e00848728a70805b00c403087bf04b228da00aca7f00c20e64525878f009a290c1a188c9077e0f6ca778929005a234453a80770029013652d8a7f00ae29b45258061070e0134532805980c6551a026c0610f56015c5368a5b0a4a292c0268a7f088e29e400891c914a5013602b8a6d00c2292c3c78a71009a290c19c8a5b0efa051a026c0611496015c88c859b125223b40088a530f6a0e648df88c9009a0a7437c9105204229e202bc01103b6294a026ca3711a2005634a8a2c80230134956801114e213dc02680150dca018452583c32146074c51b85df07b602fa026c01100c2126c5368481009a29c412881af11a24a5a026ca6d09020184008849b009a29942c78686809b00548508061149628dc1ed878f29de24a44238015002217c40b788f5145a0f0414e926f076653ec19b87610eda0e0453c401580c2292c3c78179032e29b400a8a3707b653bc49288c128c2296a00aca4b002205e40cb806114da017c53286ff0f1e296c0c19062802329fc52580110042296c0308a71002a0654536401594e200bc030804d0926299409e85e5146e0f6c0e3401194b6126c1cc806114961e3c3d58a75002a0084538801114fe162c1108a791a6629942918fd50956228c19c8921119e290a00aca5b14ea1de424d839900c229b42c780150042446200ac52500c2292c3c78169002a232419c8a42806b008c28381fc800f00d400340138026001a000c001000d013e0608006809b0134003404b8272001a024c7dd000d011e537800680832164003403f8d32001a01ec907000d00ee884800680731cdc00340378e16001a019c6f3000d00c63788006805f1bbc00340298a26001a013c50d000d008e284800680431f44003401f8316007c3da800107c60f0c8939003042a004c12683b103aa00ec20c86cb0da61b7405b84fb14dd007e05881310fa500761cc817c803716140c940198b960702007c28d010d00361c380908017178407640098c0e0712003ca7b000e0fac0078008800f2fbc0068bd700162f340038bab275208dc5f8400f94f600345eb800b179a001c0c58b6121420f0c4448b0307e22cdc5f883db0cea2eaa006c7cf17e200342418bee801b29ec3e78bf1001a003c0cc892710b608745f7800711120f8c0c59227166e027c5b0400f8f9e2fc453d886f16c20f6c581400d801629ec0068181003e2fc2006ca7b0bbe1f3c5f88bef001a1d84254400d800e2fbc3e78bf1042a2d8424180cd07c62fa4164807316062cdc3df90d70035002e53d9419000f2d84005800717e1002e03a8a7b10de01d453d818b177a002c5e685e70a4e1eac3ca8b030e0e0f6c3e2892707c607b41e183e9166e0cdc0db8be303f2057c5f4400b80ea29ec47e8716801306a45f74007803e29ea000c3290666100c20b80070de200343e6873d0e4e1f4425780010bb200240da81cb0016003c011912702660de407b843b003200f402a811d03e9006621b86f10c1a27c4a69844f05760e7c08e94b30eb601e2007c00b0002001c2ec87d1095e1cf420987cd001a100c20b800f0b2e18344a5805500da292c19683731d25003e00580010012072c3e884af0e4e1cf400680070de20ca4007811d04be1d6c3b2803d13f215da007c0010012001c3e884af0e4e1cf420687cd001a0cbc19483310666100c20b81f5001e4b6c0e586f113e213a4a69845308d204bc07e400f86f2003c075400b801200344524009800e00042ec87d10e721c9c20687cd001a1bc419483330806105c00487b525b605ec42780ad0552002c0e883af096e0324823910900321832005c0090f6a1c9c00386f10806103496d817b015a0aa40008329001a0ccc427873d0372063c130803108420aea004c007000217643e884af0e721c9c39e840d08261f3400686f1065e0ca41988403082e0de400593f70012029436c822500790026194800700021764006841708060cc419787cd0826103439e87270e721f441bc800b27ee1bc4199910913e213a4004856302ee11a2005c71b03a24d5c05a84ad003a) (ReplayFast.packedGroup 5 0x13400484af004b179417e40238022005c1e680090b2e4b7c207802304f600bc1368025000a000477e8f691f6a395c7a780e713720b8418e402f800a002496f8023002e0f342cb840f095e0954337802f006e00946d580db015a27c41da402580120142011c017079a06740048597081212bc552802301a6010a011c1bf1f19005e0028001002e018420c4017800a00240008415003e005c184883502ea003e007806b0f72012200bc009082a007c00b801100464b7c0f381912969008e0088017082a07fc0048415000600d402e401f8276004200bc005082a002401b801725ca00ec0154017882a12bc02a801101a60072004c07700220014257804d002e178c004801f051601d4046852500de00c4494892511da23042d7847f0d6e00dc303802309ca010422284e30cfa009200bc01f0249002602f812500be0134257800900de0a2c03880850b39002600283cf006600fc05d86d30dba00f40338005000200240238023002e534a03fc04d011e2f9203ac079000a12bc02685e30002173424086ed0062249446094270e921d2c03a407982c60132018c005095e013400080c30062007203ac45d0062066a038c005000200c2036cb5515662d42034cb7115662dba032c97f095d018e5df8b7d15660f5c5b140138026067200ac7830eee0ce400a846a80b7149c35b86bb22b643f202cc04d177e08cc5b1401b809a022c1a3801b16c6230c5be4013800a04a40098010809b01cc03a4031842a0f9c069860704060a840a1402d8c1e18a431282070b92000a00ec073010900160028b63002201e4002807116fa024410a83d70d520cfc4928869003a02f456483e729320e9a00ec09100f201c4002801100da1bfc5d692290a6e01bc03f806300d100160388091010600143738126800b01c4048828b00f201c4016819d002201b409280910f5608542928005168a0e1c2238059048220ac2f980cc800b01e40388083000a004403681250a4a00b40ce87770122085400e90d9052603641208031009a0334415404d812201e4038806d094a0492018c0790bee0042016c08300f201c4008806d024a024404580050dce00b42f984a505f900160028aa2805b01e4038808b0eea0f34008806d024a02443c18215094a20ac01688fb11ee233449087a100ca4bc42be8383010a077424c850b009900b60388083002200b404886ff00b61c7418681f10061020e03c8071002201b409280910dfe085404585f7245214dc037819b010a01fc37292f1019a24a404188ed11a20e3416f890c80b301640484093aa6e0492048c01100ea091403c408f829e2dd2046c1250b96022a03fc13100fd)) (q (ReplayFast.packedGroup 4 0x126c01580870b92165c20084af01160bf43be86bf0bca048c03e813e8003013400880030c0200140068001079a085420c839500f600242578125006e009c007806f008e122404582fd0036006403f8445009602e4044400f800a000400683cd042a1064004802700f6049425785cd001e005c0638b6f002a01a200bc005001a01ec092800f095e173400083cd042a1064004802700da2d4400ac085026a034c22289bc801f002403184ae801b00340048383000612bc039819d009a0af40088601011604943be81470b6a0ce45b1400d809a00140008011042a10641e1819d076e25bc00185df001a002403c808b05fa01441148523002a2df2006c00500120af40008011042a10641e1819d076e12bc04582fd168a2d8c3ec80dd01260112001c011000601cc00685370039000e002800100e600341e78215083200242578003001e169402a80390052011c2ee400f800a08540008073001a0f3c20c8009003e12bc1c98395001e009c02a400f800a00240008309001d000e002800100e600341e78419001212bc001805308ee042a006c04d002e008c0bc8409079a0edc0278009057a1eac257819d00f20494440800d067608a402c8b510eee149c02d80ce801b2d140408009095e06740928b6f001a2df2011c017081e015c00882010046) (q (ReplayFast.packedGroup 2 0x1f8401684f1124e22c404582fd200211140028001080a0fec0048087002200dc4f880068007000420283fb0012021c1e984af000601bc2ec804d057a22043e080731256067404582fd024a19d4005400380020fec0048405093600ac1e9804d002601cc17e8003239a0192001c04d0012014400083fb080a) (ReplayFast.packedGroup 1 0x5004200242578073000200940264001800601ec00484af0b2e014400083fb07a6013415e87c11256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30107 : (runProg 6 (evenMask 217) (s30107,get4 s30107 0) p30107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6643 := (m.poolC false [34, 46] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h52 h62 h64 h78 h91 h96 h103 h106 h124 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z755,Z4675,Z755,Z755⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5966,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2442 103),Z6914,(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u68 Z171 68),Z3620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5056 u15 15) u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6218,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z7259,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z389 1),Z3833,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1176,(R (R Z5305 u62 62) u126 126),Z1176,Z1176⟩,⟨(R Z2053 u39 39),(R Z6394 u52 52),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2810 53),Z7483,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4286,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1367,(R (R Z5586 u62 62) u126 126),Z1367,Z1367⟩,⟨Z2245,(R Z6622 u52 52),Z2245,Z2245⟩,⟨Z2999,Z7708,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R (R Z4729 u62 62) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,Z7018,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z214 65),Z3696,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),Z5106,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1939,(R Z6286 u52 52),Z1939,Z1939⟩,⟨(R Z2714 u124 124),Z7379,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R u96 Z1210 96),(R (R Z5388 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7549,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z641,(R Z4367 u91 91),Z641,Z641⟩,⟨Z1469,(R Z5773 u106 106),Z1469,Z1469⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6666 u52 52),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3073 u52 52) u64 64),Z7755,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3531,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z895,(R Z4944 u15 15),Z895,Z895⟩,⟨(R Z1762 u106 106),Z6074,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2494 128),Z7089,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3735,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1108,(R (R Z5181 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1973,Z6316,Z1973,Z1973⟩,⟨(R u53 Z2736 53),Z7419,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z526,(R (R (R Z4114 u15 15) u62 62) u126 126),Z526,Z526⟩,⟨(R u57 Z1250 57),(R Z5424 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨(R u57 Z2914 57),Z7609,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4556 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1528 96),(R Z5815 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2344,Z6745,Z2344,Z2344⟩,⟨(R Z3234 u64 64),Z7833,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3583,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z956,(R Z5025 u15 15),Z956,Z956⟩,⟨(R u4 Z1825 4),Z6148,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,Z7193,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3778,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1134,(R Z5232 u124 124),Z1134,Z1134⟩,⟨(R u103 Z2022 103),Z6338,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2753,Z7450,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z564 4),(R Z4195 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1330,Z1330⟩,⟨Z2216,(R Z6562 u52 52),Z2216,Z2216⟩,⟨(R u121 Z2938 121),Z7657,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z737,Z4600,Z737,Z737⟩,⟨(R u96 Z1581 96),Z5856,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,Z6831,Z2402,Z2402⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4702 u62 62) u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5974,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2446,Z6940,Z2446,Z2446⟩⟩,⟨⟨Z175,Z3641,Z175,Z175⟩,⟨(R u68 Z1013 68),Z5072,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6234,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2661,Z7275,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1180,(R (R Z5312 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2059 103),Z6414,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2833 117),Z7509,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4302 u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1403,(R (R Z5685 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2258,Z6641,Z2258,Z2258⟩,⟨(R u57 Z3003 57),Z7720,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4904 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6020,Z1706,Z1706⟩,⟨(R Z2479 u64 64),Z7027,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z228,Z3712,Z228,Z228⟩,⟨(R u117 Z1069 117),(R Z5148 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z6298,Z1949,Z1949⟩,⟨(R Z2718 u124 124),Z7392,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z462 u14 14),Z3884,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1217 96),Z5396,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2100 57),Z6474,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,Z7575,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4413 u62 62) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1484,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1484,Z1484⟩,⟨Z2304,Z6678,Z2304,Z2304⟩,⟨(R (R Z3078 u52 52) u64 64),Z7779,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3543,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z905,(R (R Z4961 u15 15) u91 91),Z905,Z905⟩,⟨(R Z1788 u39 39),(R Z6094 u52 52),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z2499 128),Z7122,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z315,Z3741,Z315,Z315⟩,⟨Z1116,(R (R (R Z5190 u62 62) u124 124) u126 126),Z1116,Z1116⟩,⟨(R u103 Z2005 103),Z6321,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2740 117),Z7430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4127,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1279 121),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,(R Z6526 u52 52),Z2160,Z2160⟩,⟨(R u57 Z2921 57),Z7620,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4567 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1534 78),(R (R Z5826 u62 62) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2348,Z6787,Z2348,Z2348⟩,⟨(R u128 Z3247 128),(R Z7838 u52 52),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z968 u91 91),(R Z5029 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),Z6160,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,Z7199,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z352 4),Z3786,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1151,(R Z5268 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2026 103),(R Z6344 u52 52),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2759 53),Z7458,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4224,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1338,(R (R Z5530 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2224,Z6581,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z7679,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z743,(R (R Z4615 u62 62) u126 126),Z743,Z743⟩,⟨(R u96 Z1588 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6842,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z783 u15 15) u32 32),Z4708,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5986,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2455,Z6955,Z2455,Z2455⟩⟩,⟨⟨(R u1 Z192 1),Z3651,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u53 Z1027 53),Z5083,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6254,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2693,Z7283,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z418 65),Z3859,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1189,Z5339,Z1189,Z1189⟩,⟨(R u103 Z2065 103),Z6434,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7516,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4310,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1420 u32 32),(R (R Z5703 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,Z6653,Z2267,Z2267⟩,⟨(R u57 Z3013 57),(R Z7728 u52 52),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z4921 u15 15),Z859,Z859⟩,⟨Z1729,Z6041,Z1729,Z1729⟩,⟨Z2485,(R Z7034 u52 52),Z2485,Z2485⟩⟩,⟨⟨(R Z254 u14 14),Z3719,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1088,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1088,Z1088⟩,⟨Z1963,Z6304,Z1963,Z1963⟩,⟨(R u53 Z2725 53),Z7401,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4058 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1226 96),Z5407,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2126 121),Z6494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),Z7585,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4419,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1497,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1497,Z1497⟩,⟨Z2318,Z6690,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7785 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z914,(R Z4995 u15 15),Z914,Z914⟩,⟨(R u103 Z1797 103),Z6114,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7133,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u103 Z322 103),Z3756,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1123,Z5207,Z1123,Z1123⟩,⟨(R u103 Z2010 103),Z6328,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2744 117),Z7438,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4181 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1300,Z1300⟩,⟨Z2195,Z6542,Z2195,Z2195⟩,⟨(R u121 Z2930 121),Z7627,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4575 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1543 78),(R (R Z5837 u62 62) u126 126),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2359,Z6795,Z2359,Z2359⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7849 u52 52),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3598,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5040 u15 15) u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6186,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2605,Z7223,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z366 68),Z3803,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1158,(R Z5282 u124 124),Z1158,Z1158⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R u117 Z2782 117),Z7471,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4248 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1346,(R (R Z5564 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2236,Z6592,Z2236,Z2236⟩,⟨Z2946,Z7689,Z2946,Z2946⟩⟩,⟨⟨Z747,(R (R Z4642 u62 62) u126 126),Z747,Z747⟩,⟨Z1595,(R (R Z5871 u62 62) u126 126),Z1595,Z1595⟩,⟨(R u103 Z2432 103),Z6866,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z794 96),(R (R Z4716 u62 62) u126 126),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1653 96),Z5998,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2461,Z6979,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z207 65),Z3689,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),(R Z5088 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),Z6273,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,(R Z7290 u52 52),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z427 65),Z3863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5380 u62 62) u106 106) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2070,Z6450,Z2070,Z2070⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7525,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z637,(R Z4340 u91 91),Z637,Z637⟩,⟨Z1447,(R Z5760 u106 106),Z1447,Z1447⟩,⟨(R Z2290 u106 106),Z6658,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3037 121),Z7737,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,(R Z4936 u15 15),Z885,Z885⟩,⟨Z1744,Z6054,Z1744,Z1744⟩,⟨Z2489,Z7071,Z2489,Z2489⟩⟩,⟨⟨(R u78 Z269 78),Z3726,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1098,Z5164,Z1098,Z1098⟩,⟨Z1969,Z6310,Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z7412,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4088 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2141,Z6510,Z2141,Z2141⟩,⟨(R u128 Z2903 128),Z7599,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4505 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,(R (R Z5805 u62 62) u126 126),Z1505,Z1505⟩,⟨Z2323,Z6716,Z2323,Z2323⟩,⟨Z3230,(R Z7794 u52 52),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3574,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z928,(R (R (R Z5018 u15 15) u106 106) u124 124),Z928,Z928⟩,⟨(R u103 Z1808 103),Z6130,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7184,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3762,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1127,(R (R Z5219 u91 91) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2014 103),Z6333,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2749 117),Z7444,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4186,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1311,Z1311⟩,⟨Z2207,Z6550,Z2207,Z2207⟩,⟨(R u121 Z2934 121),(R Z7641 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1568,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1568,Z1568⟩,⟨(R u78 Z2383 78),Z6815,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3603,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5049 u15 15) u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6206,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z7243,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z378 68),Z3827,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1165,(R (R Z5296 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2046,Z6374,Z2046,Z2046⟩,⟨(R u117 Z2789 117),(R Z7477 u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z599,(R Z4254 u91 91),Z599,Z599⟩,⟨Z1352,(R (R Z5579 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2240,Z6610,Z2240,Z2240⟩,⟨(R u57 Z2954 57),Z7699,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z751,Z4652,Z751,Z751⟩,⟨(R u96 Z1635 96),(R Z5947 u52 52),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u103 Z2438 103),Z6874,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z756,(R (R Z4685 u62 62) u126 126),Z756,Z756⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5969,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2443,(R Z6915 u52 52),Z2443,Z2443⟩⟩,⟨⟨(R u68 Z172 68),Z3623,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1008 68),(R Z5058 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),Z6222,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2646,Z7261,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R (R Z5308 u62 62) u126 126),Z1177,Z1177⟩,⟨(R Z2055 u39 39),Z6402,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2817 53),(R Z7484 u52 52),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4287,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1394,(R Z5663 u106 106),Z1394,Z1394⟩,⟨Z2248,Z6630,Z2248,Z2248⟩,⟨(R u57 Z3000 57),Z7715,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z833,(R (R Z4730 u62 62) u126 126),Z833,Z833⟩,⟨(R u65 Z1692 65),Z6013,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z7020 u52 52),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z218 65),Z3707,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),(R (R Z5113 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,Z6293,Z1942,Z1942⟩,⟨Z2715,Z7384,Z2715,Z2715⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨Z1212,Z5389,Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7552,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z644,(R Z4368 u91 91),Z644,Z644⟩,⟨Z1470,(R Z5774 u106 106),Z1470,Z1470⟩,⟨Z2295,Z6673,Z2295,Z2295⟩,⟨(R (R Z3074 u52 52) u64 64),Z7759,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z897,(R (R (R Z4950 u15 15) u62 62) u126 126),Z897,Z897⟩,⟨(R Z1763 u106 106),Z6078,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2496 128),Z7091,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R Z304 u39 39),Z3737,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1113,(R (R Z5185 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1974,Z6317,Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z7420,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z532,(R (R (R Z4115 u15 15) u62 62) u126 126),Z532,Z532⟩,⟨(R u121 Z1268 121),(R (R Z5428 u91 91) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z6521,Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z7615,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4563 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5816 u62 62) u126 126),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2345,Z6759,Z2345,Z2345⟩,⟨(R Z3235 u64 64),Z7834,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z964 u91 91),(R (R Z5026 u15 15) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),Z6150,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2580,Z7196,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z346 4),Z3780,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1135,(R (R Z5233 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u103 Z2023 103),Z6340,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2754 53),Z7455,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4196 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1335,(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),Z1335,Z1335⟩,⟨Z2220,Z6570,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z7673,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z738,Z4608,Z738,Z738⟩,⟨(R u96 Z1582 96),(R (R Z5858 u62 62) u126 126),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2404,Z6834,Z2404,Z2404⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3418,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R (R Z4703 u62 62) u126 126),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1646 96),Z5978,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u103 Z2447 103),Z6941,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u1 Z176 1),Z3642,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),Z5076,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z6236,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2662,Z7279,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z404 1),Z3841,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1181,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2061 103),Z6418,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7510 u52 52),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4305 u62 62) u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1404,(R (R Z5691 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2259,Z6642,Z2259,Z2259⟩,⟨(R u57 Z3010 57),Z7723,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3473,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4906 u15 15) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z6022 u52 52),Z1712,Z1712⟩,⟨Z2481,(R Z7029 u52 52),Z2481,Z2481⟩⟩,⟨⟨Z244,Z3713,Z244,Z244⟩,⟨Z1070,(R Z5150 u106 106),Z1070,Z1070⟩,⟨Z1954,Z6300,Z1954,Z1954⟩,⟨(R u53 Z2721 53),(R Z7393 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,Z3885,Z464,Z464⟩,⟨(R u96 Z1219 96),(R (R Z5401 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),Z6478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2896 128),(R Z7576 u52 52),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4414 u62 62) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1485,Z1485⟩,⟨Z2310,Z6680,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7782,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3545,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z908,(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),Z908,Z908⟩,⟨(R Z1791 u39 39),Z6102,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u128 Z2500 128),Z7123,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u103 Z316 103),Z3743,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1118,(R (R Z5192 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u103 Z2007 103),Z6322,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2741 117),Z7431,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4128,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z5466 u91 91) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z6533,Z2161,Z2161⟩,⟨(R u57 Z2926 57),(R Z7621 u52 52),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4569 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1537 96),(R (R Z5830 u62 62) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2349,Z6788,Z2349,Z2349⟩,⟨Z3263,Z7843,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R Z5032 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6162 u52 52),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2598,Z7211,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1153,(R (R Z5274 u106 106) u124 124),Z1153,Z1153⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2760 53),Z7464,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4245 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1339,(R Z5544 u106 106),Z1339,Z1339⟩,⟨Z2232,Z6582,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z7682,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z744,(R (R Z4616 u62 62) u126 126),Z744,Z744⟩,⟨(R u96 Z1589 96),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2428,Z6843,Z2428,Z2428⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z4713 u62 62) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5990,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2456,Z6967,Z2456,Z2456⟩⟩,⟨⟨(R u1 Z193 1),Z3671,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u53 Z1032 53),Z5084,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6262,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2695,Z7284,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z421 65),Z3860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1192,(R Z5375 u106 106),Z1192,Z1192⟩,⟨(R u103 Z2066 103),Z6438,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2845 117),Z7517,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4312,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1431 96),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2273,Z6654,Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R Z7730 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3489,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,(R (R Z4922 u15 15) u91 91),Z864,Z864⟩,⟨Z1734,Z6042,Z1734,Z1734⟩,⟨(R u128 Z2486 128),Z7048,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u78 Z262 78),Z3721,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1090,Z5157,Z1090,Z1090⟩,⟨Z1965,Z6305,Z1965,Z1965⟩,⟨(R u53 Z2726 53),Z7405,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4063 u15 15) u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1228 96),(R (R Z5410 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2128 121),Z6497,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),(R Z7586 u52 52),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z684 78),Z4480,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1498,Z5789,Z1498,Z1498⟩,⟨Z2319,Z6692,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7787,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z915,(R (R (R Z5000 u15 15) u62 62) u126 126),Z915,Z915⟩,⟨(R u103 Z1802 103),Z6118,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7142,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u103 Z327 103),Z3758,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1124,(R Z5208 u91 91),Z1124,Z1124⟩,⟨(R u103 Z2011 103),Z6329,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2745 117),Z7439,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4182 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R Z5480 u91 91),Z1302,Z1302⟩,⟨Z2196,Z6546,Z2196,Z2196⟩,⟨(R u121 Z2931 121),(R Z7628 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4580 u106 106) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1553,(R (R Z5841 u62 62) u126 126),Z1553,Z1553⟩,⟨(R (R Z2374 u14 14) u62 62),Z6800,(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3599,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R Z5041 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6190,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,Z7224,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z367 68),Z3806,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1161,(R (R Z5283 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2041,Z6365,Z2041,Z2041⟩,⟨(R u117 Z2783 117),Z7474,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1347,(R (R Z5570 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2237,(R Z6594 u52 52),Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7691,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z748,(R (R Z4644 u62 62) u126 126),Z748,Z748⟩,⟨Z1599,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1599,Z1599⟩,⟨Z2434,Z6869,Z2434,Z2434⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z797 78),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6988,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z208 65),Z3690,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨Z2704,Z7303,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,(R Z5381 u106 106),Z1205,Z1205⟩,⟨Z2071,Z6454,Z2071,Z2071⟩,⟨Z2859,Z7527,Z2859,Z2859⟩⟩,⟨⟨Z638,(R (R (R Z4362 u62 62) u91 91) u126 126),Z638,Z638⟩,⟨Z1450,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1450,Z1450⟩,⟨(R (R Z2291 u106 106) u124 124),Z6660,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),Z7738,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R (R Z4937 u15 15) u91 91),Z888,Z888⟩,⟨Z1750,Z6058,Z1750,Z1750⟩,⟨Z2491,Z7072,Z2491,Z2491⟩⟩,⟨⟨(R u78 Z274 78),Z3727,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1099,(R (R Z5170 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1970,Z6312,Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z7414,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4092 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5417 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6512,Z2145,Z2145⟩,⟨Z2904,Z7600,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4506 u62 62) u126 126),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5809 u62 62) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2325,Z6719,Z2325,Z2325⟩,⟨Z3231,(R Z7806 u52 52),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3575,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z935,(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),Z935,Z935⟩,⟨Z1815,Z6133,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7185,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3763,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1128,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1128,Z1128⟩,⟨(R u103 Z2016 103),Z6334,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2750 117),Z7447,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4187,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,(R (R Z5500 u91 91) u124 124),Z1316,Z1316⟩,⟨Z2210,Z6553,Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z7648,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z732,(R (R (R Z4584 u62 62) u106 106) u126 126),Z732,Z732⟩,⟨Z1571,(R Z5851 u124 124),Z1571,Z1571⟩,⟨(R u78 Z2389 78),Z6823,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3606,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5052 u15 15) u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6210,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z7244,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z379 68),Z3828,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1167,(R (R Z5301 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2047,Z6378,Z2047,Z2047⟩,⟨Z2806,Z7479,Z2806,Z2806⟩⟩,⟨⟨Z618,(R Z4274 u106 106),Z618,Z618⟩,⟨Z1358,(R (R Z5582 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2241,Z6613,Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z7701,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z752,Z4658,Z752,Z752⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5954,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2439,Z6878,Z2439,Z2439⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z757,(R (R Z4686 u62 62) u126 126),Z757,Z757⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5970,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2444 103),Z6928,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3629,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1010 68),Z5059,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z6224,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z7262,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z395 1),Z3837,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1178,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1178,Z1178⟩,⟨(R u103 Z2057 103),Z6406,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2819 53),Z7497,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4294,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1397,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1397,Z1397⟩,⟨Z2254,Z6634,Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z7718,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z4731 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),Z7022,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3708,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),Z5114,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,Z6294,Z1945,Z1945⟩,⟨(R Z2716 u124 124),Z7388,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z450,Z3882,Z450,Z450⟩,⟨(R u96 Z1213 96),Z5390,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7558,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z645,Z4388,Z645,Z645⟩,⟨Z1472,(R (R Z5776 u106 106) u124 124),Z1472,Z1472⟩,⟨Z2299,Z6674,Z2299,Z2299⟩,⟨(R Z3075 u64 64),Z7760,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3539,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,(R Z4951 u15 15),Z899,Z899⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u128 Z2497 128),Z7104,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3738,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1114,Z5186,Z1114,Z1114⟩,⟨Z1975,Z6318,Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z7428,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4116 u15 15) u62 62) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1270 121),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,Z6522,Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z7618,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4564 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1531,Z5817,Z1531,Z1531⟩,⟨Z2346,Z6761,Z2346,Z2346⟩,⟨Z3237,(R Z7835 u52 52),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3586,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z966,(R (R (R Z5027 u15 15) u62 62) u126 126),Z966,Z966⟩,⟨(R u4 Z1833 4),Z6153,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2581 u52 52),Z7197,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3782,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1137,Z5234,Z1137,Z1137⟩,⟨(R u103 Z2024 103),(R Z6341 u52 52),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2756 53),Z7456,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4199,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1336,(R (R Z5507 u91 91) u124 124),Z1336,Z1336⟩,⟨Z2221,Z6578,Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z7674,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z740,(R Z4612 u124 124),Z740,Z740⟩,⟨(R u96 Z1583 96),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2407,Z6835,Z2407,Z2407⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3420,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4704 u62 62) u126 126),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5982,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2450,Z6942,Z2450,Z2450⟩⟩,⟨⟨(R u1 Z180 1),Z3644,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),(R Z5078 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z6242,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2663,Z7280,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z405 1),Z3854,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R Z5326 u91 91),Z1182,Z1182⟩,⟨(R u103 Z2062 103),Z6422,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2836 117),Z7512,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4306 u62 62) u126 126),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1410,(R (R Z5696 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2261,Z6643,Z2261,Z2261⟩,⟨(R u57 Z3011 57),Z7724,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4919 u15 15) u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z6030,Z1720,Z1720⟩,⟨(R u128 Z2483 128),Z7031,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3716,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1076,(R Z5152 u106 106),Z1076,Z1076⟩,⟨Z1959,Z6301,Z1959,Z1959⟩,⟨(R u53 Z2722 53),Z7398,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3886,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1222 96),Z5402,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),Z6482,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z7582,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4415 u62 62) u126 126),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1495,(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),Z1495,Z1495⟩,⟨Z2313,(R Z6681 u52 52),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7783,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z911,(R (R (R Z4977 u15 15) u62 62) u126 126),Z911,Z911⟩,⟨(R u103 Z1792 103),Z6110,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2502,Z7124,Z2502,Z2502⟩⟩,⟨⟨(R u103 Z317 103),Z3750,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1119,(R Z5193 u91 91),Z1119,Z1119⟩,⟨(R u103 Z2008 103),Z6325,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2742 117),Z7434,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z545 u91 91),Z4143,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1288,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z1288,Z1288⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z7623,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4571 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5833 u62 62) u126 126),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2350,Z6789,Z2350,Z2350⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7844 u52 52),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,(R (R (R Z5034 u15 15) u62 62) u126 126),Z970,Z970⟩,⟨(R u68 Z1853 68),Z6174,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2599,Z7212,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3789,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1154,(R (R (R Z5275 u62 62) u106 106) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2028 103),Z6354,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2763 53),Z7465,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4246 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1340,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1340,Z1340⟩,⟨Z2233,Z6585,Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z7683 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z745,Z4618,Z745,Z745⟩,⟨Z1593,(R (R Z5868 u62 62) u126 126),Z1593,Z1593⟩,⟨(R u103 Z2429 103),Z6845,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u78 Z787 78) 96),(R (R Z4714 u62 62) u126 126),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5993,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2458,Z6976,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R (R Z5086 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6270,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2696,Z7287,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,(R Z5376 u106 106),Z1195,Z1195⟩,⟨Z2067,Z6440,Z2067,Z2067⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7518,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4315 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1432 96),(R (R Z5707 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,Z6656,Z2275,Z2275⟩,⟨(R u57 Z3015 57),Z7735,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3491,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z877,(R Z4932 u15 15),Z877,Z877⟩,⟨Z1738,Z6046,Z1738,Z1738⟩,⟨Z2487,Z7050,Z2487,Z2487⟩⟩,⟨⟨(R u78 Z263 78),Z3722,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1091,(R Z5162 u124 124),Z1091,Z1091⟩,⟨Z1966,Z6306,Z1966,Z1966⟩,⟨(R u53 Z2727 53),Z7406,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4067 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1231,Z5411,Z1231,Z1231⟩,⟨Z2138,Z6502,Z2138,Z2138⟩,⟨Z2901,Z7593,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z685 78),Z4486,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,(R (R Z5794 u62 62) u126 126),Z1499,Z1499⟩,⟨Z2320,(R Z6694 u52 52),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7788,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3566,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z916,(R (R Z5012 u15 15) u106 106),Z916,Z916⟩,⟨(R u103 Z1803 103),Z6122,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7155,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z328,Z3760,Z328,Z328⟩,⟨Z1125,(R (R Z5212 u91 91) u106 106),Z1125,Z1125⟩,⟨(R u103 Z2012 103),Z6330,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2747 117),Z7440,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4183 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1304,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1304,Z1304⟩,⟨Z2198,Z6548,Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R Z7630 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1564,(R (R Z5845 u62 62) u126 126),Z1564,Z1564⟩,⟨Z2376,Z6803,Z2376,Z2376⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3601,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5045 u15 15) u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z7235,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z372 68),Z3823,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1162,(R (R Z5290 u62 62) u126 126),Z1162,Z1162⟩,⟨Z2042,Z6366,Z2042,Z2042⟩,⟨(R u117 Z2785 117),Z7475,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4251,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1348,(R (R Z5575 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2238,Z6602,Z2238,Z2238⟩,⟨(R u57 Z2949 57),Z7692,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z749,Z4646,Z749,Z749⟩,⟨(R Z1605 u91 91),Z5923,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u103 Z2435 103),Z6870,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1668 1),Z6006,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2465,Z6997,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z212 65),Z3691,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),(R Z5101 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,Z6278,Z1935,Z1935⟩,⟨Z2705,Z7329,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u32 32),Z5382,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,Z6457,Z2072,Z2072⟩,⟨(R (R Z2880 u52 52) u64 64),Z7528,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z639,(R (R (R Z4364 u62 62) u91 91) u126 126),Z639,Z639⟩,⟨Z1455,(R Z5768 u106 106),Z1455,Z1455⟩,⟨(R (R Z2292 u106 106) u124 124),Z6662,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7751,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z889,(R Z4938 u15 15),Z889,Z889⟩,⟨(R Z1760 u106 106),Z6062,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2492 128),Z7076,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z277,Z3729,Z277,Z277⟩,⟨Z1103,Z5171,Z1103,Z1103⟩,⟨Z1971,Z6313,Z1971,Z1971⟩,⟨(R u53 Z2732 53),Z7417,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,(R Z4108 u15 15),Z517,Z517⟩,⟨(R u57 Z1244 57),(R (R Z5421 u91 91) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2147,Z6513,Z2147,Z2147⟩,⟨(R u128 Z2905 128),Z7601,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4507 u62 62) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R Z5812 u62 62) u126 126),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2336,Z6725,Z2336,Z2336⟩,⟨(R Z3232 u64 64),(R Z7810 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3577,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z938,(R Z5021 u15 15),Z938,Z938⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7189,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3775,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1129,(R Z5221 u91 91),Z1129,Z1129⟩,⟨(R u103 Z2018 103),Z6336,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2751 117),Z7448,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4188,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1317,Z1317⟩,⟨Z2212,Z6554,Z2212,Z2212⟩,⟨(R u121 Z2936 121),Z7649,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z733,(R Z4586 u106 106),Z733,Z733⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5852 u62 62) u126 126),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6825,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3611,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),(R Z5053 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,Z6212,Z1865,Z1865⟩,⟨(R Z2634 u52 52),Z7253,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z384,Z3829,Z384,Z384⟩,⟨Z1169,Z5302,Z1169,Z1169⟩,⟨Z2050,Z6382,Z2050,Z2050⟩,⟨(R u53 Z2807 53),Z7480,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z619,(R Z4275 u106 106),Z619,Z619⟩,⟨Z1363,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1363,Z1363⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨(R u57 Z2956 57),Z7702,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z753,(R (R Z4666 u62 62) u126 126),Z753,Z753⟩,⟨(R u96 Z1637 96),Z5958,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2440,Z6902,Z2440,Z2440⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R (R Z4687 u62 62) u126 126),Z758,Z758⟩,⟨(R u96 Z1643 96),Z5972,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2445 103),Z6934,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R u68 Z174 68),Z3633,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1012 68),(R (R Z5071 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R Z6226 u52 52),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2660,Z7269,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z396 1),Z3839,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1179,(R Z5311 u124 124),Z1179,Z1179⟩,⟨(R u103 Z2058 103),Z6410,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2821 53),Z7498,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4298,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1398,(R (R Z5678 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2256,Z6638,Z2256,Z2256⟩,⟨(R u57 Z3002 57),Z7719,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R Z4732 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6018,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z7023,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z225,Z3710,Z225,Z225⟩,⟨(R u117 Z1067 117),(R (R Z5136 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z6296,Z1948,Z1948⟩,⟨(R Z2717 u124 124),Z7389,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3883,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z5395 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2095 57),Z6473,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2894 128),Z7574,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z651,Z4392,Z651,Z651⟩,⟨Z1473,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1473,Z1473⟩,⟨Z2302,Z6676,Z2302,Z2302⟩,⟨(R (R Z3077 u52 52) u64 64),Z7763,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z901,(R (R Z4952 u15 15) u91 91),Z901,Z901⟩,⟨(R Z1787 u39 39),Z6086,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2498,Z7120,Z2498,Z2498⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3739,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1115,(R (R Z5188 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1976,Z6320,Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z7429,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z541,Z4126,Z541,Z541⟩,⟨(R u121 Z1271 121),(R Z5430 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,Z6524,Z2159,Z2159⟩,⟨(R u57 Z2920 57),Z7619,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4565 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1532 78),(R (R Z5821 u62 62) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2347,Z6781,Z2347,Z2347⟩,⟨(R u128 Z3245 128),Z7837,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z967 u91 91),(R Z5028 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z6154,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2582 u52 52),Z7198,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3784,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1146,(R (R Z5256 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u103 Z2025 103),(R Z6342 u52 52),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2757 53),Z7457,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4220,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1337,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1337,Z1337⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7678,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z742,(R (R Z4614 u62 62) u126 126),Z742,Z742⟩,⟨(R u96 Z1587 96),(R (R Z5862 u62 62) u126 126),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2413,Z6836,Z2413,Z2413⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4706,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5985,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2454,Z6943,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z186 1),Z3647,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1023,Z5080,Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6246,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,(R Z7281 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z3858,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,(R (R Z5338 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2064 103),Z6426,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2843 117),Z7514,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4307 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1415 u32 32),(R (R Z5700 u62 62) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R Z6646 u52 52),Z2264,Z2264⟩,⟨(R u57 Z3012 57),Z7727,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3479,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4920 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6034,Z1726,Z1726⟩,⟨Z2484,(R Z7032 u52 52),Z2484,Z2484⟩⟩,⟨⟨(R Z250 u14 14),Z3718,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1087,(R (R Z5154 u106 106) u124 124),Z1087,Z1087⟩,⟨Z1961,Z6302,Z1961,Z1961⟩,⟨(R u53 Z2724 53),Z7400,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4055 u15 15),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 Z1223 96),(R Z5405 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),(R Z6486 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z7584,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4416 u62 62) u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1496,(R (R Z5787 u106 106) u124 124),Z1496,Z1496⟩,⟨Z2316,(R Z6682 u52 52),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7784,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,(R Z4978 u15 15),Z913,Z913⟩,⟨(R u103 Z1796 103),Z6112,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2507,Z7131,Z2507,Z2507⟩⟩,⟨⟨Z321,Z3753,Z321,Z321⟩,⟨Z1121,(R (R Z5206 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u103 Z2009 103),Z6326,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2743 117),Z7435,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z546,Z4171,Z546,Z546⟩,⟨Z1299,(R (R Z5478 u91 91) u124 124),Z1299,Z1299⟩,⟨Z2194,Z6538,Z2194,Z2194⟩,⟨(R u57 Z2929 57),Z7624,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4573 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2353,Z6790,Z2353,Z2353⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7846 u52 52),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R Z5035 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z6176,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z7221,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z365 68),Z3792,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,Z5278,Z1155,Z1155⟩,⟨(R u103 Z2029 103),Z6358,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2780 117),Z7470,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4247 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1342,(R (R Z5557 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2235,Z6589,Z2235,Z2235⟩,⟨(R u121 Z2945 121),(R Z7685 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z746,Z4622,Z746,Z746⟩,⟨Z1594,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1594,Z1594⟩,⟨Z2431,Z6853,Z2431,Z2431⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z788 78),(R (R Z4715 u62 62) u126 126),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5994,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2459,Z6978,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z206 65),Z3677,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),Z5087,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),Z6272,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,(R Z7288 u52 52),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z424 65),Z3862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,(R (R Z5379 u106 106) u124 124),Z1198,Z1198⟩,⟨Z2068,(R Z6442 u52 52),Z2068,Z2068⟩,⟨(R u117 Z2847 117),(R Z7520 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4336 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5759 u62 62) u106 106) u126 126),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6657,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7736,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3493,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,(R (R (R Z4935 u15 15) u62 62) u126 126),Z882,Z882⟩,⟨Z1739,Z6050,Z1739,Z1739⟩,⟨(R u128 Z2488 128),Z7068,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u78 Z268 78),Z3725,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1093,(R (R Z5163 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1968,Z6308,Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z7407,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z493,(R (R Z4082 u15 15) u106 106),Z493,Z493⟩,⟨Z1235,(R (R Z5413 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2140,Z6506,Z2140,Z2140⟩,⟨(R u128 Z2902 128),Z7594,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z686 78),Z4488,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,(R (R Z5800 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2321,(R Z6702 u52 52),Z2321,Z2321⟩,⟨Z3211,Z7791,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3572,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z917,(R (R Z5014 u15 15) u106 106),Z917,Z917⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7164,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨Z1126,(R Z5214 u91 91),Z1126,Z1126⟩,⟨(R u103 Z2013 103),Z6332,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2748 117),Z7441,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4184 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1305,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1305,Z1305⟩,⟨Z2200,Z6549,Z2200,Z2200⟩,⟨(R u121 Z2933 121),Z7639,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1566,(R (R Z5848 u62 62) u126 126),Z1566,Z1566⟩,⟨(R u78 Z2378 78),Z6813,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3602,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z5046 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6202,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2609,Z7242,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z373 68),Z3826,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1163,Z5293,Z1163,Z1163⟩,⟨Z2044,Z6370,Z2044,Z2044⟩,⟨(R u117 Z2786 117),Z7476,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z595,Z4252,Z595,Z595⟩,⟨Z1349,Z5576,Z1349,Z1349⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z7693,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z750,Z4650,Z750,Z750⟩,⟨(R u96 Z1634 96),Z5934,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u103 Z2436 103),Z6871,(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4726 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z6008,Z1680,Z1680⟩,⟨Z2467,Z7005,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z213 65),Z3692,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),Z5103,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z6284,Z1937,Z1937⟩,⟨(R Z2713 u124 124),Z7367,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u32 32),Z5383,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,Z6462,Z2082,Z2082⟩,⟨(R (R Z2881 u52 52) u64 64),Z7536,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z640,(R Z4366 u91 91),Z640,Z640⟩,⟨Z1459,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1459,Z1459⟩,⟨(R Z2293 u124 124),Z6664,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3068,Z7754,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3530,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z890,(R (R Z4942 u15 15) u106 106),Z890,Z890⟩,⟨Z1761,Z6070,Z1761,Z1761⟩,⟨Z2493,Z7084,Z2493,Z2493⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z1105,(R (R Z5176 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1972,Z6314,Z1972,Z1972⟩,⟨(R u53 Z2735 53),Z7418,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4113 u15 15) u62 62) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5423 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,Z6514,Z2149,Z2149⟩,⟨Z2908,Z7602,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4508 u62 62) u126 126),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1527 96),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2342,Z6737,Z2342,Z2342⟩,⟨(R Z3233 u64 64),Z7827,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3579,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z944,(R Z5022 u15 15),Z944,Z944⟩,⟨(R u4 Z1822 4),Z6146,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3776,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1130,(R Z5225 u106 106),Z1130,Z1130⟩,⟨(R u103 Z2021 103),Z6337,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2752 117),Z7449,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4190,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R Z5502 u91 91),Z1328,Z1328⟩,⟨Z2214,Z6560,Z2214,Z2214⟩,⟨(R u121 Z2937 121),Z7656,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z736,Z4596,Z736,Z736⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5855 u62 62) u126 126),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2401,Z6826,Z2401,Z2401⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5054 u15 15) u62 62) u124 124) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6214,Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z7254,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z387,Z3830,Z387,Z387⟩,⟨Z1172,Z5303,Z1172,Z1172⟩,⟨(R Z2052 u39 39),Z6386,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2808 53),(R Z7481 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4276 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1364,(R Z5585 u124 124),Z1364,Z1364⟩,⟨Z2243,Z6618,Z2243,Z2243⟩,⟨(R u121 Z2981 121),Z7707,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,(R (R Z4668 u62 62) u126 126),Z754,Z754⟩,⟨(R u96 Z1638 96),Z5962,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2441 103),Z6913,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30107 ok30107)
