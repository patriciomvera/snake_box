import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23189 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138550143057966) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 990900779202691086) (lf 12416589993) (lf 12416589993)) (lf 121509793849485) (lf 7852564533)) (node (node (lf 3288473613) (lf 1966192) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 7010456384819777716246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311441748167) (lf 3260681)) (node (node (lf 14563877015) (lf 9372063002007264231514) (lf 14563877015) (lf 14563877015)) (node (lf 101167016493206) (lf 1044956070164627482) (lf 101167016493206) (lf 101167016493206)) (lf 57731139018789) (lf 3490139)) (node (node (lf 105014166282383) (lf 7969714092754625363980) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 990899681972748336) (lf 13356277955) (lf 13356277955)) (lf 16175177901) (lf 9150503881753393463326))) (node (node (node (lf 1646737) (lf 117659824472116) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 6789095454835348815892) (lf 1417261) (lf 1417261)) (lf 52232104501263) (lf 16712114393)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 990883187553255446) (lf 797232803100295312) (lf 797232803100295312)) (lf 16711885001) (lf 3326231)) (node (node (lf 120407194820747) (lf 138003474497562) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550600218) (lf 7010609512704666730528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15973810374) (lf 3285391)) (node (node (lf 11208532131) (lf 7231970430594467725324) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512367419458) (lf 1044956072177893432) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16175194319) (lf 9371909846634584522782))) (node (node (node (lf 11476885643) (lf 7896134307331279798330) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 8560009907512451268628) (lf 103915728511117) (lf 103915728511117)) (lf 62127843418129) (lf 14020088513050675347516)) (node (node (lf 10201768082) (lf 139651667968076) (lf 10201768082) (lf 10201768082)) (node (lf 31339638579237) (lf 1044917583902130198) (lf 31339638579237) (lf 31339638579237)) (lf 9224362949183415074970) (lf 3309873)) (node (node (lf 4093911061) (lf 7674485122781442850828) (lf 4093911061) (lf 4093911061)) (node (lf 4094124077) (lf 1044923081460269088) (lf 4094124077) (lf 4094124077)) (lf 909421) (lf 3416479)) (node (node (lf 1026919682362613922) (lf 5682263785514463297550) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7047094345) (lf 8560262131081817030716) (lf 7047094345) (lf 7047094345)) (lf 16175177961) (lf 8855355984270085161004))) (node (node (node (lf 9961593105863934074890) (lf 119860458373196) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 34637904994319) (lf 846758100114833428) (lf 34637904994319) (lf 34637904994319)) (lf 16174948553) (lf 115457101795695841518534718)) (node (node (lf 14429708439) (lf 131955757547606) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 6936804518712649908250) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825364353055) (lf 3342663)) (node (node (lf 34636696870935) (lf 990874390789013516) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 8560081975002093977638) (lf 34638576082975) (lf 34638576082975)) (lf 1663147) (lf 95668115193886)) (node (node (lf 3288670247) (lf 6936696425724523053070) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 990910679236673616) (lf 13893214411) (lf 13893214411)) (lf 811059) (lf 131953073193006)))) (node (node (node (node (lf 548883) (lf 112162266251316) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 1044956069359321102) (lf 3154485291) (lf 3154485291)) (lf 130305886822541) (lf 16980549813)) (node (node (lf 5436219409) (lf 119861129461846) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 693636812295585814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 118761685926038) (lf 3244301)) (node (node (lf 12416458905) (lf 1130488178395004942) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423310975000) (lf 990882088712699936) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 130307766132933) (lf 3318163)) (node (node (lf 105014031999119) (lf 990882087370522636) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 120958090985520) (lf 14161600707) (lf 14161600707)) (lf 16980484301) (lf 8043708244528061857822))) (node (node (node (lf 109962438312080) (lf 139650057355316) (lf 109962438312080) (lf 109962438312080)) (node (lf 33538124849165) (lf 990876590349172756) (lf 33538124849165) (lf 33538124849165)) (lf 114912858267791) (lf 16711884985)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 7010609507207108591638) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12765696389844703002698) (lf 3244321)) (node (node (lf 837756402512576650) (lf 846773493613166640) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 990895282852429856) (lf 105016045559963) (lf 105016045559963)) (lf 66528037642341) (lf 3457393)) (node (node (lf 801734203301724323) (lf 846753702068322316) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 118211393151171) (lf 7969849227131725791292) (lf 118211393151171) (lf 118211393151171)) (lf 1958063) (lf 98967589650476))) (node (node (node (lf 5167751181) (lf 125356808634426) (lf 5167751181) (lf 5167751181)) (node (lf 130304812884133) (lf 6936768486617095995412) (lf 130304812884133) (lf 130304812884133)) (lf 12396716465226540187664) (lf 16980549853)) (node (node (lf 1237015) (lf 131955220676686) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 7010483408616565243930) (lf 33538661720085) (lf 33538661720085)) (lf 139103053766861) (lf 3277113)) (node (node (lf 1302559) (lf 6493920523659648335884) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 990888686051000356) (lf 68723570810925) (lf 68723570810925)) (lf 909355) (lf 3539325)) (node (node (lf 1324083581899038754) (lf 666610816484802574) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14564270279) (lf 990906279982137406) (lf 14564270279) (lf 14564270279)) (lf 16175145137) (lf 8043744281021662281772))) (node (node (node (lf 113811198828687) (lf 139651667968076) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 990899680093700116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6107619411) (lf 2089209)) (node (node (lf 2214797335) (lf 131956025983066) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 7969840201240773361690) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810649) (lf 3178833)) (node (node (lf 52231030431771) (lf 6789095450437302304780) (lf 52231030431771) (lf 52231030431771)) (node (lf 1432179320012783646) (lf 846767995719483430) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 8389533805) (lf 9371783745845017919518)) (node (node (lf 3825541157) (lf 720654012013346830) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 120960775340120) (lf 13893198019) (lf 13893198019)) (lf 2007251) (lf 112161863598126)))) (node (node (node (node (lf 1335443) (lf 119858847760436) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 7010438369321756573716) (lf 11611234467) (lf 11611234467)) (lf 8707800064226900869260) (lf 8121147479)) (node (node (lf 14026940559) (lf 138552827412566) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672361) (lf 6936696430122569564182) (lf 62125695672361) (lf 62125695672361)) (lf 1777753) (lf 3293455)) (node (node (lf 1269787) (lf 138003474448404) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 7010555469509138186272) (lf 16711622837) (lf 16711622837)) (lf 1099008067021611172) (lf 3391845)) (node (node (lf 855771900802154638) (lf 6936768482219049484300) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1459221259681833026) (lf 846777891324133432) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1957999) (lf 9371873817837565493278))) (node (node (node (lf 1812062219) (lf 1523770) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 6493974571253223391252) (lf 103915728511147) (lf 103915728511147)) (lf 1071971074416656582) (lf 1040507)) (node (node (lf 12013723795) (lf 113263388508236) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 855766398881218582) (lf 12148170915) (lf 12148170915)) (lf 104576584825607806998102042) (lf 3227943)) (node (node (lf 981886983751221386) (lf 138003474776124) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 855771896439357472) (lf 105015911211163) (lf 105015911211163)) (lf 16712016101) (lf 3375481)) (node (node (lf 125905424130211) (lf 990899679556829196) (lf 125905424130211) (lf 125905424130211)) (node (lf 963883583378350274) (lf 7969876248729490063420) (lf 963883583378350274) (lf 963883583378350274)) (lf 1974385) (lf 1409068))) (node (node (node (lf 94567664820362) (lf 9298122885732774887482) (lf 94567664820362) (lf 94567664820362)) (node (lf 8707709976289488486564) (lf 7969822183543728963604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 132505178595533) (lf 16980353213)) (node (node (lf 1252047977422454807) (lf 8855401038958056620110) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 103916265447589) (lf 720660609083113498) (lf 103916265447589) (lf 103916265447589)) (lf 69825364451415) (lf 3473723)) (node (node (lf 52229017165851) (lf 7674512144379207122956) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021045) (lf 990893084097576996) (lf 139100906021045) (lf 139100906021045)) (lf 1958125) (lf 3441023)) (node (node (lf 11745435815) (lf 990874390923231246) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 7969930296323065118788) (lf 15638012101) (lf 15638012101)) (lf 974965) (lf 8043591159733843034158))) (node (node (node (lf 927837191354318991) (lf 125358150811726) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524477583) (lf 990910675210141716) (lf 97318524477583) (lf 97318524477583)) (lf 14698569923) (lf 2040049)) (node (node (lf 3825410069) (lf 139654083887216) (lf 3825410069) (lf 3825410069)) (node (lf 12819308711) (lf 990896381961420826) (lf 12819308711) (lf 12819308711)) (lf 1810593) (lf 3178841)) (node (node (lf 52231030431759) (lf 990876589812301836) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015911243935) (lf 120957419896870) (lf 105015911243935) (lf 105015911243935)) (lf 7315693645) (lf 117658348077086)) (node (node (lf 7046897705) (lf 7674638246268285353998) (lf 7046897705) (lf 7046897705)) (lf 14698504331) (lf 1728691) (lf 113261375242286)))) (node (node (node (node (lf 598033) (lf 138550545711156) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 675621314274443284) (lf 12550791339) (lf 12550791339)) (lf 1695823) (lf 13872496543863466164312)) (node (node (lf 11879587985) (lf 136354072559706) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 990879889018322966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1549304248486395928) (lf 3211543)) (node (node (lf 50031738740763) (lf 138003474464790) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 6936804522011184791584) (lf 1531963) (lf 1531963)) (lf 16040927431) (lf 3309929)) (node (node (lf 10805829785) (lf 6936804511016068513804) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878649893058) (lf 990906279579484216) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8523735119) (lf 138549069316126))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 7674566191972782178324) (lf 103915460059277) (lf 103915460059277)) (lf 1071971074416623758) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 117661435084876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 936831192174034966) (lf 1466515) (lf 1466515)) (lf 120410684874907) (lf 3457325)) (node (node (lf 1812111373) (lf 16846127198) (lf 1812111373) (lf 1812111373)) (node (lf 9224227823600260169882) (lf 936836689732173856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175145129) (lf 3187075)) (node (node (lf 99517413531813) (lf 990910674673270796) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 7969930291925018607676) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510795824) (lf 131952938975276))) (node (node (node (lf 1171471) (lf 9372062984415078187066) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 7231970434992514236436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 132505178595473) (lf 14093884496544902529118)) (node (node (lf 14429659287) (lf 9150566958536455831630) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025301) (lf 6936768489915630878746) (lf 134702591025301) (lf 134702591025301)) (lf 69825364451359) (lf 3350935)) (node (node (lf 34636831121423) (lf 8559955859918876213260) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150198964) (lf 120957285679140) (lf 138551150198964) (lf 138551150198964)) (lf 1958091) (lf 94568603549726)) (node (node (lf 1368227) (lf 7010456380421731205134) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 120959433162820) (lf 1663051) (lf 1663051)) (lf 974947) (lf 113261375242286))) (node (node (node (lf 2214731791) (lf 139651802185806) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 1044916484390502420) (lf 105015105904783) (lf 105015105904783)) (lf 52232775721031) (lf 3383707)) (node (node (lf 5973155865) (lf 9371927891819419615318) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 990906277566218266) (lf 12013854871) (lf 12013854871)) (lf 1712289) (lf 3359067)) (node (node (lf 88521357615247) (lf 6789122472035066576908) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 7969840213335401267248) (lf 17114325167) (lf 17114325167)) (lf 7315497005) (lf 136350046027806)) (node (node (lf 15637749927) (lf 846754801579950094) (lf 15637749927) (lf 15637749927)) (lf 12249124497688531386436) (lf 8121131109) (lf 9371873826633658515502))))) (node (node (node (node (node (lf 286731) (lf 139649654702126) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 990906276760911886) (lf 15637815465) (lf 15637815465)) (lf 130306155323589) (lf 16712114405)) (node (node (lf 5435957261) (lf 2031736) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 7305604289999667413014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441649815) (lf 3293449)) (node (node (lf 10805780629) (lf 9372081016405773746266) (lf 10805780629) (lf 10805780629)) (node (lf 104465954029718) (lf 1044919782925385754) (lf 104465954029718) (lf 104465954029718)) (lf 107598678076773038304280644) (lf 3539291)) (node (node (lf 87421577519247) (lf 990879888347234316) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 990906279042613296) (lf 13624713411) (lf 13624713411)) (lf 16980484325) (lf 9298077834343338311710))) (node (node (node (lf 1384601) (lf 125356405981236) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 6936669407425293664276) (lf 33538393350181) (lf 33538393350181)) (lf 100949364644900102929465358) (lf 16712114361)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 990888685111476246) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16711884953) (lf 3490077)) (node (node (lf 120409073901723) (lf 137999044821018) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178115550791936065562) (lf 7231970441589584003104) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15973810342) (lf 3375473)) (node (node (lf 11476967587) (lf 7674692288364302270476) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 1044936275599802424) (lf 118211393167559) (lf 118211393167559)) (lf 16175194287) (lf 9371927861033094037534))) (node (node (node (lf 13624369291) (lf 8043708259921224646714) (lf 13624369291) (lf 13624369291)) (node (lf 130304812916909) (lf 990882087907393556) (lf 130304812916909) (lf 130304812916909)) (lf 12396716465226540220488) (lf 1711436586065756220)) (node (node (lf 98966248267922) (lf 8855419052257054507084) (lf 98966248267922) (lf 98966248267922)) (node (lf 33538930286629) (lf 6493974574551758274586) (lf 33538930286629) (lf 33538930286629)) (lf 1126020317460381850) (lf 3178809)) (node (node (lf 4093911053) (lf 990869992742436876) (lf 4093911053) (lf 4093911053)) (node (lf 68723570860077) (lf 990883188492779556) (lf 68723570860077) (lf 68723570860077)) (lf 893003) (lf 3441021)) (node (node (lf 1026919682631049378) (lf 5903624714399380570126) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047159881) (lf 120958896291900) (lf 7047159881) (lf 7047159881)) (lf 132507057856689) (lf 119858310889516))) (node (node (node (lf 113810124972175) (lf 131955086458956) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 8560136008302017871892) (lf 34637770711055) (lf 34637770711055)) (lf 16174948497) (lf 17114718399)) (node (node (lf 963857191877664914) (lf 136353804124246) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9002857885867424759956) (lf 990893083426488346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12913148743045081579550) (lf 3375437)) (node (node (lf 52228882915351) (lf 8559964867118130970636) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705583) (lf 990893084231794726) (lf 69823216705583) (lf 69823216705583)) (lf 1126030764565676202) (lf 95668115193886)) (node (node (lf 3825541159) (lf 7010483402019495477262) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 8560262142076933308496) (lf 13758980291) (lf 13758980291)) (lf 679987) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 113261777895476) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 5903633724897170210836) (lf 3959791659) (lf 3959791659)) (lf 130306960629901) (lf 16443547829)) (node (node (lf 9731956877) (lf 125358687682646) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 8559982887014198624278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 972895731106496662) (lf 3162383)) (node (node (lf 14563942553) (lf 1130507969604599822) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262794264) (lf 6936723457217891975200) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 130307766132901) (lf 3342687)) (node (node (lf 720663361889681550) (lf 738667311011233804) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161633475) (lf 1044956071641022512) (lf 14161633475) (lf 14161633475)) (lf 16980484269) (lf 8855364983772758523934))) (node (node (node (lf 1138699) (lf 8855419039062914973748) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 693635712783958036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 131405666967695) (lf 136904835801273)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 990895282181341206) (lf 3959857203) (lf 3959857203)) (lf 12765696389844703002650) (lf 3277089)) (node (node (lf 981871590588432522) (lf 120958091026480) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399648923) (lf 846764697184600096) (lf 103916399648923) (lf 103916399648923)) (lf 13282196222757233557544) (lf 3482023)) (node (node (lf 1351717) (lf 8560136003903971360780) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 990896384243122236) (lf 13893165251) (lf 13893165251)) (lf 17114718415) (lf 102266124582956))) (node (node (node (lf 9887797121270329483274) (lf 131953878499386) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130303739076749) (lf 990888684977258516) (lf 130303739076749) (lf 130303739076749)) (lf 12396716465226405969936) (lf 16980549821)) (node (node (lf 1252017190694215698) (lf 138552290541646) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 101716973740197) (lf 7674566195271317061658) (lf 101716973740197) (lf 101716973740197)) (lf 16980353229) (lf 3309881)) (node (node (lf 18144022454295) (lf 6789068428839538032652) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389107765) (lf 792723700679311396) (lf 8389107765) (lf 8389107765)) (lf 811051) (lf 3359103)) (node (node (lf 161631296618535) (lf 5682272792713718054926) (lf 161631296618535) (lf 161631296618535)) (node (lf 15638012103) (lf 990910678028714046) (lf 15638012103) (lf 15638012103)) (lf 132506789224625) (lf 9371909854331165917228))) (node (node (node (lf 783713206245908618) (lf 1687630) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015240155307) (lf 990900779605344276) (lf 105015240155307) (lf 105015240155307)) (lf 14698602707) (lf 2089201)) (node (node (lf 3825410071) (lf 136354072559706) (lf 3825410071) (lf 3825410071)) (node (lf 12819308723) (lf 990895282449776666) (lf 12819308723) (lf 12819308723)) (lf 14832836769) (lf 3244369)) (node (node (lf 34636696838159) (lf 6936669403027247153164) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 990896382766727206) (lf 12819325103) (lf 12819325103)) (lf 7584194637) (lf 112160789856286)) (node (node (lf 7046766629) (lf 990882087504740366) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 1044956074325377112) (lf 14698537163) (lf 14698537163)) (lf 2007219) (lf 7896125293534955274286)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 7305586274501646270484) (lf 12550774955) (lf 12550774955)) (lf 8707854109071898132620) (lf 8523800663)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 7010483406417541988374) (lf 62125695672337) (lf 62125695672337)) (lf 1549287205854838808) (lf 3326223)) (node (node (lf 3959676955) (lf 1130488178931875862) (lf 3959676955) (lf 3959676955)) (node (lf 16711622825) (lf 7674638256163890004000) (lf 16711622825) (lf 16711622825)) (lf 1062977070777794724) (lf 3424613)) (node (node (lf 855771350710796430) (lf 7674638245168773726220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840311491) (lf 990896383974686776) (lf 125907840311491) (lf 125907840311491)) (lf 8523751535) (lf 117658348077086))) (node (node (node (lf 9597722763) (lf 117660227125306) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 6789122476433113088020) (lf 97318390292621) (lf 97318390292621)) (lf 936862535504150670) (lf 1007707)) (node (node (lf 14161207443) (lf 8412643151291691417676) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 990899680227917846) (lf 12148170899) (lf 12148170899)) (lf 121510733439179) (lf 3260711)) (node (node (lf 2214813717) (lf 138001326522428) (lf 2214813717) (lf 2214813717)) (node (lf 9224227824150620029098) (lf 990899680899006496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638241449) (lf 3408249)) (node (node (lf 99517413499043) (lf 990900779068473356) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 990899682778054716) (lf 1646665) (lf 1646665)) (lf 62129454063665) (lf 117659287601196))) (node (node (node (lf 112159850864778) (lf 9371909862027747311674) (lf 112159850864778) (lf 112159850864778)) (node (lf 8707655931444491223180) (lf 990893083023835156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14027448521) (lf 139104664395965)) (node (node (lf 1252047977422446610) (lf 9150548944137946316878) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 103916265447573) (lf 8560009910810986151962) (lf 103916265447573) (lf 103916265447573)) (lf 52232909938719) (lf 3506491)) (node (node (lf 18144022421519) (lf 7969660049559096819724) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 990895283120865316) (lf 139100906021037) (lf 139100906021037)) (lf 1941707) (lf 3473791)) (node (node (lf 1384615) (lf 675618015739559950) (lf 1384615) (lf 1384615)) (node (lf 14564335817) (lf 8560226106682844512324) (lf 14564335817) (lf 14564335817)) (lf 958563) (lf 102266258800686))) (node (node (node (lf 927837191354310794) (lf 131955220676686) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015240155279) (lf 972858889681436692) (lf 105015240155279) (lf 105015240155279)) (lf 14698569875) (lf 139654890193136)) (node (node (lf 5972893717) (lf 139654620758136) (lf 5972893717) (lf 5972893717)) (node (lf 12819308695) (lf 855768597904474138) (lf 12819308695) (lf 12819308695)) (lf 1777873) (lf 3227993)) (node (node (lf 86441664369572614550798350) (lf 693631314737446924) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140200551866543) (lf 990893084902883376) (lf 140200551866543) (lf 140200551866543)) (lf 7315693613) (lf 119857371365406)) (node (node (lf 11342766245) (lf 990888684574605326) (lf 11342766245) (lf 11342766245)) (lf 8043708269824413548682) (lf 137455329755314) (lf 7896134300734210031662)))) (node (node (node (node (lf 1188989886728962064) (lf 139650057355316) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11745452171) (lf 8559964871516177481748) (lf 11745452171) (lf 11745452171)) (lf 52232238784583) (lf 13872496543863466164280)) (node (node (lf 14027071633) (lf 138553095848026) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 720658410059857942) (lf 132503030849709) (lf 132503030849709)) (lf 14564384969) (lf 3227927)) (node (node (lf 102815008776339) (lf 137998776385558) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 7969822190140798730272) (lf 34638710399003) (lf 34638710399003)) (lf 16040927399) (lf 3359083)) (node (node (lf 10805829777) (lf 990893082486964236) (lf 10805829777) (lf 10805829777)) (node (lf 125357748953282) (lf 936849883871707192) (lf 125357748953282) (lf 125357748953282)) (lf 8523735087) (lf 139648580960286))) (node (node (node (lf 10403045515) (lf 136351925076026) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 7969714097152671875092) (lf 103915728511141) (lf 103915728511141)) (lf 1071970524325265550) (lf 2056411)) (node (node (lf 1220629) (lf 125358016593996) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 990910675344359446) (lf 12550824099) (lf 12550824099)) (lf 1126020867820241098) (lf 3408175)) (node (node (lf 4093861909) (lf 5903597691702104670220) (lf 4093861909) (lf 4093861909)) (node (lf 1548349) (lf 990910676015448096) (lf 1548349) (lf 1548349)) (lf 16712016073) (lf 3219847)) (node (node (lf 125906229502117) (lf 120955675066380) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 990906279847919676) (lf 5973286981) (lf 5973286981)) (lf 16175194345) (lf 136350985551916))) (node (node (node (lf 43433863667727) (lf 113263388508236) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 7674692292762348781588) (lf 1433647) (lf 1433647)) (lf 14027432137) (lf 14093884496544902529086)) (node (node (lf 10671546515) (lf 9298140911126400680014) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 7674638252865355120666) (lf 103915996881045) (lf 103915996881045)) (lf 69825364418639) (lf 3547567)) (node (node (lf 52229017165839) (lf 5903633720499123699724) (lf 52229017165839) (lf 52229017165839)) (node (lf 138551150198956) (lf 1044956070835716132) (lf 138551150198956) (lf 138551150198956)) (lf 1958059) (lf 7895981169550786134046)) (node (node (lf 1433767) (lf 990876589946519566) (lf 1433767) (lf 1433767)) (node (lf 5302231115) (lf 990906280519008326) (lf 5302231115) (lf 5302231115)) (lf 974931) (lf 1425454))) (node (node (node (lf 3288473615) (lf 1753174) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 5903651740395191353366) (lf 105015105872015) (lf 105015105872015)) (lf 52232775720983) (lf 3178761)) (node (node (lf 10268893333) (lf 9371972927815693402198) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 936833391197290522) (lf 12819161239) (lf 12819161239)) (lf 120960776274080) (lf 3391835)) (node (node (lf 105014166282395) (lf 6936696424625011425292) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 990895283926171696) (lf 17114325151) (lf 17114325151)) (lf 16175177957) (lf 138549069316126)) (node (node (lf 11879653541) (lf 990896381156114446) (lf 11879653541) (lf 11879653541)) (lf 12249124497688531386380) (lf 8121131061) (lf 117659421818926))))) (node (node (node (node (node (lf 548875) (lf 102266661453876) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 990910674807488526) (lf 15637881001) (lf 15637881001)) (lf 114912724033677) (lf 16712114357)) (node (node (lf 3288604689) (lf 2064508) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 7674539171474529533974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 118211661586583) (lf 3326217)) (node (node (lf 12416393365) (lf 792710506875322380) (lf 12416393365) (lf 12416393365)) (node (lf 104465551376534) (lf 6789140497428692369440) (lf 104465551376534) (lf 104465551376534)) (lf 107598678076773038304280612) (lf 3162463)) (node (node (lf 105014032031895) (lf 720652912501719052) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 936845485825196080) (lf 14161584323) (lf 14161584323)) (lf 15906676941) (lf 113260301500446))) (node (node (node (lf 1646745) (lf 131953475846196) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 7674539170375017906196) (lf 26941055082509) (lf 26941055082509)) (lf 114912858300559) (lf 136905641107641)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 792716004097916950) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1117012018962432152) (lf 3490079)) (node (node (lf 120409073868947) (lf 138003474546720) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 7674692299359418548256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15973531814) (lf 3408241)) (node (node (lf 12013838499) (lf 7969840193544191967244) (lf 12013838499) (lf 12013838499)) (node (lf 13893181639) (lf 7231979464182001549372) (lf 13893181639) (lf 13893181639)) (lf 2089199) (lf 95669054717996))) (node (node (node (lf 7453250302387237781643) (lf 9298086856935755857978) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 6936723450620822208532) (lf 130304007577741) (lf 130304007577741)) (lf 12396576851988690042896) (lf 1711436586065690684)) (node (node (lf 12080816274) (lf 9298185946023162839116) (lf 12080816274) (lf 12080816274)) (node (lf 33538930286613) (lf 6789122479731647971354) (lf 33538930286613) (lf 33538930286613)) (lf 14832853197) (lf 3211577)) (node (node (lf 4093812749) (lf 5682263784414951669772) (lf 4093812749) (lf 4093812749)) (node (lf 8389107771) (lf 8560036937906308562980) (lf 8389107771) (lf 8389107771)) (lf 892971) (lf 3473789)) (node (node (lf 1026919682631073957) (lf 6936642382528994508814) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13490512069) (lf 1044956072446328892) (lf 13490512069) (lf 13490512069)) (lf 16175177937) (lf 131952938975276))) (node (node (node (lf 96217938911371) (lf 136353133035596) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 990896381558767636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8855378520966094717072) (lf 140204511707326)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 7010609509406131847194) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12913288357382309134366) (lf 3457357)) (node (node (lf 34636696870927) (lf 5903651734897633214476) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705567) (lf 8560118003799113007142) (lf 69823216705567) (lf 69823216705567)) (lf 1941613) (lf 98966650126366)) (node (node (lf 7046766631) (lf 7674566188674247294990) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 120960238469200) (lf 14698520779) (lf 14698520779)) (lf 111830139851395718072385586) (lf 138550143057966)))) (node (node (node (node (lf 1335435) (lf 1474612) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 6789077440436839301140) (lf 3959808043) (lf 3959808043)) (lf 8707854109071898132676) (lf 1135043461982748852)) (node (node (lf 10805715087) (lf 131955757547606) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 6493974572352735019030) (lf 1450033) (lf 1450033)) (lf 118761685827734) (lf 3244303)) (node (node (lf 14564139161) (lf 138003474399246) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 990883188224344096) (lf 12416622761) (lf 12416622761)) (lf 134705812644005) (lf 3514795)) (node (node (lf 855771900802187414) (lf 6936723446222775697420) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 945866985711370435) (lf 1044931877553291312) (lf 945866985711370435) (lf 945866985711370435)) (lf 15906480301) (lf 9150512888952648220702))) (node (node (node (lf 1006739467) (lf 9298239976024551850036) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 8559982885914686996500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 113813078204559) (lf 1121530463204868280)) (node (node (lf 14161191059) (lf 139654620758136) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 846759199626461206) (lf 1482931) (lf 1482931)) (lf 12765696389844702937114) (lf 3195173)) (node (node (lf 981886983952621714) (lf 138003474677808) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399583387) (lf 8560136014899087638560) (lf 103916399583387) (lf 103916399583387)) (lf 108807751488355205353373736) (lf 3424627)) (node (node (lf 55528894341157) (lf 990896381021896716) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 855787289602146364) (lf 14430036163) (lf 14430036163)) (lf 17114718383) (lf 112161729380396))) (node (node (node (lf 112711552835723) (lf 136351925076026) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 792714904586289172) (lf 130304812884109) (lf 130304812884109)) (lf 114912858317001) (lf 16980484317)) (node (node (lf 10256777031044749778962) (lf 139651802185806) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 101716973740181) (lf 7969714100451206758426) (lf 101716973740181) (lf 101716973740181)) (lf 138553297944780) (lf 3359035)) (node (node (lf 18144022454287) (lf 6936642381429482881036) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107757) (lf 8560081973902582349860) (lf 8389107757) (lf 8389107757)) (lf 614443) (lf 3383707)) (node (node (lf 11342766243) (lf 5903633721598635327502) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 120959030509630) (lf 14027399365) (lf 14027399365)) (lf 16174948529) (lf 9371927868729675431980))) (node (node (node (lf 927828394321764490) (lf 117661569302606) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 97318524510351) (lf 990906277163565076) (lf 97318524510351) (lf 97318524510351)) (lf 14430134467) (lf 2072825)) (node (node (lf 5972893719) (lf 139652607492186) (lf 5972893719) (lf 5972893719)) (node (lf 12416606375) (lf 846761398649716762) (lf 12416606375) (lf 12416606375)) (lf 1810641) (lf 3260753)) (node (node (lf 52228882882575) (lf 7674539165976971395084) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 990906278371524646) (lf 12819325087) (lf 12819325087)) (lf 7584194605) (lf 113260301500446)) (node (node (lf 3825606697) (lf 990883187016384526) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 127558113624158) (lf 13893197963) (lf 13893197963)) (lf 2056403) (lf 8043699246124900122670)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 7969669061156398088212) (lf 11611234443) (lf 11611234443)) (lf 8707854107422429315212) (lf 2039929)) (node (node (lf 11879456909) (lf 125358956118106) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 7674566193072293806102) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12691900403601495359512) (lf 3195157)) (node (node (lf 6107160603) (lf 1130506870629826582) (lf 6107160603) (lf 6107160603)) (node (lf 16711622809) (lf 990888685782564896) (lf 16711622809) (lf 16711622809)) (lf 1099005867796758692) (lf 3457381)) (node (node (lf 1318945) (lf 990888684440387596) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 855785090578890808) (lf 125907840344261) (lf 125907840344261)) (lf 7584211023) (lf 131951999451166))) (node (node (node (lf 10403029131) (lf 119859250413626) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 6936696429023057936404) (lf 103915460059301) (lf 103915460059301)) (lf 8781587041621250719886) (lf 1007675)) (node (node (lf 12013756563) (lf 8855365009061525962828) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 990900779739562006) (lf 1532083) (lf 1532083)) (lf 121510733439131) (lf 3309863)) (node (node (lf 2214813709) (lf 138003474792510) (lf 2214813709) (lf 2214813709)) (node (lf 9224227824150620029082) (lf 990900780410650656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16712081641) (lf 3424633)) (node (node (lf 125905692565667) (lf 990906276626694156) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 882808887366418492) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510992464) (lf 119858310889516))) (node (node (node (lf 112161729912970) (lf 9371927876426256826426) (lf 112161729912970) (lf 112161729912970)) (node (lf 8707709976289488486540) (lf 828743701605318676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16174948559) (lf 9335178535360133824700)) (node (node (lf 118207768879251) (lf 9298122896727891165262) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 990882088310046746) (lf 134702859493557) (lf 134702859493557)) (lf 69825364451407) (lf 3522875)) (node (node (lf 34636831121431) (lf 990873291277369356) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100905971885) (lf 846766896207855652) (lf 139100905971885) (lf 139100905971885)) (lf 1941675) (lf 3506559)) (node (node (lf 11745419427) (lf 5903651735997144842254) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 990910678431367236) (lf 15638077641) (lf 15638077641)) (lf 958547) (lf 102266258800686))) (node (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 120956211937300) (lf 131404458762415) (lf 131404458762415)) (lf 981902380672499858) (lf 3416479)) (node (node (lf 3825475609) (lf 9150566962934502342742) (lf 3825475609) (lf 3825475609)) (node (lf 12416508055) (lf 990899680496353306) (lf 12416508055) (lf 12416508055)) (lf 14564335777) (lf 3277145)) (node (node (lf 86441664369572064459407374) (lf 8559982881516640485388) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866527) (lf 828759094768107568) (lf 140200551866527) (lf 140200551866527)) (lf 8389501005) (lf 125354929586206)) (node (node (lf 11879653543) (lf 990893082621181966) (lf 11879653543) (lf 11879653543)) (lf 1679437) (lf 2007157) (lf 8855364992568851546158)))) (node (node (node (node (lf 1253521) (lf 7896134304032744914996) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 5903651739295679725588) (lf 12550758563) (lf 12550758563)) (lf 44535523106831) (lf 13872496543863466033208)) (node (node (lf 14027202705) (lf 139652607492186) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 8560009908611962896406) (lf 132503030833321) (lf 132503030833321)) (lf 16711885015) (lf 3277079)) (node (node (lf 120407194820755) (lf 1130506870898262042) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665770) (lf 990893083829141536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15637995687) (lf 3457387)) (node (node (lf 88521290481808) (lf 828739303558807564) (lf 88521290481808) (lf 88521290481808)) (node (lf 125358017388738) (lf 990910677626060856) (lf 125358017388738) (lf 125358017388738)) (lf 7449731119) (lf 8043744273325080887326))) (node (node (node (lf 11476787339) (lf 138550948364346) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 990879888884105236) (lf 97318390243469) (lf 97318390243469)) (lf 1712209) (lf 2056379)) (node (node (lf 1243022086067363858) (lf 131955086458956) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12550824083) (lf 120956346155030) (lf 12550824083) (lf 12550824083)) (lf 1126020867820241050) (lf 3457327)) (node (node (lf 4093861901) (lf 6493893502061884063756) (lf 4093861901) (lf 4093861901)) (node (lf 4094124085) (lf 120957017243680) (lf 4094124085) (lf 4094124085)) (lf 16712016041) (lf 3375485)) (node (node (lf 810742502202319010) (lf 1044956069225103372) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047028805) (lf 936852082894962748) (lf 7047028805) (lf 7047028805)) (lf 16175194321) (lf 138550008840236))) (node (node (node (lf 9961448981879765196810) (lf 1671244) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 34637904994343) (lf 7969840197942238478356) (lf 34637904994343) (lf 34637904994343)) (lf 16174948557) (lf 14093884496544902398014)) (node (node (lf 118208171532435) (lf 9371927887421373104206) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 990888685379911706) (lf 134702322458773) (lf 134702322458773)) (lf 52232641437727) (lf 3260741)) (node (node (lf 52231030448159) (lf 6936651388628737638412) (lf 52231030448159) (lf 52231030448159)) (node (lf 138551150149804) (lf 6789194543922755797030) (lf 138551150149804) (lf 138551150149804)) (lf 2056395) (lf 8043555122140730982430)) (node (node (lf 1384489) (lf 693632414249074702) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 990910678565584966) (lf 6107537483) (lf 6107537483)) (lf 974899) (lf 117659421818926))) (node (node (node (lf 5435957263) (lf 1785946) (lf 5435957263) (lf 5435957263)) (node (lf 131404458746023) (lf 6493947550754970746902) (lf 131404458746023) (lf 131404458746023)) (lf 48934106488855) (lf 3211529)) (node (node (lf 10805780631) (lf 9372062999808240975958) (lf 10805780631) (lf 10805780631)) (node (lf 104465954128038) (lf 990910675612794906) (lf 104465954128038) (lf 104465954128038)) (lf 827491) (lf 3440987)) (node (node (lf 88521357582479) (lf 7010483400919983849484) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 846773493277622320) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16980517101) (lf 139648580960286)) (node (node (lf 12416524453) (lf 855762000834707470) (lf 12416524453) (lf 12416524453)) (lf 114912724082829) (lf 8389566565) (lf 119858445107246))))) (node (node (node (node (node (lf 286739) (lf 8855274923874838855732) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 120955809284110) (lf 1400875) (lf 1400875)) (lf 130306155323533) (lf 16980549861)) (node (node (lf 5436088337) (lf 2080894) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 990876590483390486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 118761685926086) (lf 3195149)) (node (node (lf 14563877013) (lf 138003474382860) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 6936714450018637217824) (lf 1515577) (lf 1515577)) (lf 134706081112293) (lf 3244383)) (node (node (lf 105014032031887) (lf 8560009903114404757516) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 990910677089189936) (lf 13624729795) (lf 13624729795)) (lf 15906676909) (lf 7896134291938117009438))) (node (node (node (lf 1646761) (lf 136351522422836) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 7969687075554907602964) (lf 33538393350157) (lf 33538393350157)) (lf 131405666967751) (lf 16712016057)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 990893083158052886) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1794139) (lf 3178785)) (node (node (lf 120409073868939) (lf 138003474595878) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 7969840204539308245024) (lf 105016045559987) (lf 105016045559987)) (lf 1908841) (lf 3441009)) (node (node (lf 11476983971) (lf 990895281510252556) (lf 11476983971) (lf 11476983971)) (node (lf 14430052551) (lf 7674701321951836094524) (lf 14430052551) (lf 14430052551)) (lf 1958095) (lf 95669054717996))) (node (node (node (lf 1155085) (lf 9371873833230728282170) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 990883187419037716) (lf 103915460010125) (lf 103915460010125)) (lf 12396716465226540220432) (lf 14020088513050675347516)) (node (node (lf 12080840853) (lf 117661569302606) (lf 12080840853) (lf 12080840853)) (node (lf 31339638464533) (lf 6936696432321592819738) (lf 31339638464533) (lf 31339638464533)) (lf 16980353243) (lf 3227961)) (node (node (lf 1279055281669750796) (lf 5903624713299868942348) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 4094074925) (lf 6789194542823244169252) (lf 4094074925) (lf 4094074925)) (lf 909387) (lf 3506557)) (node (node (lf 1368103) (lf 990873291411587086) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1044938474623057980) (lf 14027399367) (lf 14027399367)) (lf 16175177905) (lf 138550008840236))) (node (node (node (lf 113810124955787) (lf 138552156323916) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 855765299369590804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1728595) (lf 2089213)) (node (node (lf 1677910037) (lf 125358956118106) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 7674692296060883664922) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832836817) (lf 3457359)) (node (node (lf 52228882915343) (lf 6493947545257412608012) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216607263) (lf 990895283255083046) (lf 69823216607263) (lf 69823216607263)) (lf 7584194661) (lf 102265185058846)) (node (node (lf 3288670245) (lf 990879888481452046) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 1044956073788506192) (lf 13758980235) (lf 13758980235)) (lf 2056437) (lf 139649654702126)))) (node (node (node (node (lf 1597579) (lf 117659824472116) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 6936651393026784149524) (lf 11745468587) (lf 11745468587)) (lf 8117504253868195217548) (lf 8523817079)) (node (node (lf 11879456911) (lf 136353804124246) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 6789122477532624715798) (lf 62125695688749) (lf 62125695688749)) (lf 118211594469526) (lf 3260687)) (node (node (lf 7969822190145161576596) (lf 137998239514638) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 6936768493214165762080) (lf 12416622745) (lf 12416622745)) (lf 1099008067021611204) (lf 3375461)) (node (node (lf 855771900802187406) (lf 990883186882166796) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 990895284463042616) (lf 1613893) (lf 1613893)) (lf 9298240007367613317292) (lf 9298086841542593069086))) (node (node (node (lf 1812045835) (lf 113262180548666) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 6051252713483388846100) (lf 97318390292645) (lf 97318390292645)) (lf 131405532684431) (lf 1024123)) (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 990896381692985366) (lf 12550840499) (lf 12550840499)) (lf 12765696388194831515674) (lf 3309861)) (node (node (lf 981886983952621706) (lf 138003474743352) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276699) (lf 990896382364074016) (lf 105015911276699) (lf 105015911276699)) (lf 16175145189) (lf 3252619)) (node (node (lf 10773132750418941878306) (lf 855760901323079692) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14430101703) (lf 7674728343549600366652) (lf 14430101703) (lf 14430101703)) (lf 16040714415) (lf 113261241024556))) (node (node (node (lf 112711552868493) (lf 138550948364346) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 6936804515414115024916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027448525) (lf 16980484285)) (node (node (lf 1252047977019793426) (lf 8043744299713359953998) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 103915996995749) (lf 990879889286758426) (lf 103915996995749) (lf 103915996995749)) (lf 52232909938767) (lf 3391803)) (node (node (lf 34636831121435) (lf 7010429357724455305228) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399665325) (lf 6936804524210208047140) (lf 103916399665325) (lf 103916399665325)) (lf 109412288176133264657432618) (lf 3408255)) (node (node (lf 11342766243) (lf 6936651389728249266190) (lf 11342766243) (lf 11342766243)) (node (lf 14564270277) (lf 7674737355146901635140) (lf 14564270277) (lf 14564270277)) (lf 8892402629997261095088) (lf 7600869301964008489006))) (node (node (node (lf 927837190414786698) (lf 119860592590926) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015240155303) (lf 936830092662407188) (lf 105015240155303) (lf 105015240155303)) (lf 14430134419) (lf 2072817)) (node (node (lf 2214797333) (lf 138554572243056) (lf 2214797333) (lf 2214797333)) (node (lf 12416606359) (lf 8560136011600552755226) (lf 12416606359) (lf 12416606359)) (lf 14832771233) (lf 3342673)) (node (node (lf 52231030431767) (lf 7969687071156861091852) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325179) (lf 990910676418101286) (lf 17114325179) (lf 17114325179)) (lf 8389501029) (lf 1294366)) (node (node (lf 7046832169) (lf 6936768483318561112078) (lf 7046832169) (lf 7046832169)) (lf 14698504387) (lf 2056371) (lf 8412634127599762243630)))) (node (node (node (node (lf 106663500726410) (lf 136351522422836) (lf 106663500726410) (lf 106663500726410)) (node (lf 11745452195) (lf 990874391325884436) (lf 11745452195) (lf 11745452195)) (lf 8707854109071898083468) (lf 66527500640313)) (node (node (lf 14026940557) (lf 131956025983066) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 7969714098252183502870) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 12691900403601495359512) (lf 3162391)) (node (node (lf 6107389979) (lf 1130507970141470742) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424494424216) (lf 792721501656055840) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1099008066820014244) (lf 3260777)) (node (node (lf 1297054836638023696) (lf 792710506539778060) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112163609419970) (lf 990899682509619256) (lf 112163609419970) (lf 112163609419970)) (lf 7584210991) (lf 136350046027806))) (node (node (node (lf 11476770955) (lf 125356808634426) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 7010483405318030360596) (lf 95119232770189) (lf 95119232770189)) (lf 1071971074416656526) (lf 2072827)) (node (node (lf 14161240211) (lf 9150512914241415659596) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 990906277297782806) (lf 1466531) (lf 1466531)) (lf 121510733373595) (lf 3375405)) (node (node (lf 4093911067) (lf 138001460740158) (lf 4093911067) (lf 4093911067)) (node (lf 9224218816401005428890) (lf 990906277968871456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16175145161) (lf 3449251)) (node (node (lf 125906229436579) (lf 936825694615896076) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 990900782289698876) (lf 5973286983) (lf 5973286983)) (lf 13577312605488510992432) (lf 125355869110316))) (node (node (node (lf 112161729937549) (lf 9298239979323086733370) (lf 112161729937549) (lf 112161729937549)) (node (lf 8707709974640019669132) (lf 7010609506107596963860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027448465) (lf 2089087)) (node (node (lf 10671562903) (lf 9371909873022863589454) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 990883187821690906) (lf 101716973625493) (lf 101716973625493)) (lf 52232909873183) (lf 3309887)) (node (node (lf 52229017165847) (lf 666609716973174796) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916332548268) (lf 855774095462613028) (lf 103916332548268) (lf 103916332548268)) (lf 2056431) (lf 3539327)) (node (node (lf 11745419427) (lf 6936669404126758780942) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 8560262135479863541828) (lf 15638143177) (lf 15638143177)) (lf 958515) (lf 112161863598126))) (node (node (node (lf 1140973581) (lf 138552290541646) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 1044956069761974292) (lf 131403519221903) (lf 131403519221903)) (lf 1761367) (lf 3514795)) (node (node (lf 5972959257) (lf 9298140915524447191126) (lf 5972959257) (lf 5972959257)) (node (lf 12819259543) (lf 990900780007997466) (lf 12819259543) (lf 12819259543)) (lf 1777825) (lf 3293529)) (node (node (lf 88521357615255) (lf 6493974566855176880140) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 8560118009296671146032) (lf 12819226783) (lf 12819226783)) (lf 8389500973) (lf 131951999451166)) (node (node (lf 12416524455) (lf 990895281644470286) (lf 12416524455) (lf 12416524455)) (lf 44535388872717) (lf 8389599349) (lf 9298086850338686091310)))) (node (node (node (node (lf 1384593) (lf 8043708256622689763380) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 6493947549655459119124) (lf 12550758539) (lf 12550758539)) (lf 52232238784527) (lf 16712114409)) (node (node (lf 7674638256168252850316) (lf 131956697071716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 990882088041611286) (lf 132503030833297) (lf 132503030833297)) (lf 14564384921) (lf 3293463)) (node (node (lf 102815008776331) (lf 1130507970409906202) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665754) (lf 828750298675085344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040648871) (lf 3539307)) (node (node (lf 2617548835) (lf 7010609501709550452748) (lf 2617548835) (lf 2617548835)) (node (lf 125358017413317) (lf 120958627856440) (lf 125358017413317) (lf 125358017413317)) (lf 1974511) (lf 8855401012569777553438))) (node (node (node (lf 13624270987) (lf 139650460008506) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 720657310548230164) (lf 130304007577765) (lf 130304007577765)) (lf 62127843434573) (lf 1711436586065756268)) (node (node (lf 98966248267922) (lf 138552156323916) (lf 98966248267922) (lf 98966248267922)) (node (lf 1482805) (lf 1044956069896192022) (lf 1482805) (lf 1482805)) (lf 1126020867820175514) (lf 3244337)) (node (node (lf 2214764557) (lf 6936615359831718608908) (lf 2214764557) (lf 2214764557)) (node (lf 68723570860085) (lf 1044956070567280672) (lf 68723570860085) (lf 68723570860085)) (lf 9150666052578913616040) (lf 3391869)) (node (node (lf 1026915284316102818) (lf 5534689832924518449166) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352521) (lf 990910677894496316) (lf 5973352521) (lf 5973352521)) (lf 16175194289) (lf 139649520484396))) (node (node (node (lf 9961593097067841052682) (lf 117661435084876) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 26941189316623) (lf 990895282047123476) (lf 26941189316623) (lf 26941189316623)) (lf 14027432081) (lf 14093884496544365527102)) (node (node (lf 14429642899) (lf 9372062995410194464846) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 792718203121172506) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 69825364418591) (lf 3260743)) (node (node (lf 17044242358287) (lf 7010438364923710062604) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 990888686185218086) (lf 1564735) (lf 1564735)) (lf 2056363) (lf 9371720695450234617886)) (node (node (lf 2751782949) (lf 6493974567954688507918) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 120959567380550) (lf 6107553867) (lf 6107553867)) (lf 811091) (lf 119858445107246))) (node (node (node (lf 2214731789) (lf 1867876) (lf 2214731789) (lf 2214731789)) (node (lf 131404458745999) (lf 6936669408524805292054) (lf 131404458745999) (lf 131404458745999)) (lf 52232641372183) (lf 3227913)) (node (node (lf 12416393367) (lf 9372081014206750490710) (lf 12416393367) (lf 12416393367)) (node (lf 104465954128022) (lf 120956614590490) (lf 104465954128022) (lf 104465954128022)) (lf 1876069) (lf 3473755)) (node (node (lf 105014166282391) (lf 7674566187574735667212) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 990896383437815856) (lf 4765294659) (lf 4765294659)) (lf 16175177933) (lf 112160789856286)) (node (node (lf 15637749925) (lf 990899679691046926) (lf 15637749925) (lf 15637749925)) (lf 112713566560397) (lf 8389566517) (lf 131953073193006))))))
set_option maxRecDepth 524288 in
private def p23189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc0364d2f84320dac1434d2d89be2352695c573035a08aa694c2b506da32e229ac5a10a6a3392189c31506252d665f68b590a022f6267ec9ad14ca04fc59744a1894233f2693c133027e25c2692c5a107c210da189c3130051348e53a813f137529a65678a9902be279a4d8ca6915ea04e44d84d21862a035c17f46cd8c5e1b3268fcbfb0e1d347610683630b361d2e317874a9a3703c43644d198bfa15bc320c62f0c811ae639586b89a2f2b0c518813912ed34562d084550871190e3178642980b083460242318462158a63ac46909a212aa3a5c64118ea1d2a373c72b0dcd30d6268865892f725ac4bd8139158d25ae099813f12d51b3661a86cc890312042f94d1384da09cc19c4d118b3e148a38ac72b0e291a2e39c868b00bd19fe397867f003533d62248cf50035343e3b083630ecd19f600d867d035d343617483009a1717f42b784fd05ca0b8c0d5833b0a0a190438987370e85342637886978e721a5a67ec4a3005133c60848cfc8e7733c434d46958e761a52683c0f50d91341605180cc88c7118c014472d8c02179639b872d0bc91bce39786f29a071ce43454cf18e5e1aa246dc8db19e223da46dc4d109b6236a343c73b0d0d3406070830099ff042c67ec099005133ee04d80288cfb1ab433e4cf989321a0600d86810de933d667a867e99ef1bcc67ac72f0dd533ce0488028825f17b4679412d825e002c0964cf3893a1222678c4d511a933be105834306411b5619086d5096133b62358389076133ae18282fd0db702bc07f80e28dab1b5436d8702986318d408b8c3099d31b6c36a4ce78aa6154421884f3091933961d785208e971d2c366865b8c62196c2ee831c99c7309c39e4ce18b6e0a341414cdf83b60a1266ec08f00d9327e2ea8c9e99b7080418b4cd987c210325fcc3d100512fde31e8bf7066e2fe415d82bd1955335e340801a97ef18f42b0821d043e2fda363c6a90e5e1b1a365c7090d951be62c986f899ab164c32c471d8e3a153a669c58107d632d2653c63d0be20aec15e8ca709851cfe23880168ceb19d439f4c7b856a321a33cc6330e961d3c33c86750e7a1bec63d85430c8933460888cbe992318cc1ee85751921333e10c8562999b01a421b46f98c66175437c8c9e9997084c63e43738c7a0dcc2d686648df31be432c86790ba21cf431f474d8e9a1be264fc633095a12ac2a38c9e984318f409383f11842332232fc6310cbd332631e821f024e0cda663c3af17e133162cc865e9987168462a45d58c5e1d2c3a786790cea1cf437d85d4980718f460145d5895a12ac2a185d50c7d330610f811f193b0db464e4c7d8c7a0ad463e4cbf8c7a0ad41b68334854b03840c642a3854a007c1514cbd8c7a0dbc3324cbb8c7a048c5fe4cb981c20c1265bc0e1091932d62d0856287d30fb41f480168e37169c1d785248e0319e438d854e8c8f191c2a7873d0e9a1c6a33bc6770e0132ce2ba8cb189aa18c4657863f0e7a19e437c874b182932be26a83df0b3218c42e885d50cb230942544cad8e821bea655c3f1194d32a60218125194f0fbc00b4ca587ce0f8c00b4c25984a1bea651c01302550e2e021838b016e005a650c26f054d327e2ed8658993b18f415a83389937184c26d86588dcb1cac3724c998b6e325e39f87410e4932565fd87229927163462a4c918e9e19d437d874b0cf21cf431f85d50951323e2c98c8d8c62196a645c219050d32262c38c54990f038417f4c8598ea1d2a641c5f1091d31661a98c5899030824147826498e71984639826498ff153c37f872b0e3931f61b68332983b30743304c7b8c6612a42ea86428cb318c432c46e389520fec37c874d0dc531e6086831698ef1be463ac74d0e791af639586bc84d318c4106836304d21984639c6bd0e561d4a638c07300e2002c00e80e28d930c2c00d86c90d031c843404c6f857217cc05982fe85d307cc0d081c085bf0b7c2f582e898db09040284c6b88d612f2634c0ad015617ca633c2af0665319615682fe817f0ab415c80be98c718140634c61820a00a262fc51f0ac531760d081be98b70e1c1f083b098b307d40f9825098af0f141e3840c98ab18f4109856298a7169c1f0856298a307dc0144c4f815202fa626c1ed0611312e0548c49820a02fa623c20f0b1a31161f28562988704240ce4c41879600a261fc0b7018130f605482d7017d30ee02880530b1a094261cc32902511ab639d86ac986f116c0144c358cf21cf43234c338c5e1b3436986790cee1cf438084ab095a17542a1864698630c8c2f184ae985f0f540144c2d814e0312606c63b181930ae2d7843a985304740908016984f1d343664c258cea1d3a611c0e1032530862f884c297eb2fd42614c1f8752005a60ecc090641306e070848898330abc1734c178c760f942604c158c6216641ef86590bb612a2609c63106ca044c1a0820b0641304615a85f28a8b19142a2831c981f18ec2358c0d87d612ea5ffc63b17fd0d262ff857706921902605c63d056a0cca603c631180e19e439e86430ba2175c32e831f18131d3c367c7410d9d301e31886cd0e960c7c2ee865c980b0aac18e4c03856a08641994c018c621be437d86790cea1cf43a7863f0a8219625ffc3eb17fb11ac2614bfb8e9a1d2a5fcc4c10be20cda5fbc4c117eb11c45f9c473002d2fc62d481db0a492fbe00e80230551) (q (ReplayFast.packedGroup 6 0x186a281c5290a05394638887329c9f1c4c2db4e4d86223192725cc950cb1366e2c38d9a9c9332542da40d58022002c06a8df09c8f31a472040b38762316c6e940b1816602c42f94e358066022c02880531c1e01ac1f085af1c6939162d48282882f02340bc819c817b028c05e440f882e154c2074401881610042b14e438576087419b4e4182060302284c0830cf5100e2848403073138fe2aa8561082538f631383168873182c28b4433886610e271dc5a50cc937260118dc89c73032c00381c89c6f15442ac84129c6b16346d54e33814e0302702c5691c0938c615682fc990703846418cb89c5f16a40ed85229c5b154c2b08250880f162c304865487fb0ff420385629c5710a40374e29816a00d419581309c4f02d42f94e258b4e148a711c2ad0be538860d281c085bb07fc0088c6905ba387e28681c09c3b02a406042ef85de17ca70dc2f90be5386601a80529c2f01040954e158572005a709c02d00c13846221868c83971a7c35a81ca9c1f00cc045806c8cb718d470787190da21d4c32d4e0f8bb21784706cc8d1c17302418e4e0987d6130a60fcd351be2121c06e8c1e9c0f07ec0e04e05993218fa701c3e91ba51b860fe81be8013335c00d869d0dc2033c00483a09c0311ac2444dff89a230726fec70b0c3535ce2688d728a8315046464dfb85e234426fcc0a5019537de03d8079162537d608282d3062d37ce018805e888f021c03e89de88871a6c06540198886006422346a18d061c1429644e589ca1b643504df19a6a12226f7c5f1091137b610885629bd71c2c3a84de9833e06ba6f3c33d068e1eaa6f2c6490c0e0e6c2064de3869a37862bb8644982318f46084ddf820e031a6eec5eb066d371e15a8dc69bb70af419b4dd9811a01c26ebc5a71bab07642924dd38b4e158a6e8c0350255373e2cd86609b9b0ad417f4dcb8bee190a6e4c01d054d371e1b5821906713716307865c9b8702dc23a800f025537060ed83049b7f15d43224dbd815e038a6ddc20910ad352e1888d4a9b73183c6d143258e0619dc6748755064936de00e80c0980b166c6024ce58b4e3392300c1ad0c0214122eec3670cb90c961b2865f0cba15242ee83249b6b0d9c6d84db38bba19826d8c59b0cbd352e1568d4a9b5f187c2904dad841e0a1a6d5c20f0ac51f062ba87c09b5306ec1734da7865617ca6d2c3e90ac535363058d4c9b4718fc642865c9b4334dc19b4d9f889e0f846b4c5a71ad13676305850e98670d146198d3c9b3706ec28847c18aee1f026ccc2af0669365e2ea865c9b2b149c2914d93869617fc321485780b61674133482d8ac20952403c807105a0cf442b480786960d144034d918662158a63bcc770959363e23e8bde9b1b0eac00b4d8b82260c7a6c4c2af05c5361e194812c9b0b09242b14d83837636062c385169aff16141cd4d7d86a219526bdc5af0ac535e610983329aef0abc2f94d758cee1d5432e4d738c1e17dc2544d718ade17f431f4d6f807a01ca6b6c21318cd35ae01b80508d4706cc128464787ca191a0a3c7470d46051a6b4c3af0861359e1c283968953300425485430a8e18fc64286589acb302432e4d6397f612a42a386589ac332143204d5f834a06f26aec38107610f5e1eb85209ab70b340614d59995a12a26abc2190515355618382e09aa700ec0354d51807601ca6a7cc6901850a5e34186c1052d35360dd82e09a9718141714d49819e351e34b867a9a8b00ec0364d43815e04a26a0c44f07c210c269fc5750c7d342e1068d0a990317dc2ba8c8118ee18fa689c3eb098e12ea685c3450c8233c6671832099df02440384c8188d20f742544647898a12ea317c62f041a0d143234c7583da1b22639c3df0951316634186c1053130f623584ba987308341924c31811e01c2219c559086530563178d0a8dab18d436a4c058c6231ca371c6330dc51516317854497eb0f74618496b8c762fd2134c59b04d11d0626a8c148e7318f46894737828225aa39ac63518091cbe1008cf08e5718c463a47298c6a33ba390c59719011c7e2c58c588e3b041461e4717806a30e2190c6350641140e27e85028cbb18c432e47118e821c4236ec7210db91ace39086b28e1b1c8438b468f8e421a3a376c7210dd91b7e39086de8d631cbc358469b8e5e1a6a352c70d0d491a8e38686a28e331cac38e47138e561ca2385c7370e691c2639b87128db31b6438546ef8db21bba370c6d90dc11c1638487188daf1c2436b46c18e121b0235ac7090d691abe38486ae8d0b1ce4382454f8e3e153a00dc68500351a0e341801a8cf719ec00d4c1d86c6166c3188117041a307269ec4d906ca046418f85e30c620c842a685dd0a9219843a786fb8e821bec2584cc58c62331218ec63506390c9631a8324863f18d418f43238c6a0c8a31fc62f0c7d191631786448cc318c433044ad8c6612b2258c633096112a631984a8895718cc25544af8c6612ba282c4fd0a0934962288d2498db02546364c9b8b32326a5fec63b17f931ae31d8c6a98cf18f46334c5d83e63172332c6390cc912fe31d84be897b18ec25e43398c7a0ce2261c63b098512ee31d84ba898318ec26043338c7a0cca19ac63d06690cde31e8336869318bc1a446558c6e195269dc06b007a34e601f856292b7256c505813914f534de10f821d0be634d6236846f002d34ce04884251a63) (ReplayFast.packedGroup 6 0x390a6fec5291bfa3a827c2c2050a7d393e2c985671d4214a4727484b9096045c4744ce18b5238bc0ed852719c13e0e2358c1a8dab084c60545db841e16042b1454989b2046432f865d0a92151c2ed86d49f032fc47178f7f87960ec2661c58107d6330a7bec46b0c8d3a2e15a83369c0f16347458e0704a93dee00680110255397614782091cba08b26b0c00d04223b5a231cd611919118623084629b170aac19e8d8a9b4318f46d04d918c7a3642004c3b700113de60f48ee29d03087c7404de58b12379269bc63d1a6d1b8e1ee86e29ecb007470e437f876e0dfa708c15f1c213b860748ee09e6b183c79a4f3d81da3d92773c0811dcd3bbe03e8eee892b0fbc79e42d9820a0b6205ec0ed0179100e04a849487ab0f542014f4786a23d1a70fc1ff1c3d0b2e0fe82ca9bd3077c6f445038ace140a718c3111c61384e03b8e129bef01f46fb44478112111a3e0c5690f8134160738d048e3f084c38f4e0f8116383a775c0331dd53dde0818e1c9d2f0f1474b4ec781163b1a7bac37b1ce1360e3058d829abb0f146ae4f738b5e01a41454f7186de302a6bbc2b31aed3dbe09f8a4e9edb33a43a486428dbb3094330449583f608f41544391840614fa1bfc0ed06fe11f41c886dd0929251608289449ed70e5c794839a9ed3025c02b4f678b1219524a2c9451df93d9623e80a5019d383e0198e0f0b5e01aa7b1c5af1aa5002623e80089ec303b433f4d9d837a36740df4f5f8c06144276dc08f00de3b6c69c4f5d8b42173c7adc553086d3d6624e848c9eaf16042e74f55812a3cda7a9c08f1aa53d462d884649e9f15442ad82509e9b0e0c1cb4f4b812201ba617c203185d3d2602180410ac53c7e04b8f1e9aef0ac400b4cfb8b420f842bf856291f325ac46ec125002d235e07e8cfa8f4318f46bb426d84da023c69d43f987b60fe23c8c8d70f421e4426787a291af237446b84d711f1237626e84d311b93bd6081819c9c233bd40528e108513340c34b805f0002032a140c2890ab60a02133c59704cd3a8e2988e2e8b07160c7514f4798ce18247a2c5550ca93cce799840c9e8703f4071847309753d060da81a89aff35fc2094f3f811a351279ec00f002611c409484c09e7717ac17f431f867a0c7a79cc0931e6f00d40284e7b8be239ea79ac5f71ce93cce2c68051081d3cc60bd84be9e5f335c37ac6f5092d316e2198f1118b61c162d384368a571c142954f2d9c4a0ec2795c07713213ca62c285109e4f08dc2b14f2587fa014a791c3c900513c861e3842907613c7e20280529e3b18840584f1b87ea0e5a713c0b71c4d096666b869d0195093e127855504b13c660858ee89e2f05e471a4eb19d621cee39d81969e0304347804e9d837a3a740e04f158126014a789c09300a13c461c083c5072d3c3e07581f101960c2c365869e9e1b05dc6de4f0b805a01dc02f4f098162038a783c2f70be53c16019808b00a53c0e17585f29e03081418b4eff806a30ea76fc0a91dbd3bf663480c09df70ed420d84449df3030c6318c6885970b2c0e04ef788ae1282625c2d3189500de01b80390ac53a460f98e909deb057c6f94ef3830e354a778c24305453bbe01683f700953bb60808dbc9dd7022c0284ee9812600a2217c4250856158a203c355080d10b61c2839c84ef10b4217856284db09b413b85629dcf08940254ee58d063b8e36583089dc307a41844edf820e030276ec20503fa144276dc03d04da01ba16cc2d90c460c5a617c09d185d3b661dd8cd6806300c402e494585b23aaa39bc737128a04dc4a64ed784a2095c04a80529dab031406082d7020e18b2769c08f054e09cc13882fc835f039c05180ca800f001c0d74ed1811600cc0354ecf81820b8a719c0fb1c653b3630b88a48cfb067c33e4ecb820a3872764c08f04e60a9a62cc5b318b136b61788dac9d673acc0604ec7806601ba762c69d01993b0e00f801d062d3b060128027062d1aa604286a89c93159c7244ebf81fa05fc0ce484d91d6045c4264ebd8206031a75dc0ed08f63ae60668eb79a12124a75ac0a901893ace00580529d6303a40664eaf80c610da756c1ff04a51c1638286829d5704140634ea98e9e1b3c18f4ea7879e0e6a354c67f0d513a960868029040207f41294ea38c0e1952750c5930c1e32326cdc60b1b351a063408492989b1a0c3658c4c9d3f15442aa82869d3b161c2874e9b8202120c74cc3c909493a5e1c0839a8dbb1b7437a4e9587d610da749c4850be51aa635481969d2306840de4e8f857608741994e8d8a2e07fc2874e8b8b1a095a281c5f90a0536be6d785f29d1326a45aa822516f93a1e31185f29d0b02346a94e838246329c73d4e818ac2087439f84ba9cff39e419b4e7d87ca131425f4e7b824639e419c4ca78be2329a73cc561043a087c4b54e3d840a042471e4e778cee1d5464d4e759ac21962739c0fd01c539c62d58664994f130c1f88ca69cdf11ac2434e6d83663952735c3af090d30d63098c349cd307641804e678b0e095230cc5290c3139961b78e3a9cc7076400b4e6187d610c2728ce510a09397e0918cbe9cbb1c0435b4e5b9bd6323272cc5310c59395e31c8e229c93164c30785291c92323266cc44f19b135563a987510e2a1c2c282861b03563552727ce4f0ea539561578c1905c2041406047118e221c926fecdfd0ea1394e29485051ca2))) (q (ReplayFast.packedGroup 6 0x166426d8660a1cb083c142423f8b52148a117c22f047e158a6ddc28f1b750e4e2c28ca50726005a733c2131ccd438e02d84e113f90e4e1c9840ca1c30d1c116c209051e08b27e7c60b1f9d437e2d78daaa1bb32146b8463f8ad218fa72ac2af05ce02a472a50db87520e32851c3e50992431485150d9802204a286bcc85193543562b48d0aa17b083485e50d38c1e3352868c72b186b309461a50cf8b2630d2866cf490261403e1a0820b0ada403a865c35f1d4143266048ea09e2b00d478a448b9a6a122a863c3671919428e2c490a2a18b17a425d4e0d86c6166c1068e0c9acb0d9460984df1ac9430e2358c10a1833d240944ea982260d947548c8c85831414160861aa17f33342b08286a17b16741ed8700a0970f7c82550bb8ab6095285cc58104a542de2f88e1507de130a2a0c5410c7d3e6e7cb8f9b097542d62cc84e10cb142ce2c08254a1631d1c6c94cf199e2190a857c20d064531360f68c4ca15b0f9461e4f6d8b0e070219fc33f1ed9385615b8e14a1573f5c21684c2898301547678039098142a60918c6aa14f04cc52e4fa38b320f6c32d40fb81f63e8a611c37718450c9608c84d9064a12aa852c1231f59428e2648654a143168422885cea13f166c646509d86ee3ea284dc6071821426633a8642a12f0ddc6324f6d9eda1cd2667c5a3199d176e2d185daa12b3b1c0c550658d9e4192835d06b0671424e19685629ecf11447b350918a5e173a847c37b0cc942361a986d4a117351c066508985c2251417350879e92407a4b2c14512c936ae2c58daaa10b0f3c1cf4fcf9f9e10e2841c08d1a7542061bd8e3aa0ff33740ea8ca8a0fb0684129507b88ba15fc262907987ca104a05cc0df08de02e283bc03700a941d64d3822516a5116e209845b082941ce6139064a0e30db4741506f87863cba836c1231cf941ae109835ca01f403c1915069898a406a159c2b1056514862d38520a0cf35dc2f950658a96178418e5063893a3802830cb2b20bf13c45e1505d8c0a0c44316505b8bd218b282cc3c10cfd415e09c8982a0ab142c2c7505382463272828c3bb1e5d3f762278fdca09f17ac316504d82be281a825c59d0e3141262b082528d670724359869ca08f048c7f8504583420c02821c36f1ad9144e2c38512a083410427884ed167141065f284f916793fc615a8ff09f770dbc7dd4f7184263dc281fc1b5073540f663480c4a0770fac25f43f9887e0fe281cce27025140de1f58ccca06b0ddc6e0503386ee321a818c0e1031540be23585f2a05b00541c98516a05716bc1f58562a05300d409850278736103a812c1db05f93eae0ed8300964738bc7d58bf094b32c8c09f8a58a04705ec0ce502187ca105420680971e6e39f280fce270261407601280230a7d406e73e8f971851406621f85b48e231c442da501382662b8a6cacae31d6a294a3d1c1170f45099635e871304ca16dc0e38d949d373a6c2194ff5860e0bf22d6c2b10b593e4e2d285228b5b08447c9451187c23fd21bcc5ad06f2199221cc4392026144280bc00f002604a280ac3852025116e22d839a9b37360c6cd901387a20e5a462c56b0ace2312808c44f07c2104a6d4c60b1b51403e2f08718a01b2e641fb899aa0173b0c621422d809215e411642a180460074150500994be269c09f8b28a00f2c5c5618163151940164f08a9102da2caa801c145165140064f38a9902da2cf27ffcfff155a056c4e74fff82ae054c4fc4ffd941628fc0b689c29ff704ec5624ff984260abc1a783369adb0d3c6b64ff787be12c27fac44f086d3fce73c8ca7066d3fc61b783390ab632f2204ca4b15ba04e44ca43ff87fe10242b14fef95c62c7409a899a9fdb37247de4e538ace394a7f5c141028625627f4c3dd095d3f9e01b80529fcb05040a1894a9fc73df40954fe19dae00d412b4fdf86a6332a7eec3e119993f6e04a80569fb315442ac840c9faf0e0c1ce4fd58b1233627a2cf45066d3f4e2cb85b69fa327dc594815315553f3e0db801698070dac6014fc99f922c3a651c00f19453f361b88fa69f972b0c09e89769f93264409a8ad88037006c37784449f8f0084012819c9f8b2c54525813315b914ae1e0852a9f87294c571813913353f061d6801687af129474c83d69f7f04040714fbd81320672722c1db1c8924060218035082523f648088df099e23f239fc63d067217cc71381270e7d33761418cdd05153eee605855b0cc93ee665284129f6f008c0fb80c105c93ed604782a89d1b39e465383388a2f145c74681bc9f670ad46e3846b024e11c467581d5002d3ec63078faf8c26238a208ce97082133362d78ccc9f5b08641b883389ecf0f842bf8d251dd6104a2a7c3dd0a9e1c6467486ff17e9356661a846909a235643a74ecf806a015260cc4cb1ecd1b861578ecf0152306437082e29d9f0abc72a81bf004607f47674fab840a0f2c29f46a384221a8a7d4c1db1c5e0bf429383070c353e9e10c8c669f4b018c2194e7f824639fa7d1c0a701c53e8610b81d5035132ae1f284be856717c41598cab09853e7e1d584309f3b12f425f84731f370fc400b4f9983b206a27cbc47107de12ea7cac3e5192531de1ee8c771ae13e4e0d981a89f2303841d78d69091e375c7c7c46f07d131162bf8c44986f117c61b4c9f89b2045464f4f8d8b4210da7c5c5811f13084c1284f879ef6) (q (ReplayFast.packedGroup 6 0x148a0f9c1f31f6d046608c9121227215bc1d484fd0bea20c4134887d18ee16743ed42698232448489c856f04d2182c30285e90c8e19ac42e8881223610fc2ca85b5217e1c9208cd121227215bc13485f50bd2046452c887d10d63824738811106be342c1bc87da82330464134886b1eea1dba08cc1491646313426987d5023221ac89c8269204a448430585e70b5639c41af8c810e5231dc3d384110fd131de1bc82688fab2c8c1d4826906f21f52626cb2304d231341bc87f0989b21ec66387da9647448489c856f0bea29641b081191a1529661d4883088230f8422785110b1a10c471a84108e530d0c3948ce31a311f1e27e8a590e461b1a1d4c3a904d218be33588808c130cc473c453f8f8e3fe21d4c609110a14fc812912104d217d41d490430f6114fe29f87da8b3b16741ef862e8d8f1654363426984d2221a52cc635217926862cf856291970ca46e6440d87ca131420647c79b2235b23a1c1791e7d0ea62948597051e381216aca59134109a616a87db04d2409489c860f22421dbc86e83a884d309a489c82d5204a44843ed90711062183c2cd90dd06c63232134c87d0e8609a42f484d509a221ec07090eb10d51d0e134887d086b13643b743a98b36431a16ac609110a096c13482d510fa135426c84d107521dba16ac2d504d210d43b784df09c221ec2a0d0f910d510d6812860f0bea15043e342d5a04a183c89082d5106210d41a28d190e861c2c3e3443585aa10d441842d586be0b52363c52920310c6e2d0843084d344848128269063644e430786c70b32166c4358fdd0fb5213e1f0911e87531f6c43583a910f520060658ee30d3d1f1e2fa85eb21391cc63a68d628637182418d88848e33124460d431b86364094890856f04d21c6409187311e6a0cec65f47318b32166c4004719863644842fa88310e320d143e3471984d2409430785f50bd617a41bb8fa903b63704591873119721c645fd887b193621aa18dd025224215bc134860f0bea213c42e883110fa32cc63b8c8110d6368c18d887b07521f1a427d02504d2183c42e887d06da324416a86590b361f6a400c5eb0bd242940918e090fb11b1e86e86588bbb17a424343098d8e0c222b8c3eb21cd09a6812860f224209a42ee857104d20d142ee47c78ade34743ed45dda26e20c22b8cd190e7a2fec32e843586ca1dba134d1370c121e6442782690c1240941b287c70c1e19743a786cf182509a63048799226e213c1b290250c1e448415f85f504d223bc6f58e4f1bfa392407c83bf189909a63049121204a1e6489b884f0b0244f440082690c1e17743a8870b1a22149c30786570bea17ac1be8ff50c3509a630785dd0ea608341b281c704d2301402c805b051a167c46584550b9e147421a83d907c215c289ec1db041e18248129137109e0a6c2f385db0b4616043cc83650c1e17d42f5828500b234cc2e78dc50a4e1d443aa870b0d4a186c18383010192044c0ba51378c122214812860f224244f46b8873d17f619642cd9136a27f164c2cd87fea27b409430791210bea15bc6d1835f06ce0b543ed4deb8c1e434c6f58618a2772f340ac8a06a273182444251378a7e1d8a89acc850cbd44ce1b08320a26304b470c821304a944be04a8e18a25b0ebc8758d691bae037c1f4512b89aa1e32825c20d209544a67198a3ea24f084c1a78c7ca24b1d4c6da4db38bd2123a38cc3eb1c12060c873431d8c6216641ed87190da21d4c6d9831ca247164c32f50258c0a220a591c60b0c0a0ddc59190249b1b169c0ec84370862019c6c651218c1621fa29fc36b05ab300c16a902487970f2c0ff853e9b230cc46c88fe1036632a2812c5eb2049447e2bf8ccea23b0234035472b8b32135432c46dd89a21b74395510f87be443a3fcc5950b2e1fe2626c0891899446e440887f0a52220a88cc5ab0861350e01d8d42a22f164c26f86130cb144560549113807604a2888c4e11989443e2cc8d58a21b164c6ac4c2b87d630aa371c57900921b8a66ac61319a942fe33a8d70a057183c32c4c83842e40aa1d4c0e10b5e01a41bb8c23032242fc1d481d503a2320c6f88cb7091201041d185f1050e1cbc17f4c83821600a41e483d308650ea61bb8c8319723dcc1d4821b1c2942fe03485af0136026485f510b9e2232da884c3a3086538e600680110261344e2358d128cfb077c33e46b18d361ac471c5107805a0172882c2411ea9440e2f98e27096a04c2880c23b1d21313e0818c4ea1ff15fc22e85ce88a30f84228840ca1fb0154767821f066d35ee10c8d7aa1f711a42678c728a930d942a44ccf8c7a333a801c13f200540b62c2902ca05718ec81550e788aa3e32399c57b0e6540be30990e69f3318ec8174dab8c6e36aa462c5691189355615b8f988c0315cc30042cb834a0b2a691c5f91aa91bf600f853e8bcb348c59e454b8dfa1c0c2f28ce90a960c8a87bc02521ed43e623583eb181e39ac2738d68985701a461550f7803a1192848c063013d15c62b888be988f18ec2d48c468e67167c84845418e661cc433a8bfb0a8136962d08da49d7303b475c50f58282285a18fc117063d15c627e857121e510562ac8414a1e718d42cd820d0e3118662fc8618a1bf18dc86f4d3d822e226a2a4cd3d1812152247bc4df11ed43c618c8358a1df168c14250ed841e0d5a875c3af091d43a626d8888a1cf) (ReplayFast.packedGroup 6 0x38ec8478cbd06be1b34875914709a61d843b38669041a1de42fb8cf0a29303e47724cf1822e33c28a3ce3b10f644b638d83af07a611bc0ec82fb091a0fa42798d68a1d7199c44246cd8b4a423c36690eb09ae199c43b50eb8cce1dea366ce3b06be169465e908f06f243ac896876d0ec219a433587790eee17dc2b483450d9944b626b886aa1d720bc26b87669d5f0ea470a445988b23aba29cc1d30a7234421e9cce50e3607e40ec83af0b4e44b424390eb01be04041f483d308753f4e1478fd2a28b2cd409b8bb69b6f015402b800b1b6d450e01a8128879b0f342324ce399c61ca280dc199033600a23a5c3450e9537b62c6863b07ca13146f6901aa28303b40798a16a27b18f431d812c88fb03b423e46dd8b361b7289cc99517060fdc5c0513784aa08541098128a2670ca41ac43f380860fca890d1350e51441e07580ca828f0d2c0a34e5d8b2e3972363c5670d8d1b7630986dc83e704640f948dd80822372880c5ed16d535ee31e8d7a8fa70d9c3e947258ab21c9286dc09121b51cb61b5872c9fab132c7ea47f98b261fe215cc077220d02e615c80b89b1304646c442e182320b82173c11905cd0b8e08c82e28c1b04643064e8582f23a1270fc1191c3d348e08c8d22a01f18d480746e182321b8272ec56d1cb9438e0f38ee4a04313148104c158232305272ac1191ca9394e1b390e2867f17fc19f4d658c263592305c5f91ca510e63058438988b18ec622400981da00221fcc56b07f13b1616d9100800b05b407380a308fe0014762511f869a0d2c3d450f9982240e2678c34519e141fe1a88c029a3f049c2ac83eb20fd1d2e089874a8a07434c68f8502a0af260c59b83f7166535761a885828793191c73e83e51efa357467683c70792315c20784fb0b1a3ce26a0c44f1a8210cc7078e3691bb087446e46df849208d413b468f87620fa482b42e582320b921d0ce151971001634786df00be00141d050e78a02208a6adc1051ab51a0e0418682a1bb01dc33d50db885201b238bc0af030a1c5a6abc0690b5e0dc46ab48eb8bee23aa413c5f70bfe209a3cec4db09c21e72825c6231c4d2dae083904a93db098412f8b6a84bb27cc4f6825d13f508ae2b68209051e08aa863c00f002604c2715c0911c5542fe07680eb17393f8e2f890db002d1d2601a8fe31c311b4e07680cc8a871b4c67486770e9212bc2a186448347162c12782550346070282bc3b11e5a146421b42578aa2156c12b4f7388d212ba730c13f0266259a3e3c5670f8d395e15a83048d6f046472b454f8c66153a2b9c5730d6d39162d084551cc138361558e0c9a3b12dc09845d186c6083468e434386861742695c5930b6d331e10c836b1c892d2e2c985691ce92b361ee8d588e5b08646e382b5198e076c7b98cea89fb13f43964227844e2d2a4c0ca3b130204e45664b058ad21912528c16702be2a6a4e6c9e902c62732164cb0505922c62511ca3d20ae2b3a4a6c94d146a04d4511470181ea294235bc4fd0e021adc69550bd83b60c0a852c119055a3e6284ec36b0251422604890889f5b046c15e8faca1130f1c2148464a0e716cc1e08296a0d71f9c3e9c3650fa5412e6ef904382323bf27fac6370c7a0d6267bc2331ad51ace35980ca811f023c7fa4bf9840a2fe2222c3bf088a33dc249447d88fa1a02815c0a51d7140961028c60a047026c0ce501988f221b2786c0fd1e193fde01280c086130c240cb4ff584e63bca7e0c0931f6f04248114fa9811a310a7cec1831aa53d6e1238eea992f16dc64b87288e731ce41ad4f3f8046067277ac08d1de91e8e08987a298f731ec4544eab85a63aaa697c83f068a22ba694c28506f933ce07e819c98f71f9c14787be8c4b168c697448b99821894694836d18f607dc0ec848b1a6a1e8418b448b86da31ec69480e1021a3cfc08f811b09150f4e1e98cf29e7f0db463d8105021a34a415a80e1067202e410f848a9e632c2458a82251305122e0ec8fc109153b8e3ef828f0f693b2e1ae8c7c9ce341ac19a4e6d8aa23d6a312c36d18f6038473685e90c4939b615a8d291a6e304464e846d08de047c7314e498b0e14c47af46258c4a1222705ce150be535ce2348d72883b2f94503841d17bd381622784329bfb16648154dab8b52076c3928daa9bbb3e5c6148f9c9b53161c0da8d6091a336a445488d11bfa37723d0c1190f4137f627090f910e537766ee87769bd7180c60848d19bba36a4454888d09be1dda3cfc79f09be136c3c5479f8f3e13844684ddd90723a0c1b688389bb7163466c4dc1856e17ca6d4ce651071368e31d81190be611c473680169b23014c02b8581006d35d62c58654863f0aac18f4d63867a15220dbc1b3036d35361a1820b06c634762cd85d09a17114c27d4c918b160d4c1098ddd0ca932062bb834d0c8131de6aa850d0a45313617e818506012c8e09f899e94b305344fe47d588d23fda330c61309be19823d3c1190c760fc483343ed87da019c21d46cd8c6a19043a2873d20e6412a191c6cd06451d2e10691328ba31d2c2e885d71c15174664685d10e951ca62b486408e4b149429183871efd18160ff81be828f051c1a444a988d2134430984a88bcf031475a8dda8b3b0d3c7fc82af1b523b2c6a6453f9aea12b2208c34f0a7d0f2e1f284c91e610ea60c6803b032109a608c9088836f06dc62e85250796)))) (q (q (ReplayFast.packedGroup 6 0x9047ed426392ca288a12ec9ed04ba098c5bf518f94da26d409c8af89abf2bfc0a58abc859f0b3c6af517f875638528bcc129016e303255ccf7b02560fa455c50fd8a3a0c024bbc35d066d25264bb90fd1292050c5244977961e25dc0a28a30a2ef3e5c65150fd827e05044c8497f92fe2cda6bfc40f001e0f9c6bf4e6186b61cda53bc2af21f926ae8bb89ab134e04d457549ab826e45e24c3ca77027e26f216fc2df162925d64d5898692b325644ba8a2c9ca345fc7308135129125d609f897492db04cc09f896c949739444e342df932a04fc52541bf85c606fc16f4b5f86520d6a131c26316bd463615682e2a3173a446af82fca31308444b5518782762b3a8c2ca9d1682058c56951839c5a10da8c0c24b05bd349e1948e3a95f7009c57d44a5804200742524afb80461292534c9d314d22a1a56fca8b15f6090a53ec3cf070a3daa4bfca6d02662be2121ca7d02ae052c56f4231848608c24b2cd27145204d44aa494d98aa421a4a3ca39028a25fa39bc737129a251c4b28a1ca2ff398450f496992d204fc5104feb8ece0d143bd49ab9fd626ac09f8a62a2fb05040a1895092b304cc09a8958a2f70bc41725179828625c28bbcb29130604f4567517592c204fc50b5173849208d40d08e02965f2a645978161159d27b64f6825ca2e30cf41a5883ca2df00d487c4f33809a013c79951679c4e0ca486650bb846609142b1508f9e66014a573ca5b02662b9a824d08f01c5402635b8ec2905b154c41650038aa242ea506d003141a28f2801d009028605044aa4a0da006260a4c3cb2d148205144c340e7941a039a793ca41130e04e45694d85846a3612770c13912fd3aee2c684129ca304fc4a14e13855a0b9230cc5670bf2394430c4ba19dc21eea5adc5b31789092e1258f26945f154c82448a18ad2159c45042c9859228bc51982c314692c0e11d82a2927b24f458140e781ce282c0758a3296230fa4218493d810a24f2581c93d011202044bf4a8d96222c5c0b78a8c95831d84147875895172a2c0a5815115812a2e545815716052a560b18a9495f716cc5424ab9807610da4f2c9e503d207c45ad450195662afc2808a9e950b2a140a581511571272e0ad89ca950b2bec0ab8a84888f02142234aa59742111a53eca7d02a22a926fbc14b02aa055c5794a0d81de28325d0c0891d752d360f481f116992a3e86e8d031c2527965a881eb1741277e0fa802885930b2416282c7160d0dfe280837e8e03459438040e781e203bc0738a8e928307ec10082de927b24f403f8087132524f64bb8083162501de49e89df00ee25da03cc0791282020c03e893a928325fc03b89e480f301fc04380791281283607a80e9141927c60458028888f37dc22389f0a0b311ec8b3493d80fe01e449e4c978ad217dc64b4f1da0e61eb2770c28f0fc52a5e0778a969d7701ec4f24e73878a00a25cdc0a502c63aea5bbc07b010224ea50cc15b02a6286254bc0f301ce2a5a50ac0e901ee28525bacf1d01c511462bf845096e7161c287c6030a1d2d962f782fe96c317b407e810b09112d766288cb88d8b1b145b981e716a11b160f481ed1691079636281e503de07845b241e58d8a2d740f28b768d8b078c0f881ed16c109be2e4826f1b911b0e0bf8e728d5b07c482c400783d23b8436186c50d2e1ab400380ca94a30ad469b497b96ea2e6c2d98ba28e6f25340a18736928f04ec09e8946929b25ec4a6400384be000a4e9c9cd14a2052c0a889d2939b45bc52889cca2df275453d816d15a100161db8004a2db06046ec4e1181da38422e1c5c30b160aa2002c4210009388e08c8e229a9b3294649434388d2134c255420b84160d0a2bbc5771a9945ae0548dd0800b01dc002516983f608ec1545167878607c430b8f2ea2cb03cc07b80f9146519ee3b8877d09a21dca144c2890cf5458e0588e729afb04646be4a51829a29428b0c6bd1b751b8e21f86e29b17362c6048660a2bf2cbc532813315e129a60648a690296054c4ed47698f461da21f6c3ed002d3a267d2802896470ea40984a3793762bfc09c8a749317064c0c6808d005125f60fc8028845305140a18a3e844f115c229802884473a2411382230452265a113c2271315253e4a7897d1642051451b494f964605044a74a619352298409f8b2aa2bb08a48adc5010f6d456623d8d088a9f0d042a75157822e4342539c0f101f229ca2bcca8902a627722a7c20b0af2153a13cc2791a66158a7a2c119055e0d447a24e0d867a38328aac74f09a211a41ef86fa96472c8c52b42b19c6231748a741bf856206fa8a9c20d06c60c823d3c3ef0f4d45461348119004607f477e82e2a29f0ab418882e499bb0af408d83348c3702a409542e18bf21c2438585050c3606ac18382e0929f28dc0a1894e8e5b05144bc428b8b5208641b581db1b8e1cb466e803b051545360ff820505c91cc6398873ca06b076c81a4f4184223d028a5c38507353cf604b82371e4b00dc7924d479e7a0edc6a34d0981da125c68486d28d8f3254363514782fa1232886c3dd221941ce431828f0fad347e10c8dc706d6347a807c6030be53d7e674900e8d67161c7af46b1855a0b8202ec1ef20e5000e0f086b10d1a017400080030d6540d62d38525075601a41bb828b0436085c70a801701b640d26e7c3631b9d43ae7ea8cf19d2e3502366c3790b4a) (q (ReplayFast.packedGroup 6 0x118c3a785d70d9e19d42a24ab583b638c2494c1bb1c911cd6309811709a2365a2ffc34510d6326c3a786750bfe1ca639488808bff17fc406470b899e1f5231ac56b1f4517ee2348117099e18d43ea44fd867a1cd2160c70b0bf6159c29482c109f919063198651125231fa2f1c47b08f22ad22a6c469099e42c463943238c821cf43a68117095a12ac2a685e3064532d61f58cb5042a46228bfc3631309436e15a8e70a16319dc8584c7f87be31fc87d50c98e9e32b4258811119393d8e1a88cca9cb314a43004dcf8bfe12a26c6c21320a518d615585fb0a9718d42a547d5822e1f52604c0db1b192e561b190c922a52cb61d2852095df184c5ca4ad39c4a14840ec83ab185125e63018e589297252c4bc4a4186b21cda516ca2d026e04ec5204a2d945a05045694a6395de298c5964be78b4e17cc8bf843093db2cdc4f68af88e6b0d8c6e787349747098c3288736958b0d4c6ba495792ae40ba537c4c9195525e6519897902722b124dbc9b714de04fc59c4a618bca1944114c22914c1261684f89579812454a114c229130a05044ab421d843a0aec0d44b8d83a638925bec55716d3157421b4ac78c76154c2ac83e51fcd2a6e563816315212a2654d8a89166129ee8e98ac902de29ea5a3ca15152e28ea10fcb050f29011610f804495e707f40de4ab197462d1c5c64a9b95122a6a52cc4311ec610ca508c3c3077e2f9a4fcc0ed01e628424eed0db001e3c820accb7d13f2097c5b4414f82b2053c52c415995e605644ee4a89956237dc544815d1501474e0b181691525474631180ff1e112ac60a7814b1561462631d83eb231232d24feca191391054e4fe8ab102a62cc2691c5291a453da679d8d7497f3025c5fc8f68a14342ec7754bf99ad60ff254dcad102c22a6a228c45117f242824a6d0031299473e59e814114e947362c49078a397187c2f951c9812e386237ec0210df939a670a8e68904717f42ff8822a38f183471351c583ae0a126dcc5f71b71470e2c98c35096147060918bf6a37f21748868880a37b164c86847a99bce0d043d4519981f63ffa88fc5751e691ef688f87bd068e20623d5d1990f560d3441e51bb8422005a8dcd04f20ba3432177c2ef0c59334e31d8cd29ceb06cc1344b958bfa39d25abca67172a0b1c5ab51ad8b7a46b265ac581196900e677580551ed200e421b4907924a04d44834a4d949a04fc4cb51b7a2ea2a628daca4b13cd46ce4c78a47027e2c324d6ca6515e204e44d6497392e628fc4c2813915a12d160f781e703c22d124b9c973145604d44ab4973827e04cc4b951b1882616f42b14e57856a395c17f51af821a336a72bc10d1d863b046288e56a09b2af48268afea35b17142b14b2f965e46b40aa814b15e146b6543814f155d2e8e0f781ed174546ae8d58b150102260a8d5c08500fe26528d4c29d053e00a2757ceaf05fd469e1b2883ca34b15d4231519d8aea1742850c57f21411d0665786430e7a1d345fd87409b9f30246e750d9801a43621f1c3e3082541ae8528358a04f15a42e843e387c6409a64cc56919322c1237cc5690df109ae13582750ac54006800906b157a054c50349d382ce278a4e6c48b06ad272e26183f1216d15e64e989cd0af2055c4e551979dd63cdc0c94b4783d607c40f282e9168d37460578dd0a243385417f4a95a33a2c5c2d98a94a00b164c8904fff9ffe4012650c1f519411c06077870093a704444e945c38406170a68ec0431a3911662d084589fa715b47e943c9898a0f226adc0ab1ab51e7626a879c9e0302d48cb462b8c563c0250ac0ef1429468e24e8e6e84cb165c1324fb386d63eca02ec08900b9466e49c892502a2248289dc9112336249241fc83f200205740ab8aaea0d7055c0ad89d0907f44ec59e47d3a0d61f4c1b0883e91eb00dc47a51a19dd608e4217501f94d62bdc09c89b29ca3463c20f8c3a9b4f017c00080cc97b318dc1a9901e969b18f46d348fd83ca3a445a648f59ca20142388c7110a0923665f289bb07ee2f62469c8fd11b2135426888d291b3236426d88f4992b323c64a8d2aa33f401c49c8e349bb73c146ed8eea936b26d42d989bc962f2d0458b85b3167146765618ad30b662b2a5c2d19d010e02145c2519d962e022459c519b826624825c0c09f1701461e5e18aff026e2cf28c2d185230e28f409b8a28a30f46140a09186a30b297c594813315d529e65268a790b6629ba5decb7d178e16cc5de515d95fe29d40998b3ca00f26ec57f813516793b86498813712413ab68a18a0c9c972cdc536813f136916e672585b89abf159c2b687b6837f06fc0e24c3b938e250c09c89da97b700340d38c3a845708ac6af815102ae2a1a115cacf1532058c59e41ab835608aa5bbc0911aa510862108bda96932e2c5a48994967f0d6c1ac824705c9261e4c38b3e95172a2c8c2496d896a1ada4b4c1871aa101de5bb807688431084501494b92d204d4099894a92a32544512896d15952546756896d026a2542756cee11471090e121900697033ab40144b4996f62d248ae8b80a3330d041a287bca32f00d41958128a32b1d843b3877b067e1d92728c58d0472158a68bce511a2d2dde0428b76954b163412a44158aa21052223c4471549464e03d8002a32308f4289427384e630c2580c0570e6d298e09b813314c5288e5808135137927b609a89b492cb) (ReplayFast.packedGroup 6 0x19c419e83898e7a2fec64d8888867b2c146df88c28643363443741b78b520a1a086c10d10610486041801a821b08347ba8887021a19bc086820d036e048419e83210712162426590111dd6169c2884389822e223442f87b30b26082e1ee854f0682082a190c1210642220219ec12110f6183c26891bf1fba132c20387db09fa20320dbc10d041a04840db88a511c60c862c99156836f19b40864121824206dc33788e8836f131c606903b1f2e17a4088866f11e223846ee86130a7a45fc3ff80690b5e30ac81b8c83078e115c1eb81d70b863cb2090c32110fa19b42d884c707d6303481d8f97080e17c40908389067a16bc2a281b71f410cf6336833c87130d043d843218cda21f42638c0d20760e242f48fdd06420cf21c4c66d098e0fac606903b0bd23ad4190833d0b5e333486f803909f20d5c506433d87b2221a190c33b1aea1ea2106c831021a199c086833d0c6e0c8410643638a52186219ec363045a21ec40683890cda0cf4309886b10fa17ec441436386c60e2433688e5105223cc47688cd067a12821c4c20d098e3e5c7c04363841a0d8c1c484af10f514ee869888e895f19b426d887d0e1619dc3aa83eda1a6220a1c4c20d06c6164c463915710dd0d8e263886b1b560d5c3d4887b09b62f0a190cbf11f020e24711420d841a0c763378880845b19bc454420d8ff208b4106831d0fce1fe429d431d863a0c8419d833d1832046440d4321899619b425788ac863b19b47d8887d063a0cec19e832118310c7608b8b9511a63072106c22d0cda083440187f9063a1fc43fe87fb07b63562106c887041a21742b583631f6221ac64783db087e0d8c3a9874f0dca43cc36783fb0bc204f461c431d8fda455c3f5420d86c608341f6887b0c26136c81788c90e9e15ac832831c87db1f0c436422d910e1fe411690a30cda39f419d83d98fb604441b18b951f5e2612116c4c70cda0f6411687da87b3131c19e83ed06430464406422d8aee101c1168111097e0f64190856d0ad61eb22bbc363041a21ac441860f1c1a18d4404422da2a61b4435c85770e521ecc116885e8aef216c11687ae8a7b0cec1a08d750f7112be43c8893113a12bc08b83df0e16101c37f87031ebe1efa29dc7df0fb2175c3ee44af9126227440d84a18c2217ea1f6c33b0682160c6ba87ad0f5e1eec3d287c70f6d0c8610683630cb5082e2e984ae821b0c8441e820b1eea04321ebc21723890e367198736823b147417e410d841640d4105810d023a0e321e4cdc9185d0e3622a8672821b043419083ec862716846c88f0516d1043608e820b021a13c4339903b02f215c2086c20b023a043427d84c507d618ec2d38e950862019c0318f0507560e942a28e150ce6076429c8d11188214bc2e080d70c1a158c180910304224094730410d87d6169c1eb8e950862035c0868067075639a42a2411d84160c8408e83ec839f0e9429d8520823b128422981cf203604720e7c1cf09da377208ec4a108ae113c229853d07d60c4c2a5897900520e7c06b810f023a019c2148dd712d637742a284b5071904761f5863b0b4e10ec0c583ab023a048475a8e15079114f62738ef71bba073e29e81cf1c491516614896a8943169c1f58431074a0eac74a806300ce0c4c70a854b094200a406b85450602147482d454b8a7a2e321f6cd3d115e22443f2889b06c61b72190c20b1eea221c41883ed041640d443d854b0ce217442bb820d06c60c8443e45d18b421314622906904223d9a2bbc7e31ae61f7a2a5c7db068a17442ba885c8a6f14dc59643ed90620fb43394543896a388a1f6c20b07da0d14449888d0ad2174481a87dc87db150c10543c98b4e0c441e48b6b1c664174180851d03b20fb22a1d0350a861f6a2a2c3eb0c763824606812115a613b430f8be68a870d14106854506be152c1908897204e2272190c34508d2045c2a183208a8b152c1a285770ba2166c2b485448aef08341a288a9113a15a423481170c8a150c39e90af0e9a0aac5fa8f73103621a41ec8e4d1c62113c604454b8b4e15da1e4cd4b229e36141ad420b841619ac10583c90a9622bc44d85d9108a0f7c2cc8d5910a1176644d889111b621dc73b87d48a970f242a585d910aa214c4238d2f0bfa19c442c45d9906a20cc6b986711075152e443854b068a17643a0886c8bb30d146b987410ce221d22a5c3c911120f2443783450ce224a2257c5df0bb217842a584ae9253136c39a88989193218460e87d68f87184c4378dff0fb10f261e488848eaf136c39a43c9906221ec44383c90f8619c43ab47c38b46311410b90688eaf0d14435859909b61d5c2ba8f3511051d5e26d834510ca1cd66fe8c851b950f261e486710fba224c1a283630e6a39f4088915319d21d5c471860f213d1cd61a2919d11711ca61b189568793167c338834507921ca43f387e30fb21f5c2cc84db223d0f261e48dd520d11ca62cf8577868a221c2e885770aea1ec46f6885c8417420410545ff9b36360c0078015070625aa2fed0fb0cee1d1c6e545d7986a1c2a2a2d15711d1082e43d8887110a20c433985ff068a184c2eb87350a8a225c2b4859308c6082c2fe87c31252239a2ebc34506be0d8c2eb8c9b0e9e19d439485fd0fb63a8c43f45d7956a1f622a2c3450c26151446484db1936301c3a781110cea39f46df88bc8a8b0d142b48593191e))) (q (ReplayFast.packedGroup 6 0x196a205c03909e21b8c20586fe8e072c84572813314ad1bfe24e80e1196e04bc0c5806704ee151477546e380721b8606a86df0e6d18d601c86350ca21b7e24583588dbb21ac26a88868da30384320818c8cb7192460c465581c237bc6434635807213c406a87370c8218d207bc0f7146a03cc5934645877e0ee45d840f781ee03bc52e464181c20ddc84a463589e20a9401c463395ce2c9230cd0a715d118465078a7f027225721d5c3ab22fa251a2fec72d146517ee507813f12b91746510813714650eae52d85d10755178609d8a308bbf06845ed45d994ba04fc4d245d793c22a445858003161d174e2e98137028228922e9cacb027628e22e8c13f134517265168a628b87473c5e145b7963e04fc4ce45778caa28342f58035066604c22b9c3bf0d0115ae5708a4f02662c622a7c9c50266275a06ac0c7018a377c06a454d86b204c401a8a0c8a970efc24b45458422307a29ec7e90ffe10fc3f8453b833212242f883048a6f084c2c59003105a158a200c09519ee1002290c13914bd13f60818ef887572cdc3288b24868f04e4538433f9d6a03142398c1680730e2401c4147906a226c19f87de809301240a343219bce1ea440242079dc6225a0e7d171100a0d1440c41b78ace1c4206dd0c70262036c890411b839e22ba07fc469238501be234887a8073043407f803900de32fc7ef8e5f0cda19bc08d83ab036e0eac088852106423f7c60182068643434c29d8898840f1d4c38981110a42160c6af85930fb6081c88d85b6840f0a3c3d841b7899613c47678eb50451046e43c881b112622743df88a918fa300c2ca83df068e18cc2b68207054631ec32085730b06228a037c0ff0cda043401c811b036e066c0cc806f06520cac0bb830480df41c43288fdf00de3304789406f8332066c1d58a37185a030c0058fad00de0db40c941b78236043407f803920e219447ef832106520cb41d584fd0a6e14f45308eeb1eaa06da29ec0ff075619bc1518b888a77433c29d4537865230b46258dcc89fb04341468cc70a6d0eae27e83aa8a6f046c01c80ff0cde04348388321022214847ef84ce8a43223444b887322aa326a27ec4d509a221b2267c7b1051e1f6a190c10d01fe3f7c1b683211dd6063a258cb1515ba04d44ca44af963a404c529411b821a03fc01c90710ca2192c336866f1fbe046a0d5ca53163a04fc4cd411b867621e440d8893113a1efc45488ad07be165423484cf0ada0db466086e310d212bc088811b065a12c437f87150d721c4c72c88a3205a338400b87e703563552257c7bf115215b431985951b8e32741518c7b040e24ac63f43aba1d221ba01cc0ff021a00e47b183aa89533f2c09b814312cd0eae1a8811918320db46608c7d197e33747478f470aaa156c2b084ed0dc210c41d58fce8073043401c80fe860b0c1417f8ec118a10fa64cc8f6f16310c860c68c2d1745074675a8a0c823b098c1948cfc8073169c254863d0cde0db481a908d03a2148401c83210a6e12bc2cd811d09fa0fa442e44af8c66206c43487bf115231ec1a384ae8a6f204444b87b510c20d1c7718049132219444ca45218b4e1624265844f0a22314c7758e3e89fb223456688628953131c091903a87d30a3c3198049120a265c25484d1068e203a190c7e70fc21f743ef910d0fad04763df87b3159a1eb207fc0d71eea0c8206bc321021a03fc06b811c83a30a8c7d68d5703a207541f4411d823a19ca257c049120a12a602483dd1cb9035e1b68d6d01ae0e962d08eeb1a4a00e206bc45506da14e429b83a5203617248488029061e035c63243a599820db408c863d07ae0e941878c6e87d32fbc11383e919990dc66b3900e81ff0434190811d0ce611542d3836d056a33041b885390a6e39c480d811b07ae172407f835d18fa3a3c2b08f9f002d03fe29b82b50b4e18f410986d51b4a35540ec8dd5048e1b7c17e830501fe2e020e7c34b103504760e7836d056a34842a583a5044e189c08e8e888943089c58843a59982148471283d7074a074c08d80db13150f5e2908e250756398a1c4c37502190c86086832106eb0dd471d43718aaa160476543498696203a19ecdbf10b90c8619e8321115e2244887887686430cf40868321069221e444990fb0cee1d1c6b888a30b3a378c3df4349867a0434190834906e21ebc436834d07110dc61ef87410b320d346ac87b2869335b47fc835f06e204441a484d50baa33121a4c86d0dba1f6219ec10d067a41c444d433d821a0cf4838889c867b043419082af067a0d2425083d706760d3473f87b4894341c444443d79936136c3a7867507ae378439a87ba87af326c3a786750ce221f483687c10c890d26838886e867b0c84893810c864304341908349067a22bc25388db06ba224443b846919360f7c3a78cad19a212c21c4cde108d2184c26887308693043419e83210426129c457889110ee236c2348c9b07be432219ec10d06420cf41a5880b1036203c65784a8867b0434190833d10f2206c2a68892867b1d044058dcf10d90c86190835d1cbe226c72f88111112227443787b521ae0d22190c32106760cf472f889a867b0cec1a58e5f10210c86109832120a6226a190c32120da0cf444e906d07ae19c4836838907b3364c582882a867b0c84836886e8643363444e83211b1a0cf41ebc88919361d3c4139098867b) (q (ReplayFast.packedGroup 6 0x74e2078fd91bb614420c2c5e9091104be0c28003025e00e423b81d30c2a19b4116848b039d08b627b84f9032a2eec52f8bbf20c203cc11686f10a9508b60a48d030d2e3414555817702fa2bac4fb81dd80fa107c6f941d3830a000c0cd819909ee04bc84080390ce603842458c1b0bd217c460c8d75060a015c190817b031f269c2908aea830b00e40c781848357103c6528f32830b08b4001819b0c6a00e40cc84f7183617c4182818108da122c84086730c9e192c0c284f9025e11dc0a481ab1c7a3b04397831703fa3b747b581dd077208cc0e98adc8467213442582330a0214a48158bea8467239c08b884883a72be454389db15fa2bfc04480ed03a508b60018635007213dc60d85f1091a0c1c0e1830083a7107c14441c3874e074c80d41b194220f045f541ab954e2e645718b9d014a0efc75c4185807206140c7c66d0dbd06160018177007213dc0bd819b0a7501de78883c5070239cc1cd83930a66063a028c0d52309000e01c80d500a200e4001812f04c601dc782844f0da101de818803880073ad4001805109e604bc01c8a0d0a2e1b8a001ceb51fea01442798039035644cc0c2864b0c9e1234001842722cd000e097803900a213cc0d58329030a12343718357078e431c899864f0c9619b40c38ff50292051c84384890086146428f85f106023b0c232841508b63dac76e823b186e0b7c03b80e5236e46d400191b28357014427980390a2e0f0a0c7c1b11e51039e5068eb51355036e1df83b517b9014609790810072052427d8ddf093a126c24f8051141a098c2f280db051a336c0d586730c9627341a9823b218e063c1af8185030e039c0df8d7f072e36041c8898703e2070c7c88e4b078201e4339822d0756415c525828922e9070e725841f2369063e66d86450071036e097803909f601446ef8263141a127c24d87af0c6e192c32780db030e0ca404f8357031e3a942ad9086831f098c0c280e7141a0ca40c3809f005207741ab82210c9e24f416f8e4b037e01045c081c3130d036e01c812f09f6377c0288a0d0f5e098c070848b075206fa028c039025e13ec24e8ddf2102014406d918512ca0904636867305463fd42c48eeb07ce09ac0c740db89f6126c24f809513be12747aa91051c3208cc122823d0ce635d42c185eb072206a406d8577194a06147998e971b65036e0098ea70f81014601c812f09f612746ef87af0c6e036c8c2864b00a212bc3158c7901c20e84152405180a200e409784fb1bbe036c4bf80870f5e4614327915d0c6e052407a81970d561bb4070848b054a19040c583571e0a08e41fa82770f51036e3d78039025e13ec24d849d006a036c7618c7909163cdc70c81fd218e06fc32440db806a01443d78039025e13ec6ef84770292036c0c2818701ce111c2459029014206fc7588730837f192c5ec835683231cb421040db806a00e424580da80a31ebc31b8039025e13ec24e8ddf032201448c2864b0c9e06fc63c862b01c20e8632081fd0316376c53e8f02837f00e427d8ddf22ba461431b80e103163bac78282390c8209dc20d405183221ebc01c812f09f6126c24e9081006a0e840df8ec318f2122c0288e1903fa431c324cd751c5a37920dfc03909f6377c59e8583030a061c0df8d750bd6340417482c90c92196a3e0cfd90a4506fe27d8ddf167a160c76781bf18320b246d98e971faa196a1d0c191006a1ebc31b80390c960ca481490c708de382a0c8c039054a00e43d7812f09f6127c24d849d006a1f040c88ec30916314486383a0832318d40c88f691dd51f0601c812f09f6127c24d849d1c521f047618b5c8f8338a464380388f5f00e409784fb093a420433947a99df61e96535813315ed106e4bf8fc5011212bc0f683f5147a2cd407883b50836006a398d0f515551cb620d841f140119160708eae8787038432241c3878231620dfc1bf0386007c0068050877b2a5c5a380ed14150ee61dc83c317c60ef45e847018b66112a37fc963027e286a36ec6dd12a604d451346dd827e04cc4b745e18bc22b0a2e9c5d30c650ee61df83b88d531c048b2872c8c933d3c8c146458752051a30cc619164d102e1df840a8bf717ec548463581c200e22ebc09504ea3f9a12bc6ff177904be01c80e109d200e4097825709e23c14388818a845b21e4116843f10d1145e245803884af00e42458256875722d44598e4f116d095e274812f0072442c01c80e1210218d433983ab09d200e424686490c9a194431b84f1183603542378ba31a3a433471c894d04ae07ec28c8e9c87570c84840863509d200e424686730c921934328863709da13c423b8149183603542f88ba3075603dc2ec91031c72191401d83a90a2e01e41bb81c30546252436e8c4d0bae3b047c28b450d511b7628e82f112ea0fa430b86dc8c6b04bc33684cc825f420401c86350cda1b7c097472d963603c407a8a3a87730ee41e08bd68e530edc1dd8bce8e2300d4245814687870eec1e18bd28e17100c65081a8825f00e46cf8039091604ba37fca7902822c5a205c3bb175d04be01c90810c6a1274205812f0dc700d40a346dd83de41ba2ecc5d9164d051e71c8df101ba04c2097c4f10072420431a80d5045219b4205849d01c2306c09785e90be2440c1d4835f06ee051c32dc80b1036135440841478dba051a31ac4cb0ce5102e31a840b0ca2) (ReplayFast.packedGroup 6 0x25444a582b3077e0b9411d893d1a2e07b426d84df1e5d136e3b884db0ed91cb619d83190f0625cc4a8872d11a221a421f88788f0712d45a6472d8d5225cc073895112963a343cf835f0aea1c0e28585958f1e10fc3c1450b8b260efc2b48b050e8a1cf43898bfb1a56323404481ed0c263cba1fdc4cd0c760fec2a885530b2a189c28587031d9e460401c47038cd22ff406b450b8aa6154431d812f1d9e163c1ae850b05660b922cac3fb099a19a431d861f0c4e1cb42ca87028f531dec397c34b0ec91c0e7828e6d0aa6154431d84c31fe617c423582e30ede15e4784802519da14945f882fb0fa6073c381472d8c4e154c2a8863b0e5a04bc261858f06ba17c428582e48e5309147ed43fb899a18ec1fd84b707e212cc85b91ca87f713341fd8f8307f61c0633480d68b2b12d48b7457589be1384436456f86ca20c21fdc531099a187c1fd80370ab615bc30f863b096a00d470c8e271d9e472c00f91431dae1e84710456f8c4e19a42618ff30be216a439440378c7641dc01b8c550b2a358481c896a87f7187c266872d098617c47cc84cd0e5a189c26185f1167e18ec380855b06720d7c2c8833b0cd2187c78280470a721dbc2bc8f09003a015c4bc834f0ade1cbc45788790aea208c32183db0e8a1b941fd843f11e11cbe44285751046118c309887a8adf21a445888b909b615ba396c63b096a3c048e5472986fa146c17e4701825e41da2cac24b20ed15be45f88b1117222f445d88c10ade165457745cb87821c020e9c44f03a503fe26880fe800f03a400341b1887a06c21e4c5cb07911bfe0a891d28dc7038484b465b83da196a264c4c923991b861278b488dbf0abc6d1400782aa001a36ec4cb21d511f60768d46876f0edc23e46ab88e63eca32dc30711f919561b28d8a8ca708046fa464f898a3aca324c0390339191605791428c833b844924141922224940a089308c6b270c0a2893a8c57008402b461d93ca19fa2fec115022620d22f0c3bf0e51174609a898e868f26e41a38afc8b772b043bb44a989523f222dbd003049e20b464481c08afb2a4c4af8135150115de15a90c30ca639c21d4c5bb0b820ea22b5c00d001608546d2454f822e1dca2a6c5bf046115162a789e080a3014459d45338a662dea163c2c721cd14ee29d85e1026e050450f453b961e29240998ad88a7318ec1f58dd28a672d6c5dd45219a6e0ce228fc60f1cb6187228bc6ff153904fe533813f1661114601a80e109163e0c71c8df08843132c2c4901083a307445c84415884215aa200c32906ad0a765dd841f13ed074658f814114a906fe1098d6a8263296c4d1813f1649039e36e8980812f25647934063942604cc5414051826a26e201cc003012e018c01c81090ce2336a01cc039012e018c07081310006171c2df80e700a104c631491ae80c700e4031813109ee05ec32a413180c6000c04b85c70b7e00e4200848b026207447fa83591e92192c0df846b1f2e382a098c0390916038420080630006025c04a8f551c3200d414e90ad026238e42378df1091e127c79144018072038427480630006025c2e385bf0072039e0c2848b1f06306c2f6908680c700e40738051880200e4228803918d6000c0318050880313c400180970b8e16fc01c84010916105407081470bda13a42444147812a051a200c0d5007108b60f881eb169d051e2008fe6812f000c01c822d012e18ec2358f83187a31ac7cb83f11bba14e470a8e0b03b2188463c8c4c812f00e40708003012e051c28b84f7021212242f88cb903ee19c418b45178072025c0a3842789ee19520d3c1a720f9051e01c8003012e039c71e8dfa81cf038427b8c1b091a17c40e18d00812f025c01c848b045a000c073814703a23fd41ab83590b02192c2134147891600d40a386290a7231e2073c039045a039c228c0d504c5039e01c80e10316025c116800300c61b44782808b230a041422840978072122c00180e70cde0d62031c48b06b20d5c7fa8239012e018c01a81be80c70384368818b19f6018c18940e7845a039c01c848b01c208b4001866f01aa461471c854d006a37c405a846f09e63404247851d0b3e3d5c87f8ece812f15f431b8096861707b418544c194ea05144dd40978b7a025c79244af891206142f88da0888b185c787422d800600e4116866f0499109e2cf83a0849b093426643e987ee11121d2c3e91fca0e92210c5d102823fea116c03901c208b220dc5b714a908b6001841b045a16ec2bf80391efa13a40c28c1b0bda0e821d2c5fd163108b600180390cde13c437084e909e2000c01c857f01c2306c368818b091a17b411683a48837000c2cf90fe882b2e8c5204223978e2d545da822322b50f1e07c80f114b90f164c98adb026a2c4a1dec98d148a04fc58543a98c7a424a1d0c48b210d0b7e50a83bc852f098414b42c98bb2185c1f441a58592439c5834003800600e416f90a918d63ad40d283a907420d621d4cc6b141a13dc0bb8e00834b000c01c82df18d630f42b085531efa11ac8e48f1509822b1c27d8ddd003e007424e831707523f846d482e9034a34021d4d0810072000c16f8c6b1efa3c548e484fb093a19cc1d0cc3d1f2e11ac1f8863b0c96382a1c8c5b311a10b7e0018039049b13a47c1412f847209342b1400380063af4097428997422292119d0fd0c5908b6033854504ed))))) (q (q (q (ReplayFast.packedGroup 6 0xbf405780e302520074020803b14b239b462f42ed9d0e0bb471244db8daa300c76782a315822522022c04519190f5e1ac8373824a049c1eb426f87d6382482d82b304de0d62159c7371e0a1c12137ce8d05e2389202ac03720ba00dc33480d70772133402a84b504de0dcc12b82b3078b21e426e88e485670acc1e24257845244bc12b42b38a86136c159850b0452253c2708365105d0ace74782b30c0614545b9850f15e6155482783328567300c15944db86be136a2a1c34b1019136e582873d17f6445c888886c86e719a406b863b06b244cc1ae832b024a2dcc7438887067618541b983c509b638bc6e480e305fd136e53c897b15622e1468d43739c5e0ace582873d17f60acc1b387dd09b63352137c66901ae1df43cc872f043e1cf45fd879319361e1202ac0370cd2035c266863b04de0dcc0e783590c661cdc2e486350b660df402a853a86e71334746866901ae133431d8dc706e6118e8e882fb20b61c9426143c589c234b21b9ca8b0af238d4618895105bb16cc68b42b3904615d4802426f8cd2035c3cc826f0e5e0d643c7863284df19a43be8ff31d1a0d7419d835f16e62314106c5931046118c022c6130ee100de2668037008a38cc7004045806e0114266863b0dee09bc08c857d06e6360c10685ab07d60e2488c84370a3a32f488a8e330c760acc4a28300841b133416e83fb04190b76266826f0a4e25b471982dd06b61eac32783c50a7b2a6c0a8815714fd0f163ca83790546150a1b9d01d1df90b7608c8e330c760dcc7fc8ff305460cec77e801d00e215e43ca8ac1078a175c2ca8c970b2e14f2137ce330c76031c0628eb500720074008800b08e6014c4b58e091c7634c416e872506be15e41378a2f06ba3fcc1bc91948def0114339464f95da418409a89a88afb36dc6c186fd203a193a022c0371c66133483187010089110654486ff14f637dc5404045899a18ec01b861f207a19a44a28e33008a110437b87028a872b04254444187d60abc22083010a3610c2022c4cd0c7600dc30f903d0a8600dc02284cd0c76187c81e86690e0505765448a7b1bee05742be4703856618ec4a28e3305fe018e18081db06f90116266863b0c3e3bf400e903d128a38cc3d082af096612d47fc8db71b8e0c04038804503b225aa01bc4cd00c600dc7c1870281bb0fc406e8fce8e07133408683fba08e19ca01bc063099a18ec01b846b0f0238043c68fbb1c76198c1fd846b09860fc41f785610c7602e44e58e0b002e1c0c2868d548f1b133485283591a4e3fc23c0c0630ce51c0e3068f988ccb122406f8645025208a44a7803b0b4b05740b885a48c6b1cdc782814e8baf1e0421f878c8b4b18d44f0450b9e0a19147ff450782a638d409f44db89c2137c3f9447987d610dc736855b0a710be60ae8a7a829f0be40a7816902ba05c44ea414f85f2053c568816513d10be617c847913a62b2223cc15102b6276217cc14f166101567ed82450bad00de0318673099a015417c81190c760ab471182e7096612d439b85a50c7600dc125905485f3015403180b10ce613341ad8d830dfa40742d28e3b0c760ab4711914d096631046c2917b0a49015603180b1099a18ec0e78055096a12dc1ac867306f20be471d867306f2405c1ac835f0cc646541fd8fff007625a470a90fd22310fee78380af0c1a141c86042f98ce63b0c36d8d531ffe0fec71d405580c602c41ac87371e0a19cc1bc82f900aa015c005801d01c638ec2bc83fb86be465217cc673099a0d6439b82f9096616941ac873705f211cc2f483791e0a18ec332824b06be360480e90490af2465217cc63b0986154c2b083ef07e22b1c76b8e150dfa14342f940b19cca19ca031c4cd00c63e0c380406387f61854266863b0c3e189c33484db07d6018c23b846b20c63e645ff80b108f2142c0948f07007601e421b85af05f21aa44a783a50fa63fac1de450b87d6308415d8fe288f30cac83544418c4e187c119430b8b4e10c2031c4cd09b60fec30f80630e6e12d460886f680c7133433486270c3e18ec38183190f06142c4b98951194e21a446884410efa254407383bf0c4e252c354861f0c2a371c0318f091b9231d468b40639296039c4b986a90c2a0c042bc81f91da60c2c23c847b12b608cc031470387d618ec1ad83590dee1cb417285a71b091bde31d8e270252010401d86cb9cda14e2285c6270d52187c3c18e8d1cf2039c18c897311a20d7c4a58951067618542938dc70a16137c1858ef10a710c2e4a883bf092e1bdc365830b1a2d142e285877a89b70fec26684db0e0618ec30f9063016239bc31383a50e6e11dc3548615218604a428e803b00f20ef485281ce877b0b542ec83bd03c64142381c4db07f619a4313861f099a18ec1148737096a389c381886910f21e6c697812905aa04c401d83f7083e24fa3cdc3191b12234421f811b02611c0e31d861f0e6e389c31383a504521aa430a85270f3e3044094803b1a9608a40e785d902621c0c4a7878f09be13841b288408f1f1dfc21f876c8e070d7c7838fff0e05136e30f84cd09b63e64396878320d51cb665382b306b1136e1fd86690c4e187c30a8527099a18ec396835b06b2360c26d88af10f21e6c2a189730566137460a88fa89b70fec26685270c2a187c31386690e5a0d641ad863b0a86136a09fc13f135d136e354897301ce) (q (ReplayFast.packedGroup 6 0x7960f2824d01ad07960f282c9067a13321d4c3ad04450cf6442834b214a2032164c76f110a0b240f284cd067a1cf45fd88871106183c85a854084db136430785f71802327a0f2c2c9099a079413683a90efa0b541d6c33b1fd61ea47f98c21024a1b7a1d4c1e50592221c44188850bee183c43590b50e9e19d469f885c84db0794164826d0efa088c16ac76d0ef61dc43ab877884db079416484cd05aa0e341368886871b0cec7f987aa85ab133431d84b51d9e090c6a2801d1c3a221c136833b0752137c114426d910621ac27087351109090e12187b1069a2212121c88710d6138416a8e2306b907960f2876e84471d641a6877a83cb000c16484cd0c76079465a85711e0a221c111835b0f5608be1c6822e8447382423985a107d6106431d85b11cf2158c2e385c107720dcc49e89731c6603041218a8b01ca07bc67a8a851671079626685710b420fac31d888703ca1604661826d2182173c29791c683cb00ec78281e506b604a40548373045107962668f0507d618ec09282230676079426f83a98f660d3444841e58832300c0f2422384460dce26f887a8447133409288831e0a16841f584190c7607946bd85650b8e15ec2e0860d110a08646dc835f050631743c1822283cb16c46a98f53003a01d470e80e304520b7c4db8b5f0752141c1dc81e519ea07bc5268a8c86df23fc26989028693233c26f878885ab466411442c98ce2000a159c593226a2c1213ac4d90df1095e08a876884631ddc26c8115193e175433b8db50e8e35c43f08ea3113d08be29e864e82bb27f47fe4055951615e471a895102ba16cc02a82011a2d04be26c88f6808b095c7ff84df0691000e0018880806f38cc06380c51d6a007400584731c1201b42bc4003825e133401b83fb000642940864037808a04bc2668673006e12d435b8eb4806f00dc02284cd0c761dbc71985791c6a057402a80232086031a116cf8301ad04be022803720ba133471990630c76031c0628eb5004a004c05584731c120ec426185591b5d011602284cd045a01140978037045e19cc71d87770ce608c4266424b86321e8446884b512e508c645286b706de12d411880e7012e185c4a582f11f2508c61568f050af20bcc59f918c845f19cc71d80390eee19cc2668039114a0dbc1bc880706b208bc39b8975096a0b2417990091de63ffa117cf050a163ffc30c85c905e6185c20a412f808a1334097822d87f63e0c086421f8b4a08a20f2c51702de05545a041d186b61eac7ff41a5854604c2097c037008a19cc1bc8e65025e0d6c3d582a302623b3c2e482750ba504c6098821f12e904be0978e3b0ce504be26686731cca0de41dc863b0cc604bc25a84b70d6e073c1ac81d105aa04c44ba85b31292023c6e4822f00f2336c289822d074a0b2468381a483a3450c1258e270a261832097c63b03a20d6435b84b3046204bc0f241d18b92174c39b82b30b661ca429d41478ab20fc4731852280ab2a2c2bc8ec904862b7c54a4045806e133402291a320c601540a3905d03a10bb61a2883883a300e405784cd08d611dc30a83b90c760bbc31186a905ba0bb40e888d10632073c33281290c8a0bec1de42ed8c7611ac17785eb015e0d64899812706e5051e3348055099a0114831846b09861e9c16e803908d6130c1f883ef0ab2154c31d80df1396005c17687371fe618d47829077028e0bec872837c85db11ac261856106b20d742bb831905f623440d4824712e50b7601c879480ab0bb401b905d00aa133402291a320c600dc16e84cd075a0f5a1dec03b07790f5e12b84e119ca21aa16ec4cd008a418c23580370c76130c2a985610ab20fbc1f882b306b21cb41ae8e8d01be0dac17d80170352091c58181e592a20b7404b4055899a011483191a3006e417426684770c2a0ee425380390f52015420c8bff075a095c07b84e30e0e1bcc24b8bb90bb22f0489785b316f1015602a80390f52133423b86150772129c1d6825701ee079426d86450bb204c424b86f10d0a138c21f877e83cb02bc30a82f305f607946a8803b2139079635483b903ca0ef61d280790779079670c912f00ea07947978bb916f216cc5e043ad815e11ac31d83592266049c15a8e8706e70bf41d68e6280ab1334235863b0986154c2ac805505671cdc2e985c9028e09d62d9853a80ab0d642bb82fb0a45011601b905d006e19a402288a9099a015406b83b90c7609d415984b507ae074426f88e0856718ec704905b23a215e471a89730e6e43c44684275899a00dc02280550cd2035c1dc863b0f3e09d425a82b303a308a470c912f1d9e01d45b98229006a185487c86230d52074455886c885671e7c1dc863b06b244cc1ae832b024e04945b98e870d52185471782ff1aa2038c00e8dc900a6111c55886c9083509d633480d70f3e133431d89731e0a15e4231814e80ab19a406b8776808b00dc82e804500aa00dc33480d7099a0acc13a82ed8cd2221a13ac4cd0cd2035c1eb825709be224426f834907d60dcc2858975026216cc4a48275129e0d94419427586fa023c13a843685670fac31d8e0920b60acc8e88359151615e47468e3512a216cc12182011d91011602a80370cd2035c3be905d008909be1578e871b110116022877a843f16cc4a44045899a1cbc10f873d17f609bc25a859307d618ec1eb804506be136c176904f05fe) (ReplayFast.packedGroup 6 0x4c4438027008a01e44358741068a20c203cc05500f2122c058874f0cea35c46c98dcb0eea1d942ce82228163183c395876c80f301542458778808b004c6cf8002804f221c0098003098a011443e8671004e01e401c811901c20c4415682331eb101e626a8d9f0ed9011600184c50026221c3388027008a01e402980b111d103761bb809681630acc1af8773012f0f0c1524079812e0bb43a08078812f15a437c8cb1022e367c41740458006131400988870ce2009c022848b0ee5011631e8003098a004c4438671004e011404b833b069a0d2c3dc88150eee0abc3d08ff91cea047c69a40978e82367c245878a80f3367c43940458df20444022833b026e04ec89484ae808b1be408882b306be436c08c82af0a41009e013804509b221f2022c045112e014c2b782b280a70d1441a404580a6011441c4027804e13642708d9f10dd009e013807906962044022881480f305246cf807907b21cf41458bfb1b6a1f7a013c63d0292046415787a108de367c013833b1f0e09a46d08d35194a00d41148e331daa3d6429886050a32324a013c14900f241741458527112e0acc013835f1ada081a03cc0790e8219e40228ea31b6a1fd203ccc9f0cee1d1c68c887e80a7045461940278b263262009c003098a035c01386730026014c44d8799025e045445588910c1e443c86885470b3614fc3f291a7109e21da029c87d00aa1e5c6b987708027035c3be88af115a014c03c873d0e9a004c44e4079990235c46e587bf114634bc2ce811a80ab09b444140538bee23ca013c003098a19c402988af1136229c06b802680a719c406b888710fa08c43b78045822a09d2013c77b022a46f44484013822a0d0c4724003800601142668f111cde004c823810c802701142668669000618e401390ab04860e5c01083d11fe2004c02980970b0e0d640e78ec10e6e10542e486191fce185c33186350ef1014e1ad8b00802713341218397004a18e48218012804f011426686690cd6000c78884b7096a446402980b1202e0e5c010802507a238646a2805500f20b7c013809706b2073c760822912ea0e942ec90590bf5009e1ad87ab03a2009c3bb40b1808a19ac33480b080a71adc0094045899a08b406e80031e22133402980450ce63fac3be8e451cde0b5206ec0031e22133402980e70072035c09183fb1976123485582430af60372073c0031e221334029804508361df43398e4507520b5202bc1170415014e02280030c2a19c42668f1123461c040298feb00ae025c1ac801301ee039c85582430e6e079430c85d309fe0e5c03e83bf07a2172435984030a7616cc0f786a081cf004c78884cd202e0e5c01080251c3201542ec82290bf611ec3c94097812e405c6cd839c812f17fc85540579e22468c3808feb0ce20d6c02b80130f2a009c12187370c560e5a013cecf202e0e5c010802707a20aa4098405786b6352c08c863b0759014e0018f11099a468c380804500a6088c02b87a880a70c642668671008a000c029821300ae004c07385f11ace12d42169015066e00843599169048e345c4b989510722025a073c4cd01ce37ac85540e7899a015c78891a30e0218ec09280e706560ca47438c1105fe180c0718025073d039e8d187010efa18ec33882b50daa403c1af82dd118a08343cc40578c763fe42ce834f096a04941cf8ff704dd014e266863b0ce2000c02985e91ace12d480a833d0042009c7f9805705520d744a880971a2e16cc1254053808a000c78884cd23461c0431d867100a6039c1ae87951fe63b3c15a8c0323960692073c63b1c45014e266863b1c46004a022c003029201142d88671099a053c85584ff0af6090c1cb8021004a009c1d983d103e2366c01b831701ce3c140298ac70af2002c261846b01c507c6121838d00ae08bc27f835d08720b6c16880e7812e25cc07386a9129607c430b88ad0a5a137c38686f48487003c00a83ef12d5053e266804500063c44722863b029212dc1778243202e0e5c1ce8021004a38646a2805503a2176c6cd837d06b2053a121c003008a133425b863b0486160410989a08487133425b84b51e22391431d81491d9e0c2c2d18219199e171c2bd839f004235141218c8b050a0bec246430b9d9e133425a8f111c8a18ec0a48d510836090a177c4cd096a3c44722863b029238cc23180371c3a1234012801d073e38646a2859d0485087e26f8888829f087c4a74013818a031c0098446808b000c02284cd1e220e3c4538867115e19cc2c991a31122184c26f86590ea61b941fc830b10ed04be097836e808b01143394055815e39bc071404587ae000c2668f1123460114454883905da22341b2811309be301a022c4cd1e22468c31d83bd0292221c02290ab0c06015431d81491c12130c7a680211a6215e4783814e808b133431d8f11029212d425b9017072e0e7401083d10c0629646a28e2305de0d6402243bd8292133431d83bc88c7405c70e8447804a0e5a1ebc3d70ce5106e2ee90c287af000c26683d71102133478891a3110e111c20d885c888f18f40a48c11096a015680a862d23a2015220dcf1102920e3c2fa86030c7e3f5c855839f0e8a1cf401086e517f629641fc911710d90c2e1f5830a87af18f40a483bd806e04641d6ce23067b40544a2862c83cb1cdc7828544800707943358002859317f4126c54f0ecd))) (q (ReplayFast.packedGroup 6 0x6161a882af05c1037e441860f0ace1ec4148828f05261f6c06f880d06a20abc7d38d232195037e29485f90c1e164c0d686010c160d8c0db870f01f20efc5fd90cf0d0103662608bc280f3049c47c4077823a01be8da81710bc9013e26583a907ea0ebc03780772146013c01c80b1230e3ad42e1404f80ee013c279845f183217a42658583214601bc1d484891836035406f91850e923dec70b8e06809f0fd4443866d099601bc03b90a3183217ac2fa822309220ea46ef80790b16160c24d83e3009e127c01483a90b2600e44419185025a1d24846871f015e0d7c0f8830080f3377c2c183af0b62162c2528afb007246140e88f7b180607041538f8880ef0fd41d7806f030a01dc1a984cb075218dc01c812d00f20744058900704720ff46ef822280f3035413180b9009e091c11c83fd07fe088c0d5849b093e0adc0d481cd005101de0c2835300de132c1d48079007204b406a82630172013c0268e0f01b211b41318c6d017218dc32585f300ee0bdc70d915f05020e7203bc46d002a37c4247849f09e601dc13741d1807204b4058915c80f306141a9806f09960fd41d781d1055602c403c824d15fd0aae1d4803883a306141a983a9007204b20c2c35300de132c1d4858b0c6e0f9425d8f970c960cfc239815101b2116c0c29069188e0e741be83bc830b06d46aa40d982a20f0a037c4cb075219b42c5806f07ca0eac53784bb215a0d4c27c89011e1a17c423984c90252013c1e58199060901be0e884f709f20ea42658583183219b41fa88870c620ebc01c88830c1e036405890d30ea61d4438a887d101a21fc03782c081b317a40c2848701b23a5c0ce804f081d07461a983a9067619b41fa8887075e0744155833b007220c42a4876e855700e4408860f0b2620d43b982ab1d51074601c881711320f140e8831e878b1de41b2883a863f448c3a786cf063e20ea0e8c1d122550f0e02682471aaa005a1d7c3af10b90ef624a8cfd009a38542f984730252457a1d7c3e10c6e162c210804f075e169c47a43af8996160c1d480390db90eb60848c431f7a02346d690e4875743146ba43a986de101a1d2cd351c450e763e98d0f0ef9094610882b7208a09421c8c30d03721ac2177c3af03f20bbc24641f9875e07e2071c183015e0ad46088f990d56038c00e8f9c871b156c2aa80911a750dee24e810116e90dd66ae836f89da13c4274822283a733c40e9436198d231221aac60918890d360ab89e286930efc67a43438b2616e219ec48d08e90c8e8b087528617161483c42f98b3e14920c8c191083907e6672871b03f2169c6eb83d308de127c25042ef99ca1c6c0fc80d9044e039a176cb2303190b7e08c906685bb163405942d58b361982159ce21239508a6270859900b608a2154c41900e6394a090c3f702410a8e1f3800b02a201348d8428d955a052c5954079a33e01e20f2c5791c66079207fc3dd01fd034675b80d0850b0efc284427f88f6034213ac0e91bf108c681d823082ef05dc679426f801e0e1c847426d9c4e40a2134c5810ad509961028c4084af08241478264849729a41948fd084671274316423199da12f2117c5cd054d08b642b83df0df61aea114c4230dce44920adc15b01ad088e04b84fa843f35bc69c8072841b16fc2b1420b807204341568d0080071944274800283e30c1c28f41ef86da3d1a0adc0391e8a043203cc14900f245720a8c215237505360a689db140e05444f3414d83de05340ad8afe83df2cf40b38ace83cb079451f89c302ce28720f2c1e51392053451541e582b605444e041d189ae136446f41a58f46095c42a414f829e19ea009c0130ee5053e0a7821f1139062e2748096829f1364269889282632a2417c8440825f15d41e240b18f2202c43c8879d09a213643c3411f8b023152053c0171be2029c05c40e78b4e35a473583af1baa3e3a06ec3670fad025e04b8003098e21f204bc0030cce039c01c80030996131c31b811f025e162c1aa84ed0cda19bc4348f63021a306c0708097055a0374237846d06be39d48a88d9b002e0854098818b0e2209541468dc91c3a298426a8f91075504be08f80e70072046400184cb098e18dc0a7810d0c9a19bc32880e1055a0374246915104d20a8c097818b1e0a3c74254414f823e039c01c8003099619bc1a8886900723f341518a7710c61eb483984a9022246f4245885e82633c147648254825f3c4471c90870a32367208fc0030cde04bc073811f0006131c08688831062221c44081171836025c233835f1fd23094750412f8cda000a08fc0e7000600e41a88fcd0cde0f74443913f1ab2122c43d40e78006199c073866f0005039e00184cb10ba000c26388870cda21f43b783dd09b2045425686770eaa039a07bc01f03f644c2073c88109b20fb2058c79d069101e607d857880a733bc13f8278808b02446a2400389da000a009c76b19661db2001c003098a004c0228079113619a402988eb0c861cf461380b101ce1dca058c8350e960de43ef40458026000c2628045016203dc073877a81ef0dd43bd40b1808a004c00184c51cca02c4073c10d06f6025a058cfeb0cd619a43b387770ef215a42fb86cd06450116022888480f3399400940458026011473281150cd60de4418888311021f6c1b085f721a901163348013910a000c262801310f9009e06f8df08027) (q (ReplayFast.packedGroup 6 0xac011802f159e00e44d582d315c603d416d8ad503d225c403f82bf02920c22017c023005624840038103208600e2003c0231dea00ac0118e33150e25c456789ab005e0afc16d82d315aa2b8c028805300d212c4112800715e209ec6778af903d201fc07489211dca0efc033406984e230c2029c02b004626ac01782d315c60b6c56a81e9124238cc029806680a300ac01189ab005e0b4c57182db15aa0afc4908e3300a2019e5b58afc80a32a1c56b81e912e22b3c03f80e900a6019c57c809100da33bc007803f007a0142033c19f03d20efc0c290e304b630c456e405392e22b3c03f8a8701d210640048af708522be457f822b027a09fa028c921076e2bdc7908477047e1464340856307760f5457a402f804600bc062404b9ec21baa017c023014200ac4b88acf00fe38cc0178ddf004500be1158aff150e2b3c0748afd08f61cec369402b804601ac4d58eab00d63fbc48380230096154c2aa8053010e019c035802f04e612c40f691ab004638cc10180eb014a33bc12d827b04b200ac028847d0156277423b81cb019d00ae0358023120e38cc101802f012201b4015800b04e646ac25880eb014a26ac08380c304560b6c06580690475021e0358023120e012c71980ad010e019a056c02300d63fbc0298e33040603ac056903b029e401a056c41900d6080c05289070046195c0339007045610a4055847f09ca0332055cb35026a26ca043c42919cd014e0358023135600e416d823b005e062410180a5057e0524029404b80d63fbc4d5802f0046012c0a4803903120afc16d820304760294029406983d21a6434e86970d0e1a9c66b83b3235a11941fa8ee7032e260a029c0eb01963de434f404b805e01ac483804b00a6008c033cb6b09f5012e0358907005e012c0438f7500d2019c0ad818909f638ac2464087810e13ea025c06b0095021e2158279071a10ba035c02f004602340818181033900be0118e33015601ac01180ad120e2cbc10180a503be014407681e31fde00bc88389830d2e1a9c2228a23032e46ac0438271079227b20f1c10505a607dc16c8d4e83bf02ac056804b920e2dac011402f804601ac05580ad1fde077c10180a5165e441c34b80eb050a27b4048802f03ea09c4117402f80d602ac0568023120e080c7f780eb014a2cbc883869d0d321a1c0ef802f026a1a5c14289ed009608ec34f86c1096246ac7988ee708fa0a641fa8b350b624222025c09105b63b1474880392356088411a82491a663b6402591ad085e2ccc1fa83cc83bf07a40f6823b1d8a12c209ec3bf0d3a1a5c66b8285010e260a056c023011a040c0ce803905a602b405e41398bda1222056c103011a109c0ce40ab804626ac04681031c6619246328023135602346ad8c4309ee0cd4086813d1c8202b438c406b804601ac055808d027236640ef82cd188632e408641df815605f41814139804602ac081808d00d60afc27b82db05a605f40ce84f9029202f423b813916c62a845b78b43131e2db405280eb01a607a40f1413982722d444cd8aa7173a2e640ef80a5217e034c0f1c697050904e60f1813912c22aec55b83bf0106452209cc1e3027102ae011806b13560b4c7f782db047607a415f8e33165e04e4101406b804630b40358105060501ae0118c2d0522241c06180ad015601ac1818e871d8501ae01180ab015a002c1488907135630b401c806d00d616bc1818e870ca6371c87682828523008c081828f811a192212cc5d1161908ee58481351311080e4b08135153106be31d8e46827b26e409e8bbe827302940758800817f02fc17f40d1942e04e44b0402384c605f4011808d0406255450b813d014a063c27b8347228203440ce8c43003e3f0c27c8a37231e11ec04183bf1a9207a40f68a43035e1022068c26302fa080c27b83472282285c0a48a3709f203448c74203804604e4131817d12c213dc1a380f309f228dc8c7816301a105f6046817d19e502f61c4815a8047098c0468a29004606740be8a87017a13dc1a3402384c628a44b8825902123f0c0a2818f0406008c11d425984c6042c1a380fd150e11ec57f4023804607b40f48add035e2b52101c083040508ee072826301fa2a1c51480a302160d1c6a483bf040713e457c41af84760b3c7da82a10cde1ce205ec14900720afc0d786990d2a02f2023ca87008e02ec09c8c3b02da2bfa00fc01f1e7d07ee0fd8a9f044207d45508201154e090455582c304062afc01180351c3a285c4a080f104b22adc1008aa703f62a7c1208aab0586080c78f91910a02204a12cc3c10cfa01f404389d1153205e4768422d89fa402a018c07d0061052e052814b010e09620fcc039101a358c3b741f1a1ee408a0dbc4e7036d039e0fc80e681a30efc23d80d083a302948ac41cd9f2a10420e4ccc90dbd06de2778096835b0a6c10790b883573e1c0e0418583921ad434140df81be0c7207bc2a11f79037e06f83531ee20dbc0d584ff01be013c0c2858b06a6324401c82131fc23e1c07b81c08357037c1a9836f0b0621fa0c2c3a901bf199c443818510fa19b406f887f0072181c31b82b50516133c44187b10ede1f6c307856d09b2045410483670be6301464a8467038e149c1168e2510d506161ba887f01bf037c333888681bf159c43e866d1106183c2fc852901be34ac39387090a0a061440681ad0f61) (ReplayFast.packedGroup 6 0x4d601c81350ec61f6427084d7113904d620788d916b21fba08ec0c10072007c18b80e906520cac19686230e7e430c0ec8cea81d319b41ac40c1807244f400f83170c2a067404d808d1f8e3ba47de80c105e60bc417580e9025a436480b906309e2188c82586291c7a19b474381290d1e073c6bf8d671d3a033a074c0391f7a007c18b8fc71dd20674313809b01d213c433680670f7a14ca074c09b01820bc40888671032a13c43368067009238dc29140c180720304605913d209613c47408e168183188c01c8fc70c4e44f40888671003e065471380c102520c84278866d1afe14cc02440c1849e1b5489b90d91ed9012647788250f8a012442e407b825a1d0c01d91788013084c74586d500ce024c109863d006a3c5478b8eff1f8205ec75f819d1f8e042c27884f922ee3dc4060812b004e0b7470280b1173e2e240f68a0701d22fa40c88bdf00f60022060c58d018240fc20640c1958e04743234067849e399c4168067018204d47f981251842397c31e836f0c52188424e84a309763c2403c85f11a1904d66658e6704262a940609085026a0dbc279813d91b2217209acf7100ce030424e814e818304d41098e67049e0b2c1998143066e05ec03380c1062204f2060c1430426399c127813505960ccc19b817b1f8e019c31e8e87018220b48018fb7011a10dc08e8ced034214920a1c0c1044504d60608067028604d41114143849e3a3c6b681431af104d6033814b02f604d20a5c24f0426390c7fc8337028716dc0ff904e826b04d47fc8f771b1104d61278e67105a04d409ec01f035504d61b782e91fe630f41978f0d0601030606080672006399c127852320ba0ba2060c24f0426019c73381350be20ccc1b6863d00ce399c1278213216620b4552861f026a17c419b8e270666189c09e81b31b1204746e1912d21ee030209ec63d00ce399c12784f9012e187c09a85f10c4e400c174852506023a4c07d8a0c826f29d41628b9e826b07fc31e87a1056504ce44c8d231129047661088f9096a3e5a033cf71042642cc0338672820f00ec80040f59ffa28644df815702b903ae0968dc318210256083809517ee049c0928e8f1f2e005a04ac0eb17ee2aac48c80f512c23d5404a8245158e09ac08e809503f60a9a08ecf551232167c85d40eb955647045fb80f512c203a454c80eb17ee0cc4093812500f2179c39840e99eee03a450b410797ee470455589191c6a258407ac1450286285c7bb8a9881d72fdc0938aab01d63ddc7898a17028a2582075ca9917ee2aac398814312c23d9479b40e99546274403d8aab01263f0478a8aa701e20b140f68f3f1dca0ecc78c8abb077e0eec55b84051565034e5d58aab02d627da067cb53178a2efc5558bb306fe2eda025cb5317762f145df8aab134e020c22481eb00950316275818a804f002c0088026815b06dc25d40ab81c2319401c4091812202ac26c84df0f9102ae3e684d30f9502463af875d09a21d6a009c0130ef5022e08c8f03231901c603885a11a750206040807b1e5502064f78081127d021e0b181d0810b0474506407f800e30ea03cc34f0dbd01b6654807880d7195c1ce40698112172a033c63d0a6d014e0c18d4280a317c44e54033800e3942017c0950e1500ae89e90f880473cf45fc40078056001c71a8939000e00ac71a8023126a24840b4863b0c7a0932015c0bd01c20144011818d000e3bac0158039048208e4019808b033202f4017805300ce314424d81d51be1019e08c85ad050634d42ab85f280a700e402886e3017900be2f88d77091e122427a802e80a3008c0038eeb1e0a16340458ec7031a00e40cc8cd9017a0ab46328cb9061a314473983cf091900be1c0826e805700ac0be8e33230900ae01180071dd600ac71a8ed11c1e19041d68b648057001c77580230066063401c8391055a406c05e849b091237c42f68e748047001c7758f050b1a022c0178051029200e40c0818900a601a4763802b167a2a640338391230a008c035844d08563cf463086b080d72c341c88a99055a0f842c6806b18ae3184180406b966e029459e9145063610c423f83b5054e034c7a78b150d3a0b5c0f0808919ae03ac58e4067814a3c141f08eeb0b1a022c7ad8239048223d48d08b0904ee2c547ec8b3703ce2cd4044847f08fa0ed459d8d49079e039407589f1061a2c72015c007005e014401c8f0501163bac20381891ff201a41568ec707c2014c65581190b1a04cc015823911ea468413b8fd900ce01ac2f98c6916d60e1419e406b967e0bc45234067800e01a47638eeb1e0a1634029802b234208e413b8241005e04cc0288181007206247fc81c700ce3f143d2897f142e07841da80e90295019e01c82d3041500ae0178137000e01440c08eeb007206240348053057e0524110918500ce09d434f86af00462d9c6f48b5305ae08f45c7802b16f5008e7758ec702323c142c6808b05e2008c2ef86b118d208dc7014069800e00bc1bb805080cf2aac09b8a9880a7001c017805103023bac01c8189057e0524320913b124a246412082d3125a00ac49740519c6a18f431d82c8805f001c4908e3503122a1c0c08acf007204640a48eeb006600bc5718f0305e216b469a80bc805f0afc183802b15ba08f412086b0805703a404281ed0611008e7828e3506ee3b1c1f0808b214216846504007800e)))) (q (q (ReplayFast.packedGroup 6 0x13443ef9071021902ce05880e105de1f6426a85990fbe3234831860f0fc502c68918dc50cba33143f087e30c261f6429a87dc81430abc72a83368137025c61e407586020186186830f0051017e3558c1080270424009405d8dba012e7be83eb0c7613142c28e7d0c8e33646a0844f08263e5c01a80b7072a02cc1c98c5b042e3b42024c3bf010d00ce2e69168805b135c26c8878803700e427884f70036011c0ce808d1f8e007c77480131f7a06540198be920822e7c4dd8b89140e03e41df81ed21ba1a5c0168c4f185a030c8268abd0142441a016c075032a00e482084f109ee2fa41df80f913762e240f6808d140e19fc35f90dd1a0600b404d8a3701b245dc02f8bcd04c20a5c02e8295057201842d88bed044205ac20c81910ce61bf41ab8abd1efe121484d4033807213c427b801b033a026c04680751f8e007c77480131f7a01240198c4f009611dc0588a6517962e4c5e48b7f01e2031a058c0391f7a004c7e3801f1dd2067403a808d0136006c27b84f1009200cc627804b08ee01ac05780b1026a02fc0b880ce817f02c409a80bf019f27cc50280c7140502fe0588039017e2e0c130876103b60a0205fc135007202fc4ca89b9018f07b42b940bf883e44f4785868d0d221a4c68186ad0dae1b6427184a7025a385c095831918160cac17e80bf170e2e2c142851b0d8a3d24124918a817f09841b440b194a62e644fa899b173a107c1df817101e63c2c34686f3092501ae6f782fe809700e46de804b00d6028e0b8816f13a101ae01c876e809729945578bcb172627ec5e489f916fe028c0b6847b077e07b48454033807200cc025806b2076053a035c03901623a3425f80c710f215842ac89ad050e01aa025c04b185a02fa025cfc30812463c09a81ed0095012601c84f109ee006c023819d013601d47e3801f1dd2004c7de80490066031c7e183470812463c09a81ed019e012c05882312032407a067c03909e2463c27b903b029e012e1a384770ae500ce0638032809300e427884f70136023400f8fc7189e45dc02f804b019e19bc024829c819f19cc2c181a30dfa0e6c0e286e11c5e31ec27085ba80bf0ca4200837d041e16a466f404b8096294c4cd8145171d012e01c917700ea04d402585b10cde01245bd8bbb177e07b41a4404b826a01d4339858303461bf40e2865b01a20e6c08e802d07721b8430e8a8f0d1a096c02f8c7b06fa05b415a84d90662081c04a806d05f606a200dc039033a026c04680751f8e007c77480131f7a13dc27886670096313c8bb80cf026a38ec899804901b22dec4d38bbb13ee2efc0f6841f077e048400d8f1b176503464ca89b9137a26d476640cf819e44cc71d40cf80922e3a060c0b70c8d012e01c866709e23f1c00f8ee9018e012a053c9db02da2a1a025cff10181011e334804680931ef403381ce808f19b4063801309ee25e4023803909e245dc33884f71f7a004c0ce8fc7003e3ba4053913d0222185404d808d00ea0e64025804901a23dec09683f303820ad436280cf0c3e03ac52884770ac6163c033913305fe3a4c0c880e717962fa450281710f09039e2f08f2f01f203cc6ca40cf8072007c7bd81c109e213dc7e39177073219c489e81110c2a0ee40678477004e04ac7a4858f0442039c0748d95173227d45cb899b173a107c079812081d30ee409a80e91e5e2f8209ac0f901e229c208ec9c713fe27ac1638a0881d31874797868917aa281477789b881cf2e7c5ac8a7317da14ac5f240cf807204b415a84f122ee13dc7e38f0d01620ec417f84c12266033a068c0391f7a004c0ce8fc7003e3ba402380a70092023404d84f709e2012c8bb8399227a1854068904f20b612ec0738f0d076246e417f8a2f22661ef406740e7804e051a068c61f1c4e03442358dc11f35034678683b11f0237540368f9b06fa17c417f4049807213c433884f70ab2012461e8f43097617c482d851b060101262ad8551022200e400f81951ef604b40e0825306ba1ef46018049099e2dea025c03922ee0e642d38e6d083200e48bb913d086e3d2474a85611c2a3dec55c81c1071602bc12991cb06ba1ef41dc85330095029e04d8039014e44f430185851c4e13c483c8f7b1f71029e01c809b1f8e13c420791770735011e01c819d0136023403a8fc7003e3ba40098fbd008e13c401c8fc71f8613dc51b80c1056a18f430a803901ce03a471f8e371afe034419b85110aa60e0c1ae80b107c628bc0da80a681d30dc41cf40e7881226c41a381ed077603e467c40d19c7e3aec4bb4047807213c40608c6b056a3fcc1ae863b048612fc25e855307e217a42399163002e069c180401389e2004c01c819d013602347e3801f1dd20c5c023822d18c603540d786370c7a155c2ae86391fea073c21b80b11265011e33680c1056a39c4178804718d640ec39284be808f00e451b866d01820ad473882f305e23fc471e80d101ce00cc023878481a3389405840c186b2073c0c7404780fe011c0af80d0808f25c40238a28802700e400f8317018204740ce809b1f8e3ba400980391ef603a4195913d1f8e13c43368e8706ba0e2c75d8d66802700e408e80c1003e0c5c7de819d013602347e38ee900723dec0748329065a007c311866909e238f43368e9d06ba094c2898e9f1cda04d412e82f5110e103c009836702872abc5e6816d13f5) (q (ReplayFast.packedGroup 6 0x88a0a5c0070296098a0bdc17b1576178c55e417b82f62fa423f8bdc82f7178c6c7415f82da0d320aec2191add04fe09f8e3302a5052e7198a6882770abc0e4411b8a7a0a34576407d8c762fcc16f4019862201f400c811b06da39ea08dc07d0c463042008c011023503b6008870081d300440e740d78022035a06dc0110f79033600888a0819700445af40bf802244ca05ec01101d102ce008835a814b00443f2408980222352043c01110ed01ce008858e80bf004430640198c7601f400c805f064e3a1c179876f00260ca42bc836f097e40ec1f886ab00e5017e31d807d0032188c7468b4d08d647443c186290ede017c043833b0026052a043ce8516ee088a03ec01106b20062034c01106b101262a690b880630af400b4019802618ec31180311c4e0dbc00c836100723ab2018c36f0c4618ec1b08013230900661b7801903fa18a45fb871d062a004c1118c372392283200cc623056a304400c8cc906de11cc23882f117ee005c46e81a880330ad46088c0b066a11c446e4001802206040bf819b02f6052408484f109ee13e401880db0032276c57e8a8715fe000403e841f08f6185407485b102b900c60cd810909e213dc27c8be100620ecc5088205005100c627b84f909e22f840bf8ab702f62be45cd8be4803300440c0817f0336052408484f109ee036c0af80310276274450380a501da012423d8615017a033407489f70d3a16c4376801908920fd4044808313e625944a1403189ee13c4084819b0302057c06d817f09f206441328183006201a406586ea806313c4084819b09f206040c8808709ee057c0bf818301da029406d8149088600c2043c4f102fe06040c18109033613dc0af80db1736281a018c6eb0d1a01f420f8031089624e412d80871712097c1788b70810f0fd405982010b8e16fc73980be80d300440a485b1087e03a430a8087140e2fb403480cb17121a34059825b0061060e4e8841f1579032e34d8149014a03b4065413b80fa05246f9868d0d261bcc3778449027600442d880e90c2a03b424c413b802216c40748627157e16cc09d8aa282bf004406d814917d228140ee841f00fa1a4c37784490b6203a43138beb0b662e1c09dc3770165036e06d8265036100064ed8afd15f22bfc03e841f077e03b423d8d090a96000434586f0817b00440c0817b029213c427b84f90c2a03a42d880bd027611dc4ed8afd15f22bfc03e841f077e057607684490dd61ba434d8d031b4d04ee0c0817b021213c427b84f90676006c05e813b1bde04e40ae904305cd057616b89c714e229b453a807d083e3842098cc711aa204c20adc36f15fd055e008835c8297092c41f414580221fdc1a587ce826b16fc2e38f4882670ad41b582fe8243126c1d19147221104761068254822f0e2c30d808a821b0e1c00b40ff9ef604ac0578df081f3085410883a480bb01747df40f388d2208203ac0750051039e0cd901b00eb07cc03a40dfa01a2e5a035c0fd00d5017605a8f9880af137c26c8888809f2fcc606402b8d56347c25d40118056037c418802b0022031c43e81f9110d00ae079802b063a01642c9804f00ae1dbc008836f06e6434c3a986b910f6203432a883100ba21ac60685e90d562b143ed90e10f6101763b7843f07b608a407c402b80b2013c02b876f063a0dbc3368c3d18d611ac68980430056181c441860f10d621fc36390b4809f031c44380570ede031c02784e109be039c7be805d025d039e42f8d1310b5013e1b7804f215a2172027c0570ede004418e836f018e19b4073880f111e217c869804f00ba1d4c3a787b310da1c543678e59023a222c2c1876f0c8e39f43558329024e0aa43ee40e780ae039c02e885c81cf0c742c980570ede0044063866d01fe205c43288750caa013c41d87bb01ce1f8c355864681ff217418e80570ede00441b780c70b12013c810838f0a0621fc2c183570f6221ac07380f985161f6a02bc039002319b4441801106de07bc08686371c4611bc18e90a500b2164c1d4860f10621ec443e8341022e015c8bf885d0fb60ddc07082ed015613dc27c819903360c3424691971ce6103a008c01100b3031c44340118ede0ea418e836f0022016407980ff0e9e1b3c07c833b023a4294418854918261ed208ec83318261eca07cc36f063a016407f83a90cda18dc2c18d5f01f103fe3078c8f21a642d41b284d9105e20cc607883481f3183c1568d23106e222c71190a508ce0c9409940f38cda220a02cc31d07520dbc33683511e8e35f41ba907f06be15442b287db11060ab43078ea10ea6348c12b87b680230c742c9876f055a0ea408c866f06de19b430984df0cb21d4c35e871300220d447a28f471afa0dd483f8c1902220d7c2a885650fb6016469187b71b761c847e98871038e149c71240598c26164c26f86590ea61af43dd8865051236ec10480ff0686099c43a8899087a016474a401190621dbc1d48d650f61002e008800b1c4e25aa078d16b015200d461f85e7003a01e479b40e9818e19ca073c36706460b52026c3e5098a1634026845a816b17c415b80b51f35034667f8488819f21a4063c667110a0de431790810ede3994334883111061f6c2fb834519c61d2a061c16302ce274205fcfe711b102ce10082a6806f3af401b40b18fce02c4059876f2222137c3ec82ef0fb902ce05880b30fba) (ReplayFast.packedGroup 6 0x2f4010800306d602843b782b500f625a4092806d012a028c01b805d01e9028e1af8085185a400204ac36f000600841b58969065201c405e81a901421dbc03d863d0036313c004801d01fa06c40fb8fe7012a03640b689c680e30dbc010800306d6028403d807122da3f1c00f84f7003613e47cb80fd010e0ca400480e50836024e0bd819110d9021e053876e80e302ec1b7802100060dac1af80a10ede0214763814d06de3e5c010800306d602ec1af80851d8e02f4050876f056a0494036900100bb01740c784fa80bb0bec02e8f4100bd019e0a5876e8047080400440218426021c001836b014218f405e81a902f20dbc0338093004600840388130804702f40bc8067044606ac109863d0142000c049810105f60dbc0d4876f03ce008c6c3814d04ee080a049c36f000602843b7809300b208aa049c36f014240043b740678142000c1b580bd042618f40e7836f02f206ac0d490830126019c0fc81ef0396361c3b780a701fa0bbc784850d00bd019e050800306d602f4109863d039e13dc0bc8093035606a484180c706de07cc3b7819f1f7a3afc081806701fe029a033c36f0ede029c194814f01b10166194863d1c6a019a001c05905de000a043c0bd03d1000e0438059056a084c19c80a100063bb410382228007021c02c8213181601ec05e800302f2028a043c0a100f6402c00d80fd1b99016606082b504260ce460580a100f6016404380d300f6028406382b50182096c0ae876f0426302c19c8059010e04bc1b38003021a02d409f880b185a1b6c1238b56810f1dbc15a825b02ba0cec7298087104e01542cd83671ca621bc43a8f7d0c1e469442d40d3a0163c346e640c18182029407880d30182084c605833b01421dbc03d882700aa1f7c3f181e90c1e0482078c0a10ede034c06080a50426302c19d87d90fc6138439a40e989c221ba069c0c70fce0306050828a816b054c05a8aae8147395c27d40a180f600e2011c21303de074431e81a900460724050811f0146390c0d080090446332c7bd853904061c942418250814718f40d481d1042607bc01181c903fe01ec0ec81c08143047c03d82130c7a3b0c15a8c7d03ba2b1c19b8f7b041a353203dc213069e02f403d81ef224e028c6c48ff9006a084c1a78c67023218f478180a1016e01e407540a380f60d3c05e821303de449c7fc81a90d460dbc05480f11f3645aa03dc0bd03520d3c7fc863d036204d408f81cd1996084c1a78c671ff218f47bd811680d30bcc7198d888097012c01c8069018e0df2034c11b0412034c03d810b189e004c01c9017025a01a40748fc7003603f40518f150182450a051c0d9000a050c60680a2828717c47d540e599da03441d84005977e269c5db8a5f13ee001455540d389e20822051c4890761020e0a180a3140e05ac55e404b823608240098039202e04b403480e91f8e006c08580c701ca03f4069804b1e2a0e5c27c84190ede020c85e87d281072eb45d48ba71552267c5d2847b0105034e1b78069041200e4074801b01fa046c069876e841301a401c811b227a1dbc07482090c8a38d47ff420585f608141be4209841201a4108c36f1419083670f8e2684133ad408d4199825a444c69980ac80a733f42f2806f02de014c8db406f80de33f20c7c1992391046e034820900721dbc0c780e9185a046a104c18f06de46120c7c0e900d2417c07480390ede063c104820b81fa006a0c7c0e90072082c48e89d71c6a083408184f1031d0836074820b051e275a105c0e900721dbc0b1801b01fa040c4e789151c6a1842104c16702da29fa085c10b003504860908b4a840f02f40bc4205a1de22020f8c5b103e1024e049888082ff05fc4404135826a2202101c2f91101047608e88808093012444042018b623fb2038c071110107ee83d888083f342e444041ad835a220208fc11f110107de1aa888082bf057c44041f59f1a22020f9c269110100be2d8802e83df42cc44041eba35a22020f4ccd31101079e8d4888083c7116444041e19c8a22020efc625110107766c8888083b7345444041d98e6622020eac5711101074e230888083a33e2c44041cf99f622020e5cf5d110107267ab8880838f19c444041c58b8a22020dac5c1110106c62df8880835f16f444041ab8b4222020d4c5811101069e2bf8880834715ec440419f853e22020cdc5cd1101066622e888082f3115444040738b6201ca0aac5cf110104360868e52824304840aa84350fbe1dbc23584e107a61fc2090c12102ab031c3f341218ede137c3ee4031857600c2079c0f30955034e5d58aab01a605543a18b28809b114c090400f801e013203dc17900f502b623980ac82bf16340cc400389e2000a09dc183041501961bb8064816b05bc0af40a1869e028204ec34f0275002e31d800a805741c40154051816a0142019c09d0065020e04183e88333003c151404b898a012c0e941319d3613ea01bc149006d04366ec81308137127404d408f98be010c0864065818e00e406b82ad054a308c65c84f700ca075469a8c1a80cf023c033419783fe08720c6c5570abe34a2049c093062501ae10b821b00f9011e009806b008d06262ac856103b231da0c2c039214a035a0c1c48b01ad030e05987a102ad0286109863d1c4602840d98d34814f413406180a6817b16c405e415d82ba354419c417f88aa))) (q (q (ReplayFast.packedGroup 6 0x39044a2822302fe40cc0e281af0012421c818401d96d63b7c27b84e90c81005e00b80bc80331234880848e802f031c06b80e10072046418882331eb2147409d4011800e003e002812c801b17940b791b6800b0dbc007800d09f2001c008800d000a071c0d3864703f624042398f39000604a2002c00b001a3f1c7cb80110c5e0e5c002804b214a001c78a876f025e04f2002c00d000e3ddc78a8fc71f2e0e5c00587430022049c0188017038e13dc00d900b02ae036c01b83c710ba00ac5df80f70816020489c81ed000a11dc34040058762001200bc00700163e5c0068fc7214a0ec4786874309ee024a00ac0830edd004600b8007001a3ddc06380150096004478680bd0c760dbc00c8e231a96384c6328051060212e40598d8504fa0df200ac00d002e3f1c00a8007001607c409380111e1a02f41b7801909ee3e5c01883b1119600160038f771e2a3c343a182e3032205ec06c8089103a0d2c0024015802e001c092800d1f8e004478680bd09f2005400c8f39013a00fa00bc0bd01da004600680bd214a082c831400d8c760034852846b009641c415a8007024a004404d83ef2396051a008c00d08d600441b784ba80230034852804b2186017c8388007031232a2006c0c7030a0034003803b0022436480b807d0095005632384c50616452c2074011830a0dbc003800b001a00ac6a8400d818e06143b78071001a003e0638184801b003417b82f301f6002c00380af1dda36f41118097004a00740228f97018e00441b5804b02520b8c172806b019600cc0dd8205001e3d42008c0071dda025c0638dbd1f2e002c1118045087a003417d801d015e0bdc179835f0c76005456391c91e6e450c0df871707fa12ec0f58003013a01b42c885e9005e18b44bc8527002204bc3b74011819a16d43918bfb0162197c0088158802b001c7768097018e0df41af80fb0109003607d876f0016001c0578eed1b7a088c04b801d008a3e5c00688dd00da302c0378f37048e3552006c0070ede450c029400b801a002c05e400d8c5e06140208015001a075401d800b0c76005c00e8d531906068c02f804f08d6382a027c1d5001a005c00e8d530082320c0da8025002a07840eb8f2c808300340ea803b06de3e5c027401783aa07840bc800d00160dbc20b8c0f1d3213ea006c36f2075002e02a800b031640ea005c0170232003476f84a307d6015404d863b01da36f415683111c9a453c6a5800b06020ca48b980b2802f00340628017001a128c1f580550136012c0918dbd024e3b7c31d8f9708f2006471a912106be021200bc4f3001b015c02a8097181a006482d85f10446113c81d91c907d602b47cb81c7013618ec0068c2900da005c0cc804112f2169c02e843b0a3a0c0407d82111b0a453a006c055012e40ec1f5809b001a03b486c400d801a015c02a809700320fac11180ad089e071c740807912f20176039853880af015404b8c0d0032416c2f885e90446113c81d91c907d602b47cb8d0b00963ad4740806d02461dbc02b810f01c635540d080a305f9015e22b822712fa065a02ac057009619a4852818500aa001a02bc05702463a0c81d8181036e11e202bc007024a0fac27c84f10032303c7a18e810d9604cc74240559e1a001c7bb81190cd20fac7268d4b09f2002c19480cb22260df410786ca807f012c6e68133017e008a01ec12d000d00de06f885c801300247a5803d03d5001e1b7800706de1dbc053803f1f8e007c07e8ee9006e38cc1b780550ede059c03f4037807e00dc07e8e331f8e007c7748056806f00dc3b7836f014d00de01f80371c6a3bd402bc4f1146d01560ad803f00aa082c063803f1f8e007c02a88d702fa00dc3b78119055a015c8528e93086600b202dc0c70ede02f40ed802d805a03a444e4057823200fc01b916280ab00fc2788007010d00de02b892300aa18e42f7863d007e00dc07e810900c500de31e804b0bda1dbc7de819d011a00dc484816d1225015e31e863b0c7200fc3b781a5022a044c02b836f1271015e31d863d0ede015c2708b611086408c0ce808d16f9015601f876f00aa24dc491816502c2243c0be891a80ab00fc3b7805502d2059c0b1891702fa242a02ac03f0ede247c0b78171122605f4484403f8ede00fc1b7919a807f1dbc01f8055012e053202ac03f0ede13a40a6403f8ede00fc71980550ede00fc719809704550156274822a807f38d41b78262806f1adc08c8f0705f60632010c0dd019d006e0e38002801300fc2128f4a800700dc0108003018e02843b7807b00360ca402e800909b203a2004c06700f60284063800306d6008401b801b065225a41af811100ba1dbc0048cc50eaa1a9402a805b02ea05cc064819500e30dbc8004055814a0d2c02a87d08013019c03d80a1018e000c1b58021006e006c194835f00ba05146d8874f195a019c01b8021014201ec001836b0036044419489690c7a02f41b7807102be04ac75a80af016e170c8058fc7003e002409b80d101e6207a038c1a919461dbc109863d07e604746e88f152001019e001801b06520dbc5e1405d802222743b7836f005a2f0a00dc02100060dac050876f00f618f41b7801b1c6a45b4033401b829a006c07e80a6806f01c41b780bd03520084001836b01421dbc31e803718d612f425f84730ab2087c0f286c3010d00de1b78f9700e2) (ReplayFast.packedGroup 5 0x4471980050019001e000800700021dbc00c800506de002400680a91c66041c095400d80021dbc006800f00ee2832006c00300021dbc01d8eeb02560214057800c80130064000800902fa00ec7d4813322390026001800100320dbc3b7800901ee02641b58177010500267bb84f709f2000c79c8001003e0064063836f017a00140ef800906520054095804303ea036400080c7000a00b43b7401580023dec89e8003016e009c04580db037a2dec06c907501210026000801906de001415a876f00120ccc70b80af0105002627c80031e7200047e3801906de001415a913d0ede055c08c80091e1a02bc7498e230256016c6bf8d67179a2364010400980020052001c0030002004460180090046006a004c0010026004400186d5000a0164004836f0ede028c007cdd12001002600080130022000c36a80590ede01a403840038002001c00480030002003a009c001000d002600b80090002001c00883291e1a0d3c0098dcc8033000400840178002005c1a78010802f00140258ff5002e3be461681051b9a0ca40008c2d0ede0dbc11540178002001c0258ff5001200041948019006a00ec00b4019825603ac057904b1e75005e1b7800100de1dba004c0010ede1274004804b000a001c06a80ff065200d401d804706de01ba004c001069e429401e40018072046415680c701ae0384000849d06223d64316851d1a01000600480c7030602cc0008247002d000600480c7030602cc06b8001093602f424f81e709e613dc1b78039003207e416882db037202ac1318029030e027a00cc55f01f1005e06380d70002126c27984f701c2060c00280390232005c00c848f1c2617b4030826d1f4a1b4200bc009018e060c05980d70002126c05e849f03ce13cc27b81a906de03840028039055a04640a484810aae15740aa8017003a02a48a689f10a3a249449689111232243449380ef2325007606380d7001200e405c851d05a604ea00bc0e1055a01d481481e30da1000600480c7030602cc05e80d701c200e409c8027002e00742288065000205fc368400181c20ab408c8e4701ce384c02680011d8e064a00ec02701c212242368151027206a400282ad023201240fc81ad0ab2066c1d082231c8e039c709804d1db600040c940178012031c0c180b301ae009c070848908da05442468139017a06a41b78039055a0b4416d8247036634040e1808f04c5002601c8009023200140638183002e13dc2749185141a05041364017807200246a580bd018e035c01c82ad00120b9c17181fd061e074c070848d03fa088c1d3901a801300e41568119000a031c06b818301c2005c00e80270272)) (q (ReplayFast.packedGroup 2 0x3ddc00980030002001c89e800902ae032c18882b11c9a0dec4bc400980020dbc0018005000e00446018d4b01ee036c5bd84cf038d00161b7801300060004004800500763bac6a8800b025602dc05480c314190026000800700260044001836b1806055c0618e4d0d5638cc006400580021dbc80080010026) (ReplayFast.packedGroup 0 0x13000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23189 : (runProg 6 (evenMask 217) (s23189,get4 s23189 0) p23189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u14 := (R (R (R (R (R Z4828 u32 32) u42 42) u78 78) u96 96) u106 106)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s23189 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5275 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z7018 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1959,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z5613 u32 32) u42 42) u96 96) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,Z7179,Z1176,Z1176⟩,Z2217,Z3355⟩,⟨⟨(R u68 Z581 68),Z5836,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z7393 u46 46),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2576,Z3739⟩,⟨⟨Z739,Z6788,Z739,Z739⟩,⟨(R u65 Z1689 65),(R Z7663 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2783 117),Z4999⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5373 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,Z7057,Z1076,Z1076⟩,Z1995,(R u128 Z3090 128)⟩,⟨⟨Z387,(R (R Z5641 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z7223 u46 46),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u112 Z2285 112),Z3430⟩,⟨⟨Z640,(R Z6280 u46 46),Z640,Z640⟩,⟨Z1471,Z7444,Z1471,Z1471⟩,(R (R u115 (R Z2660 u113 113) 115) u123 123),Z3823⟩,⟨⟨(R u65 Z840 65),Z6840,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u3 3),(R Z7728 u46 46),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2835 117),Z5028⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5533,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,Z7080,Z1116,Z1116⟩,Z2046,(R Z3180 u64 64)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5671 u42 42) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1290,(R Z7290 u111 111),Z1290,Z1290⟩,Z2346,Z3550⟩,⟨⟨(R u14 Z664 14),Z6725,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u14 Z1508 14),(R Z7486 u111 111),(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u53 Z2721 53),Z3875⟩,⟨⟨(R Z914 u66 66),Z6885,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1837 4),Z7761,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u128 Z2896 128),Z5134⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5590 u32 32) u96 96),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1137,(R Z7134 u111 111),Z1137,Z1137⟩,(R u112 Z2073 112),Z3237⟩,⟨⟨(R u91 Z538 91),(R (R Z5757 u42 42) u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1336,Z7343,Z1336,Z1336⟩,Z2421,Z3651⟩,⟨⟨Z717,(R Z6760 u46 46),Z717,Z717⟩,⟨Z1567,Z7576,Z1567,Z1567⟩,(R u117 Z2751 117),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),Z6936,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),(R Z7833 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2927 57),(R (R Z5243 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5340 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R Z7032 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1969,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5617 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1180,(R Z7185 u111 111),Z1180,Z1180⟩,(R (R Z2238 u111 111) u123 123),Z3375⟩,⟨⟨(R u68 Z589 68),Z6040,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z7407 u46 46),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2598,Z3756⟩,⟨⟨Z748,(R Z6802 u46 46),Z748,Z748⟩,⟨(R u65 Z1700 65),(R (R Z7682 u46 46) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2787 117),Z5004⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5381 u42 42) u106 106),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1093,(R Z7064 u46 46),Z1093,Z1093⟩,Z2010,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5649 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z7248,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2316 u46 46),Z3471⟩,⟨⟨(R Z646 u78 78),Z6453,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1476,(R Z7449 u46 46),Z1476,Z1476⟩,Z2677,Z3829⟩,⟨⟨(R Z859 u113 113),(R Z6845 u111 111),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1802,Z7736,Z1802,Z1802⟩,(R u117 (R u115 Z2845 115) 117),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5545 u42 42) u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1120,Z7108,Z1120,Z1120⟩,(R Z2055 u48 48),(R u128 Z3196 128)⟩,⟨⟨Z493,(R (R Z5713 u42 42) u106 106),Z493,Z493⟩,⟨Z1305,Z7298,Z1305,Z1305⟩,Z2382,Z3585⟩,⟨⟨Z705,Z6736,Z705,Z705⟩,⟨Z1518,(R Z7508 u46 46),Z1518,Z1518⟩,(R u53 Z2729 53),Z3879⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z6898 u111 111),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u68 Z1853 68),(R Z7783 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2903 128),Z5157⟩⟩,⟨⟨⟨Z327,(R (R Z5597 u32 32) u96 96),Z327,Z327⟩,⟨Z1155,(R Z7148 u46 46),Z1155,Z1155⟩,(R u57 Z2095 57),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u4 Z551 4),(R (R Z5764 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,Z7357,Z1340,Z1340⟩,(R u128 (R u112 Z2492 112) 128),Z3689⟩,⟨⟨Z721,Z6768,Z721,Z721⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z7594 u111 111),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u53 Z2755 53),Z4978⟩,⟨⟨(R u4 Z984 4),(R Z6943 u111 111),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R (R Z7843 u46 46) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2933 121),(R (R Z5248 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5344 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z7044,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1973,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z5623 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1195,Z7192,Z1195,Z1195⟩,Z2242,Z3388⟩,⟨⟨Z599,(R Z6156 u46 46),Z599,Z599⟩,⟨(R u91 Z1424 91),Z7425,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2608 u113 113),Z3776⟩,⟨⟨(R Z756 u111 111),Z6819,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z7694 u111 111),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,Z2806,Z5011⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,Z7070,Z1104,Z1104⟩,(R Z2024 u111 111),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5653 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z7262 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2321,Z3501⟩,⟨⟨(R Z650 u78 78),(R Z6556 u46 46),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1487,(R Z7458 u111 111),Z1487,Z1487⟩,(R u115 Z2694 115),Z3858⟩,⟨⟨Z894,(R Z6859 u46 46),Z894,Z894⟩,⟨(R Z1813 u67 67),Z7743,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2859,(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z5557,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1124,Z7123,Z1124,Z1124⟩,Z2059,(R u128 Z3200 128)⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z5721,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1325,(R Z7304 u111 111),Z1325,Z1325⟩,Z2413,Z3594⟩,⟨⟨Z709,Z6742,Z709,Z709⟩,⟨Z1533,(R Z7518 u46 46),Z1533,Z1533⟩,(R u117 Z2737 117),Z3883⟩,⟨⟨(R u91 Z948 91),(R Z6913 u46 46),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),Z7803,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2914 57),Z5200⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z5602 u32 32) u96 96),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1161,(R Z7163 u46 46),Z1161,Z1161⟩,(R u121 Z2126 121),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R u4 Z560 4),(R (R Z5785 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1372 91),(R Z7366 u46 46),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u128 (R u112 Z2496 112) 128),Z3725⟩,⟨⟨Z725,(R Z6775 u46 46),Z725,Z725⟩,⟨Z1593,(R (R Z7627 u46 46) u111 111),Z1593,Z1593⟩,(R u53 Z2759 53),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),Z6976,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u117 Z1917 117),(R u121 Z2944 121),(R (R Z5258 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5350 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R Z7050 u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1977,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z5629 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R Z7198 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2268 u42 42) u48 48),Z3424⟩,⟨⟨Z615,(R Z6220 u46 46),Z615,Z615⟩,⟨Z1447,Z7434,Z1447,Z1447⟩,(R u115 Z2645 115),Z3799⟩,⟨⟨(R u112 Z791 112),Z6829,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1761 u66 66),(R Z7719 u46 46),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2820 53),(R (R Z5019 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5517 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,Z7076,Z1110,Z1110⟩,(R Z2028 u111 111),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z436,(R (R Z5663 u42 42) u106 106),Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7280 u111 111),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2339,Z3531⟩,⟨⟨(R u14 Z657 14),(R (R Z6692 u46 46) u111 111),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1499,(R Z7476 u111 111),Z1499,Z1499⟩,(R u115 Z2699 115),Z3866⟩,⟨⟨Z901,(R Z6874 u46 46),Z901,Z901⟩,⟨(R u4 Z1831 4),Z7754,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2883 u64 64),(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,Z5585,Z281,Z281⟩,⟨Z1128,Z7129,Z1128,Z1128⟩,Z2066,(R Z3232 u64 64)⟩,⟨⟨(R u91 Z529 91),Z5729,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1330,Z7333,Z1330,Z1330⟩,Z2417,Z3613⟩,⟨⟨Z713,Z6746,Z713,Z713⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7561 u46 46) u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2744 117),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u115 (R u91 Z958 91) 115),Z6923,(R u115 (R u91 Z958 91) 115),(R u115 (R u91 Z958 91) 115)⟩,⟨Z1871,(R (R Z7812 u46 46) u111 111),Z1871,Z1871⟩,(R u57 Z2920 57),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5607 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,(R Z7170 u111 111),Z1169,Z1169⟩,Z2194,Z3341⟩,⟨⟨(R u4 Z566 4),Z5795,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),(R Z7384 u46 46),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u128 (R u112 Z2500 112) 128),Z3733⟩,⟨⟨Z733,Z6782,Z733,Z733⟩,⟨(R u91 Z1597 91),Z7647,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2763 53),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z6998 u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z1945 u46 46),(R u57 Z2948 57),Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5276 u42 42) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z7023 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1962,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,Z7181,Z1177,Z1177⟩,Z2224,Z3357⟩,⟨⟨(R u68 Z583 68),Z5837,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z7395 u111 111),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2581,Z3741⟩,⟨⟨Z742,(R Z6789 u46 46),Z742,Z742⟩,⟨(R u65 Z1692 65),(R Z7674 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2784 117),Z5000⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5376 u42 42) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,Z7058,Z1087,Z1087⟩,Z2001,(R u128 Z3091 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z5642 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R Z7234 u46 46),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u112 Z2287 112),Z3456⟩,⟨⟨Z641,(R Z6284 u111 111),Z641,Z641⟩,⟨Z1472,Z7445,Z1472,Z1472⟩,(R (R u115 (R Z2661 u113 113) 115) u123 123),Z3826⟩,⟨⟨(R u65 Z843 65),Z6842,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z7730 u111 111),Z1796,Z1796⟩,(R u117 Z2836 117),Z5035⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5534,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1117,(R Z7091 u46 46),Z1117,Z1117⟩,(R Z2051 u48 48),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5683,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1299,Z7295,Z1299,Z1299⟩,(R Z2347 u111 111),Z3581⟩,⟨⟨(R u14 Z666 14),(R Z6727 u46 46),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1509,(R Z7497 u46 46),Z1509,Z1509⟩,(R u53 Z2724 53),Z3876⟩,⟨⟨(R Z915 u66 66),Z6886,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1838 4),(R (R Z7763 u46 46) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2898,(R (R Z5149 u42 42) u106 106)⟩⟩,⟨⟨⟨Z316,(R (R Z5594 u32 32) u96 96),Z316,Z316⟩,⟨Z1146,Z7135,Z1146,Z1146⟩,(R u112 Z2076 112),(R u128 Z3246 128)⟩,⟨⟨(R Z541 u67 67),(R (R Z5758 u42 42) u106 106),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1337,(R Z7349 u46 46),Z1337,Z1337⟩,(R Z2423 u48 48),Z3671⟩,⟨⟨Z718,Z6762,Z718,Z718⟩,⟨Z1568,(R Z7584 u46 46),Z1568,Z1568⟩,(R u117 (R Z2752 u113 113) 117),(R (R Z4927 u42 42) u106 106)⟩,⟨⟨(R u4 Z978 4),Z6937,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z7835,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2928 57),(R (R Z5244 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5341 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z7038,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1970,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5619 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,Z7186,Z1181,Z1181⟩,(R Z2239 u123 123),Z3382⟩,⟨⟨(R u68 Z590 68),Z6068,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z7413,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2599,Z3757⟩,⟨⟨(R Z753 u111 111),(R Z6803 u111 111),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1703 65),(R Z7683 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2788 117),Z5008⟩⟩,⟨⟨⟨Z175,Z5393,Z175,Z175⟩,⟨Z1098,(R Z7065 u111 111),Z1098,Z1098⟩,Z2013,Z3098⟩,⟨⟨(R u65 Z421 65),(R (R Z5650 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z7253 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2318 u46 46),Z3472⟩,⟨⟨(R Z647 u78 78),(R Z6477 u46 46),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1479,(R Z7450 u111 111),Z1479,Z1479⟩,(R Z2690 u51 51),Z3830⟩,⟨⟨Z864,Z6846,Z864,Z864⟩,⟨(R u115 Z1803 115),(R Z7737 u46 46),(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R u117 Z2846 117),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5547 u42 42) u106 106),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1121,(R Z7114 u46 46),Z1121,Z1121⟩,(R Z2056 u48 48),(R u128 Z3197 128)⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z5715 u42 42) u106 106),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1316,Z7301,Z1316,Z1316⟩,(R u112 Z2388 112),Z3586⟩,⟨⟨Z706,Z6737,Z706,Z706⟩,⟨(R u14 Z1519 14),(R Z7509 u111 111),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u53 Z2732 53),Z3880⟩,⟨⟨(R (R (R Z942 u3 3) u27 27) u51 51),Z6901,(R (R (R Z942 u3 3) u27 27) u51 51),(R (R (R Z942 u3 3) u27 27) u51 51)⟩,⟨(R u68 Z1854 68),(R Z7787 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2904,Z5164⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u106 106),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1157,(R Z7154 u46 46),Z1157,Z1157⟩,(R u121 Z2121 121),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z5765 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1368 91),(R Z7358 u46 46),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u112 Z2493 112),Z3691⟩,⟨⟨Z722,Z6769,Z722,Z722⟩,⟨(R u91 Z1590 91),(R Z7601 u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2756 53),(R (R Z4979 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z6955 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),(R Z7844 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2934 121),Z5249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5346 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z7046,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1974,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5624 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1198,Z7193,Z1198,Z1198⟩,(R (R Z2264 u42 42) u48 48),Z3390⟩,⟨⟨(R u14 Z602 14),Z6172,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1429 91),Z7428,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2609 u113 113),Z3778⟩,⟨⟨(R Z757 u111 111),Z6823,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1744,(R Z7701 u46 46),Z1744,Z1744⟩,(R u53 Z2808 53),(R (R Z5012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5512 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,Z7071,Z1105,Z1105⟩,(R Z2025 u111 111),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z428 65),Z5657,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z7268 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2326,Z3503⟩,⟨⟨(R u14 Z653 14),(R Z6560 u111 111),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1495,(R Z7464 u46 46),Z1495,Z1495⟩,(R u115 Z2696 115),Z3859⟩,⟨⟨Z895,(R Z6865 u46 46),Z895,Z895⟩,⟨Z1818,(R Z7744 u46 46),Z1818,Z1818⟩,Z2878,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5558,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1125,(R Z7124 u46 46),Z1125,Z1125⟩,(R u112 Z2061 112),Z3203⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z5722,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1326,Z7305,Z1326,Z1326⟩,Z2414,Z3595⟩,⟨⟨Z710,Z6743,Z710,Z710⟩,⟨Z1535,(R Z7527 u46 46),Z1535,Z1535⟩,(R u117 Z2740 117),Z3884⟩,⟨⟨(R u115 (R u91 Z952 91) 115),(R Z6914 u111 111),(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨(R u68 Z1862 68),Z7806,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2916 57),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z333 u67 67),(R (R Z5604 u32 32) u96 96),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1163,(R Z7164 u111 111),Z1163,Z1163⟩,(R u121 Z2128 121),(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z5787 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1373 91),(R Z7367 u111 111),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u128 (R u112 Z2497 112) 128),Z3727⟩,⟨⟨Z729,(R Z6776 u111 111),Z729,Z729⟩,⟨Z1594,(R Z7639 u46 46),Z1594,Z1594⟩,(R u53 Z2760 53),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z6978 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1919,(R (R u121 (R Z2945 u113 113) 121) u123 123),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5351 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u117 Z1065 117),Z7051,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1982,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R Z5630 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1212,(R Z7199 u111 111),Z1212,Z1212⟩,(R u112 Z2273 112),Z3425⟩,⟨⟨Z637,(R Z6224 u111 111),Z637,Z637⟩,⟨Z1450,Z7439,Z1450,Z1450⟩,(R u115 Z2646 115),Z3801⟩,⟨⟨(R u112 Z793 112),(R Z6835 u46 46),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7720 u111 111),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u53 Z2821 53),(R (R Z5020 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5518 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,Z7077,Z1113,Z1113⟩,(R Z2029 u111 111),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z440,(R (R Z5666 u42 42) u106 106),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z7283 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2342 u111 111),Z3538⟩,⟨⟨(R u14 Z658 14),Z6716,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1500,(R Z7479 u46 46),Z1500,Z1500⟩,(R u115 Z2700 115),Z3868⟩,⟨⟨Z908,(R (R Z6878 u46 46) u111 111),Z908,Z908⟩,⟨(R u4 Z1833 4),(R Z7755 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 Z2890 128),(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨Z301,(R (R Z5587 u32 32) u96 96),Z301,Z301⟩,⟨Z1129,Z7131,Z1129,Z1129⟩,(R u112 Z2067 112),(R Z3233 u64 64)⟩,⟨⟨(R u91 Z531 91),Z5730,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1331,Z7337,Z1331,Z1331⟩,Z2418,Z3620⟩,⟨⟨Z714,Z6749,Z714,Z714⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7562 u46 46),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u117 Z2745 117),Z4912⟩,⟨⟨(R u115 (R u91 Z961 91) 115),(R Z6928 u46 46),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨(R u53 Z1874 53),(R Z7819 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2921 57),(R (R (R (R Z5237 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,Z7173,Z1172,Z1172⟩,Z2196,Z3351⟩,⟨⟨(R u68 Z574 68),Z5806,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),(R Z7385 u111 111),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u112 (R Z2502 u111 111) 112),Z3735⟩,⟨⟨Z734,Z6783,Z734,Z734⟩,⟨(R u91 Z1598 91),(R Z7648 u46 46),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u117 Z2780 117),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z7005 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z1948 u46 46),(R u57 Z2950 57),(R (R Z5268 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5327 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z7027 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1963,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,Z7182,Z1178,Z1178⟩,Z2230,Z3359⟩,⟨⟨(R u68 Z586 68),Z5981,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z7400,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2582,Z3750⟩,⟨⟨Z743,(R Z6790 u111 111),Z743,Z743⟩,⟨(R u65 Z1694 65),(R Z7675 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2785 117),(R (R Z5002 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5378 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,Z7062,Z1088,Z1088⟩,Z2007,Z3094⟩,⟨⟨(R u1 Z398 1),(R (R Z5647 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z7235 u111 111),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2292 u106 106),Z3465⟩,⟨⟨Z644,(R Z6336 u46 46),Z644,Z644⟩,⟨Z1473,Z7447,Z1473,Z1473⟩,(R (R u115 (R Z2665 u113 113) 115) u123 123),Z3827⟩,⟨⟨(R u65 Z845 65),Z6843,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u115 Z1797 115),Z7733,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R u117 (R u115 Z2843 115) 117),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,Z5540,Z225,Z225⟩,⟨Z1118,Z7097,Z1118,Z1118⟩,(R Z2052 u48 48),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z5696,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1300,Z7296,Z1300,Z1300⟩,(R u112 Z2376 112),Z3582⟩,⟨⟨(R u14 Z669 14),Z6732,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1510 14),Z7499,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u53 Z2725 53),Z3877⟩,⟨⟨(R Z916 u66 66),Z6891,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1848 68),(R Z7764 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 Z2899 128),(R (R Z5153 u42 42) u106 106)⟩⟩,⟨⟨⟨Z321,(R (R Z5595 u32 32) u96 96),Z321,Z321⟩,⟨Z1151,(R Z7141 u46 46),Z1151,Z1151⟩,Z2079,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z546,(R (R Z5760 u42 42) u106 106),Z546,Z546⟩,⟨Z1338,Z7353,Z1338,Z1338⟩,(R Z2426 u48 48),Z3675⟩,⟨⟨Z719,Z6764,Z719,Z719⟩,⟨Z1569,Z7586,Z1569,Z1569⟩,Z2753,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z6940,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R (R Z7837 u46 46) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2929 57),(R (R Z5245 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z7042,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1971,(R Z2998 u106 106)⟩,⟨⟨(R u68 Z365 68),(R (R Z5621 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z7190,Z1182,Z1182⟩,(R (R Z2240 u111 111) u123 123),Z3385⟩,⟨⟨(R u68 Z592 68),(R Z6088 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1422 91),(R Z7419 u46 46),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2601,Z3763⟩,⟨⟨(R Z754 u111 111),Z6808,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1706 u113 113),(R Z7685 u111 111),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u117 Z2789 117),Z5009⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5413,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,Z7066,Z1100,Z1100⟩,Z2016,(R Z3102 u123 123)⟩,⟨⟨(R u65 Z422 65),(R (R Z5651 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7254 u111 111),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R Z2319 u46 46),Z3489⟩,⟨⟨(R Z648 u78 78),(R Z6480 u46 46),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1481,Z7451,Z1481,Z1481⟩,Z2692,Z3837⟩,⟨⟨Z882,(R Z6852 u46 46),Z882,Z882⟩,⟨(R u115 Z1805 115),(R Z7738 u111 111),(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u117 Z2847 117),(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R Z5548 u42 42) u106 106),Z264,Z264⟩,⟨Z1122,(R Z7115 u111 111),Z1122,Z1122⟩,Z2057,(R u128 Z3198 128)⟩,⟨⟨(R Z515 u3 3),(R (R Z5716 u42 42) u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1317,Z7302,Z1317,Z1317⟩,(R (R Z2399 u78 78) u106 106),Z3589⟩,⟨⟨Z707,Z6738,Z707,Z707⟩,⟨(R u14 Z1520 14),Z7510,(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u53 Z2735 53),Z3881⟩,⟨⟨(R u91 Z945 91),Z6902,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),(R (R Z7791 u46 46) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u128 Z2905 128),Z5171⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z5599 u32 32) u96 96),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1158,(R Z7159 u46 46),Z1158,Z1158⟩,(R u121 Z2123 121),(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z5767 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1369 91),(R Z7359 u111 111),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u128 (R u112 Z2494 112) 128),Z3692⟩,⟨⟨Z723,Z6773,Z723,Z723⟩,⟨(R u91 Z1591 91),(R Z7619 u46 46),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u53 Z2757 53),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),(R Z6967 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R (R Z7849 u46 46) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2940 121),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5348 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z7048,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1975,Z3052⟩,⟨⟨(R u68 Z372 68),(R (R Z5626 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),Z7196,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2266 u42 42),Z3413⟩,⟨⟨(R u14 Z603 14),Z6196,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u91 Z1430 91),(R Z7430 u46 46),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2610 u113 113),Z3780⟩,⟨⟨Z758,(R Z6825 u46 46),Z758,Z758⟩,⟨Z1750,(R Z7702 u111 111),Z1750,Z1750⟩,(R u53 Z2809 53),(R (R Z5017 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5513 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,Z7072,Z1107,Z1107⟩,Z2026,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z430 65),Z5659,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7274 u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2328,Z3505⟩,⟨⟨(R u14 Z654 14),(R Z6588 u46 46),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1496,(R Z7470 u46 46),Z1496,Z1496⟩,(R u115 Z2697 115),Z3860⟩,⟨⟨Z897,(R Z6870 u46 46),Z897,Z897⟩,⟨(R u4 Z1825 4),(R Z7745 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2880 u64 64),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5565,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1126,(R Z7125 u111 111),Z1126,Z1126⟩,(R u112 Z2064 112),Z3209⟩,⟨⟨Z523,Z5723,Z523,Z523⟩,⟨Z1327,(R Z7316 u46 46),Z1327,Z1327⟩,Z2415,Z3596⟩,⟨⟨Z711,(R Z6744 u46 46),Z711,Z711⟩,⟨Z1544,(R Z7528 u111 111),Z1544,Z1544⟩,(R u117 Z2741 117),Z3885⟩,⟨⟨(R u91 Z954 91),Z6917,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),(R Z7808 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2917 57),(R (R Z5225 u42 42) u106 106)⟩⟩,⟨⟨⟨Z334,(R (R Z5605 u32 32) u96 96),Z334,Z334⟩,⟨Z1164,(R (R Z7167 u46 46) u111 111),Z1164,Z1164⟩,(R Z2131 u106 106),Z3331⟩,⟨⟨(R u4 Z563 4),Z5793,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1375 91),(R Z7373 u46 46),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u112 Z2498 112),Z3729⟩,⟨⟨Z731,Z6777,Z731,Z731⟩,⟨Z1595,(R Z7640 u111 111),Z1595,Z1595⟩,(R u53 Z2761 53),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z6988 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1924,Z2946,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z5364,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z7053,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1984,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z5631 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,Z7200,Z1221,Z1221⟩,(R u112 Z2274 112),Z3427⟩,⟨⟨Z638,Z6256,Z638,Z638⟩,⟨Z1469,(R Z7440 u46 46),Z1469,Z1469⟩,(R u115 Z2649 115),Z3806⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6836 u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7723 u46 46),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u53 Z2822 53),Z5021⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5519 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,(R Z7078 u46 46),Z1114,Z1114⟩,Z2030,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z5668 u42 42) u106 106),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z7287 u46 46) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2344 u111 111),Z3540⟩,⟨⟨(R u14 Z660 14),Z6719,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1506 14),(R (R Z7483 u46 46) u111 111),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u115 Z2701 115),Z3873⟩,⟨⟨(R Z911 u66 66),(R Z6879 u46 46),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1834 4),(R Z7756 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u128 Z2893 128),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R (R (R Z5588 u32 32) u42 42) u96 96) u106 106),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1134,Z7132,Z1134,Z1134⟩,(R u112 Z2070 112),(R Z3234 u64 64)⟩,⟨⟨Z532,Z5731,Z532,Z532⟩,⟨Z1334,(R Z7339 u46 46),Z1334,Z1334⟩,Z2419,Z3637⟩,⟨⟨Z715,Z6754,Z715,Z715⟩,⟨(R (R Z1552 u78 78) u96 96),Z7567,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u117 Z2749 117),Z4913⟩,⟨⟨Z970,(R Z6929 u111 111),Z970,Z970⟩,⟨(R u53 Z1879 53),(R Z7823 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2922 57),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R (R (R Z5609 u32 32) u42 42) u96 96) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1173,Z7176,Z1173,Z1173⟩,Z2198,Z3352⟩,⟨⟨(R u68 Z577 68),Z5815,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z7388 u46 46),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u57 (R u53 Z2512 53) 57),Z3737⟩,⟨⟨Z736,Z6784,Z736,Z736⟩,⟨(R Z1603 u96 96),(R Z7649 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2781 117),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z7006 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1954,(R u57 Z2951 57),(R (R Z5269 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5336,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z7031 u46 46) u111 111),Z1023,Z1023⟩,Z1966,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1179,(R Z7184 u46 46),Z1179,Z1179⟩,(R (R Z2236 u111 111) u123 123),Z3373⟩,⟨⟨(R u68 Z587 68),(R Z6016 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z7401,Z1394,Z1394⟩,Z2597,Z3753⟩,⟨⟨Z745,Z6791,Z745,Z745⟩,⟨(R u65 Z1698 65),(R Z7678 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2786 117),Z5003⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5379 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,Z7063,Z1090,Z1090⟩,Z2009,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5648 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),(R Z7244 u46 46),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2295,Z3469⟩,⟨⟨Z645,(R Z6436 u46 46),Z645,Z645⟩,⟨Z1474,Z7448,Z1474,Z1474⟩,Z2666,Z3828⟩,⟨⟨(R u65 Z849 65),(R Z6844 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u115 Z1799 115),Z7735,(R u115 Z1799 115),(R u115 Z1799 115)⟩,(R u117 (R u115 Z2844 115) 117),(R (R Z5063 u42 42) u106 106)⟩⟩,⟨⟨⟨Z228,Z5541,Z228,Z228⟩,⟨Z1119,(R Z7103 u46 46),Z1119,Z1119⟩,(R Z2054 u48 48),(R Z3183 u46 46)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5708 u42 42) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1302,Z7297,Z1302,Z1302⟩,(R u112 Z2377 112),Z3583⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z6733,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u14 Z1517 14),Z7501,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u53 Z2728 53),Z3878⟩,⟨⟨Z917,(R Z6897 u46 46),Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z7766 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u128 Z2900 128),(R (R Z5155 u42 42) u106 106)⟩⟩,⟨⟨⟨Z322,(R (R Z5596 u32 32) u96 96),Z322,Z322⟩,⟨Z1153,(R Z7142 u111 111),Z1153,Z1153⟩,Z2083,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z5762 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,Z7356,Z1339,Z1339⟩,(R u112 Z2491 112),Z3684⟩,⟨⟨Z720,Z6767,Z720,Z720⟩,⟨Z1573,(R Z7593 u46 46),Z1573,Z1573⟩,(R u53 Z2754 53),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),(R Z6942 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z7838 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2931 121),(R (R Z5246 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5343 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z7043,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1972,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5622 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,Z7191,Z1186,Z1186⟩,(R (R Z2241 u111 111) u123 123),Z3386⟩,⟨⟨Z595,(R Z6092 u111 111),Z595,Z595⟩,⟨(R u91 Z1423 91),Z7424,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2607 u113 113),Z3775⟩,⟨⟨(R Z755 u111 111),(R Z6814 u46 46),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1712,(R Z7693 u46 46),Z1712,Z1712⟩,Z2805,Z5010⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5510 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,Z7068,Z1103,Z1103⟩,Z2022,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5652 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z7261 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2320 u46 46),Z3495⟩,⟨⟨(R Z649 u78 78),(R Z6520 u46 46),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1485,(R Z7457 u46 46),Z1485,Z1485⟩,(R u115 Z2693 115),Z3854⟩,⟨⟨(R Z885 u2 2),(R Z6853 u111 111),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u115 Z1808 115),Z7742,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u117 Z2848 117),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5549 u42 42) u106 106),Z270,Z270⟩,⟨Z1123,Z7118,Z1123,Z1123⟩,(R u112 Z2058 112),(R u128 Z3199 128)⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z5717,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨Z1319,(R Z7303 u46 46),Z1319,Z1319⟩,Z2412,Z3591⟩,⟨⟨Z708,Z6739,Z708,Z708⟩,⟨Z1531,Z7512,Z1531,Z1531⟩,(R u53 Z2736 53),Z3882⟩,⟨⟨(R u115 Z947 115),Z6907,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u68 Z1859 68),Z7797,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2908,Z5197⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z5600 u32 32) u96 96),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1160,(R Z7160 u111 111),Z1160,Z1160⟩,(R u121 Z2125 121),(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z5784 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1370 91),Z7360,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u112 Z2495 112),Z3696⟩,⟨⟨Z724,Z6774,Z724,Z724⟩,⟨(R u91 Z1592 91),(R Z7623 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2758 53),(R (R (R (R Z4981 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u4 Z989 4),Z6972,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u117 Z1914 117),(R u121 Z2941 121),Z5252⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5349 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u117 Z1062 117),(R Z7049 u46 46),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1976,Z3072⟩,⟨⟨(R u68 Z373 68),(R (R Z5628 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),Z7197,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2267 u48 48),Z3422⟩,⟨⟨(R u14 Z609 14),Z6200,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1446 u96 96),(R Z7431 u111 111),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2611 u113 113),Z3797⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z6826 u111 111),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7708 u46 46),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2810 53),(R (R Z5018 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5515 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,Z7073,Z1108,Z1108⟩,(R Z2027 u111 111),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z431 65),Z5660,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7279 u46 46),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2330,Z3527⟩,⟨⟨(R u14 Z655 14),(R Z6592 u111 111),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1498,(R Z7475 u46 46),Z1498,Z1498⟩,(R u115 Z2698 115),Z3861⟩,⟨⟨Z899,(R Z6871 u111 111),Z899,Z899⟩,⟨(R u4 Z1827 4),(R Z7750 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2881 u64 64),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z5582,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1127,Z7128,Z1127,Z1127⟩,(R u112 Z2065 112),Z3211⟩,⟨⟨(R u91 Z525 91),Z5724,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1328,(R Z7328 u46 46),Z1328,Z1328⟩,Z2416,Z3611⟩,⟨⟨Z712,(R Z6745 u111 111),Z712,Z712⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7536 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u117 Z2743 117),Z3886⟩,⟨⟨(R u115 Z956 115),Z6922,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u68 Z1864 68),Z7810,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2918 57),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5606 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,(R Z7168 u46 46),Z1165,Z1165⟩,Z2189,Z3337⟩,⟨⟨(R u4 Z564 4),Z5794,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1379 91),(R Z7379 u46 46),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u128 (R u112 Z2499 112) 128),Z3730⟩,⟨⟨Z732,Z6781,Z732,Z732⟩,⟨(R u91 Z1596 91),Z7641,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2762 53),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z6997 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1937,(R u57 Z2947 57),Z5266⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z5365,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z7056,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1986,(R u128 Z3089 128)⟩,⟨⟨Z384,(R (R Z5639 u32 32) u96 96),Z384,Z384⟩,⟨Z1224,(R Z7211 u46 46),Z1224,Z1224⟩,(R u112 Z2275 112),Z3428⟩,⟨⟨Z639,Z6260,Z639,Z639⟩,⟨Z1470,(R Z7441 u111 111),Z1470,Z1470⟩,(R u115 Z2658 115),Z3809⟩,⟨⟨(R u1 Z814 1),Z6839,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7727 u46 46) u111 111),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 (R u115 Z2833 115) 117),Z5025⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5520 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,(R Z7079 u111 111),Z1115,Z1115⟩,Z2033,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z5670 u42 42) u106 106),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1288,(R Z7288 u46 46),Z1288,Z1288⟩,(R Z2345 u111 111),Z3547⟩,⟨⟨(R u14 Z663 14),Z6721,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1507,(R Z7484 u46 46),Z1507,Z1507⟩,Z2718,Z3874⟩,⟨⟨(R Z913 u66 66),Z6884,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1836 4),(R Z7759 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 Z2894 128),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5589 u32 32) u96 96),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1135,(R Z7133 u46 46),Z1135,Z1135⟩,(R u112 Z2071 112),(R Z3235 u64 64)⟩,⟨⟨(R u91 Z535 91),Z5751,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1335,(R Z7340 u111 111),Z1335,Z1335⟩,Z2420,Z3647⟩,⟨⟨Z716,Z6755,Z716,Z716⟩,⟨Z1553,(R Z7574 u46 46),Z1553,Z1553⟩,(R u117 Z2750 117),Z4920⟩,⟨⟨(R u4 Z973 4),Z6934,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R (R Z7827 u46 46) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2926 57),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1175,Z7178,Z1175,Z1175⟩,Z2207,Z3353⟩,⟨⟨(R u68 Z580 68),Z5816,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z7392 u46 46) u111 111),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2560,Z3738⟩,⟨⟨Z737,Z6787,Z737,Z737⟩,⟨(R u1 Z1663 1),(R Z7656 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2782 117),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨(R u68 Z1012 68),(R Z7012 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1957,(R u57 Z2953 57),(R (R Z5273 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23189 ok23189)
