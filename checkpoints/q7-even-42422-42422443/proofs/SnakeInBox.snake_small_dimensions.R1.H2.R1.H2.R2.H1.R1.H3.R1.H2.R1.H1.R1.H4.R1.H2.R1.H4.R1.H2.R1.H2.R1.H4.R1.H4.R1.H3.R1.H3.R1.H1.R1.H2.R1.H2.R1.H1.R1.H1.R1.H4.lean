import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 113261777895476) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 855780692867924016) (lf 5302231115) (lf 5302231115)) (lf 16175145161)) (node (node (lf 1384593) (lf 1294469) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 127552879132686) (lf 53331750395977) (lf 53331750395977)) (lf 132507192074417)) (node (node (lf 3422724115) (lf 810743599364210734) (lf 3422724115) (lf 3422724115)) (node (lf 11511025036863824265240) (lf 1144026463994478636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430036119) (lf 120956614574106) (lf 14430036119) (lf 14430036119)) (lf 136905775456473)) (node (node (lf 12550627467) (lf 136347495596039) (lf 12550627467) (lf 12550627467)) (node (lf 12685090977) (lf 1144037459110920246) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 7305766440476973973564) (lf 1843297) (lf 1843297)) (lf 3211543))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 16107044918) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 7674485122781442850828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1958125)) (node (node (lf 13624270987) (lf 13691314252) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 138549069316140) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 96766955749396) (lf 123709085556881) (lf 123709085556881)) (lf 974899)) (node (node (lf 83418980840614172431630340) (lf 837768495663366196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 8486313017503677579310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584074776) (lf 91270471270436) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14020088513050675347516)) (node (node (lf 12819095707) (lf 1135043454465704056) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 9298167931624653324364) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 118760007204926) (lf 123709890961617) (lf 123709890961617)) (lf 3162407))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 117661435084876) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629901) (lf 7674674273965792755724) (lf 130306960629901) (lf 130306960629901)) (lf 16175177933)) (node (node (lf 9961593105863934074886) (lf 16644104312) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337380) (lf 963883580558852174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 84672461881366) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 963857191810515078) (lf 117656670355510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570860085) (lf 98961684086836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728667) (lf 8117423167627042734118) (lf 1728667) (lf 1728667)) (lf 1720444884832075838)) (node (node (lf 15100813465) (lf 16912728188) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 1144037459110920276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134156257886372) (lf 120960775323736) (lf 134156257886372) (lf 134156257886372)) (lf 3227961))) (node (node (node (lf 335877) (lf 3473789) (lf 335877) (lf 335877)) (node (lf 105015240155307) (lf 15033172052) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858267791) (lf 90169483231246) (lf 114912858267791) (lf 114912858267791)) (lf 17114734831)) (node (node (lf 3288604689) (lf 10604306516) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796967) (lf 810743593928343596) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 107762206408726) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679)) (node (node (lf 10805780629) (lf 112159112200268) (lf 10805780629) (lf 10805780629)) (node (lf 17114325179) (lf 8855473082258443518004) (lf 17114325179) (lf 17114325179)) (node (lf 1843359) (lf 118759067680816) (lf 1843359) (lf 1843359)) (lf 3195149)) (node (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 9298240000213807661152) (lf 5973286981) (lf 5973286981)) (lf 1908841) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3178841) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 11812167728) (lf 13758980235) (lf 13758980235)) (lf 136905372803273)) (node (node (lf 1646761) (lf 1105964) (lf 1646761) (lf 1646761)) (node (lf 62125695672337) (lf 139653412798566) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 7010438369321756573716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132506789224625)) (node (node (lf 10403094675) (lf 918829990421299246) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 138546787287084) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 7674638256163890004000) (lf 1777753) (lf 1777753)) (lf 136904835801273)) (node (node (lf 105014166282395) (lf 1008923973335646294) (lf 105014166282395) (lf 105014166282395)) (node (lf 104466222612656) (lf 1008908577555513402) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332287299617) (lf 104466221613116) (lf 53332287299617) (lf 53332287299617)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 112162668904506) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 81373255860236) (lf 114912724082829) (lf 114912724082829)) (lf 1958059)) (node (node (lf 42334217674763) (lf 1106004) (lf 42334217674763) (lf 42334217674763)) (node (lf 12550824099) (lf 98966650142772) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 7969822183543728963604) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2023669)) (node (node (lf 810731505810817156) (lf 1008905281637974068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 7600977388355065577518) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043033) (lf 103365099356196) (lf 136903762043033) (lf 136903762043033)) (lf 14020088509751603462204)) (node (node (lf 12819095695) (lf 11678236718) (lf 12819095695) (lf 12819095695)) (node (lf 97926090784102505085681668) (lf 9372026965513663807564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 8560226106682844512324) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457325))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 136353133035596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 108861046964236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 6420178585566483398790) (lf 16912539772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996995749) (lf 136350046027860) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 6936723451720333836310) (lf 46734814781461) (lf 46734814781461)) (lf 16712114357)) (node (node (lf 3825410071) (lf 136348368306230) (lf 3825410071) (lf 3825410071)) (node (lf 12685107381) (lf 9371783757939645825076) (lf 12685107381) (lf 12685107381)) (node (lf 53332555767885) (lf 114360350015526) (lf 53332555767885) (lf 53332555767885)) (lf 3260675)) (node (node (lf 2617548835) (lf 442412) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1135039055815114836) (lf 127008023109831) (lf 127008023109831)) (lf 108203214782563847118798886) (lf 3391803))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 131403519221927) (lf 16912449620) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 96766553096206) (lf 113813078204559) (lf 113813078204559)) (lf 16040911055)) (node (node (lf 10805715087) (lf 139648580960261) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 918833285130780716) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713690646) (lf 118757322850326) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16712130791)) (node (node (lf 14563942553) (lf 1008919575154917454) (lf 14563942553) (lf 14563942553)) (node (lf 105015911243935) (lf 927853678659469366) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101190303) (lf 7231970454783723536440) (lf 15101190303) (lf 15101190303)) (lf 3162383)) (node (node (lf 88859811120685952419553286) (lf 113261375242286) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 9372081023002843512934) (lf 7047159881) (lf 7047159881)) (lf 66528037642281) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 139650057355316) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 972881979761164350) (lf 1679437) (lf 1679437)) (lf 893027)) (node (node (lf 1812045835) (lf 12080701492) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 138555109113976) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 87970862596116) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919390896)) (node (node (lf 12013723795) (lf 963865986829303854) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 1080987063388209196) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 103364830920736) (lf 66526963769431) (lf 66526963769431)) (lf 9187586568371679461560)) (node (node (lf 10805829783) (lf 1080987064797626464) (lf 10805829783) (lf 10805829783)) (node (lf 103366442483872) (lf 8486430127586663841868) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401054597152) (lf 114361826410556) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 123157785346106) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 7674566187574735667212) (lf 130306155323589) (lf 130306155323589)) (lf 8389533805)) (node (node (lf 79174300680324) (lf 15033475168) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638579221) (lf 102265185058870) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 104463537258516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023603)) (node (node (lf 10256777027746147745798) (lf 1116991671687872519) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 9298077843139431333934) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 114360215797796) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104597409980)) (node (node (lf 1297089471455625232) (lf 13691502668) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 112713432342723) (lf 9371954909019137376334) (lf 112713432342723) (lf 112713432342723)) (node (lf 16443580581) (lf 8560226107782356140102) (lf 16443580581) (lf 16443580581)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 117661569302606) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 7674512145478718750734) (lf 44535523139599) (lf 44535523139599)) (lf 7584210991)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1135024764445753430) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 6936804516513626652694) (lf 51132995510293) (lf 51132995510293)) (lf 2023543)) (node (node (lf 5972893717) (lf 927843786745823290) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 1080962874132299828) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101305037) (lf 101166881374256) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 11476983971) (lf 688172) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 8486511197877514797142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 128108608413863) (lf 3244349))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 96218744414351) (lf 131955757547606) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 103363622961166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16040714415)) (node (node (lf 11879456909) (lf 112159112134700) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 1035926877187244076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 90170288537626) (lf 14564384967) (lf 14564384967)) (lf 16577781975)) (node (node (lf 1270046982567772170) (lf 1135020364721520718) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1144019321196232862) (lf 1144027563506122806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1761439) (lf 104465953177656) (lf 1761439) (lf 1761439)) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 126455514972206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 972862188551864346) (lf 15638012103) (lf 15638012103)) (lf 16175145191) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 688182) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 14496325720) (lf 51132727140365) (lf 51132727140365)) (lf 811083)) (node (node (lf 11476770955) (lf 12483338298) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 10603642924) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595473) (lf 7010510426915794632724) (lf 132505178595473) (lf 132505178595473)) (lf 958563)) (node (node (lf 7748434236364146507923) (lf 1080959577006932014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1144052852273938476) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 114359947362336) (lf 53332287332377) (lf 53332287332377)) (lf 1040507)) (node (node (lf 105014032031895) (lf 1144037459715145824) (lf 105014032031895) (lf 105014032031895)) (node (lf 13356277955) (lf 1080976068271833164) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 127555966140476) (lf 15101304993) (lf 15101304993)) (lf 3277089))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 138550948364346) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 7674593209172499939340) (lf 130306155323533) (lf 130306155323533)) (lf 8389500973)) (node (node (lf 1171471) (lf 16107217008) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 918836589168787514) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 114359142055956) (lf 1761491) (lf 1761491)) (lf 8389599349)) (node (node (lf 711652314142883974) (lf 112155286749189) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846779546229620890) (lf 9371873826633658515502) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1117015867454455960) (lf 101166210285606) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2089087)) (node (node (lf 1297089471455625232) (lf 15033679968) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 1117010363385823316) (lf 1630279) (lf 1630279)) (node (lf 134156258181316) (lf 8117540284307098763344) (lf 134156258181316) (lf 134156258181316)) (lf 3408183))) (node (node (node (lf 335879) (lf 3375485) (lf 335879) (lf 335879)) (node (lf 34637770711055) (lf 136353267253326) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 84671925010446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523735119)) (node (node (lf 5435957263) (lf 10604290102) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 1117024659587399792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 8117414151631694954518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147447)) (node (node (lf 10268893333) (lf 1080966174076698682) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 9298122882434240004148) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 7674728336952530599984) (lf 138553499295948) (lf 138553499295948)) (lf 3260681)) (node (node (lf 10773096719422698307588) (lf 16107044908) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416071) (lf 9372062999808240975958) (lf 5436416071) (lf 5436416071)) (lf 1108016365787996326) (lf 3195205))) (node (node (node (lf 1253509) (lf 8925921287) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 126458870415456) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 108861181181966) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488510992432)) (node (node (lf 14027202705) (lf 131950321729580) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136309) (lf 1144016568389681196) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 103364428267546) (lf 135804250415255) (lf 135804250415255)) (lf 66527500640313)) (node (node (lf 102815008776331) (lf 123151745449991) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819308721) (lf 1035945568885194806) (lf 12819308721) (lf 12819308721)) (node (lf 14430101663) (lf 8117540271112959230008) (lf 14430101663) (lf 14430101663)) (lf 3277077)) (node (node (lf 1384489) (lf 139649654702126) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 792724802137096230) (lf 14564335817) (lf 14564335817)) (lf 132506789404841) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 12080283700) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 936845486160740400) (lf 13893214411) (lf 13893214411)) (lf 16175145129)) (node (node (lf 1646737) (lf 1294343) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 131956831289446) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 5903633724897170210836) (lf 62128917192781) (lf 62128917192781)) (lf 132507191877809)) (node (node (lf 5570207763) (lf 95666437537838) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364184) (lf 1135020364117164076) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577650839) (lf 127553684439066) (lf 16577650839) (lf 16577650839)) (lf 136905775325369)) (node (node (lf 837756402512576650) (lf 138547391594580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685025441) (lf 7600977394952135344186) (lf 12685025441) (lf 12685025441)) (node (lf 53332555800657) (lf 7674701321951836094524) (lf 53332555800657) (lf 53332555800657)) (lf 3227927))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 16643981366) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 78074720927756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941707)) (node (node (lf 11476885643) (lf 13825064965) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 810743601041932334) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 6936804515414115024916) (lf 132505178579089) (lf 132505178579089)) (lf 811091)) (node (node (lf 10182981059645284720644) (lf 918833288956182580) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178115550791936065562) (lf 918829986595913774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297449857048) (lf 7674638258362913259556) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 14020088513050675216444)) (node (node (lf 105014031999119) (lf 1144050653720461432) (lf 105014031999119) (lf 105014031999119)) (node (lf 945866985711370435) (lf 9371954907919625748556) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709890961569) (lf 120959030493246) (lf 123709890961569) (lf 123709890961569)) (lf 3227943))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 123158993305676) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 8117414146134136815628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2072813)) (node (node (lf 96217938927759) (lf 16912449541) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 1008919576832639054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076883) (lf 6789122477532624715798) (lf 51133264076883) (lf 51133264076883)) (lf 7852433461)) (node (node (lf 1253401) (lf 123154362794038) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 7896044232040197341236) (lf 68723570860077) (lf 68723570860077)) (node (lf 1663131) (lf 104464745218086) (lf 1663131) (lf 1663131)) (lf 140204243271870)) (node (node (lf 15100813457) (lf 17046945918) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1080990361923141716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 127558113624156) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 598021) (lf 3506557) (lf 598021) (lf 598021)) (node (lf 97318524510351) (lf 15435874388) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730831) (lf 7674593210272011567118) (lf 16040730831) (lf 16040730831)) (lf 16175194319)) (node (node (lf 5436088337) (lf 131951999451141) (lf 5436088337) (lf 5436088337)) (node (lf 31339772796951) (lf 1008901980485435436) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 7969885235038023893014) (lf 65426780905495) (lf 65426780905495)) (lf 7986798647)) (node (node (lf 12416393365) (lf 1035940073407561804) (lf 12416393365) (lf 12416393365)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 15101255887) (lf 120958090969136) (lf 15101255887) (lf 15101255887)) (lf 3244301)) (node (node (lf 56628540203047) (lf 11677384750) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 9372026976508780085344) (lf 7047028805) (lf 7047028805)) (lf 66528037642343) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 1695947) (lf 882806688678707256) (lf 1695947) (lf 1695947)) (lf 136905372803241)) (node (node (lf 7379454317793767374980) (lf 11678031918) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 136355548954736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 82473304375316) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1085498367919587536)) (node (node (lf 12013707411) (lf 927837189676056622) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1008923970718318636) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 96767761055776) (lf 53332287348821) (lf 53332287348821)) (lf 1121531563521933528)) (node (node (lf 10805829787) (lf 1117010364258517078) (lf 10805829787) (lf 10805829787)) (node (lf 104466222612640) (lf 8855446063959214129210) (lf 104466222612640) (lf 104466222612640)) (node (lf 1585320401323098192) (lf 107764756545596) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 113262180548666) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 82472767504396) (lf 112713566560397) (lf 112713566560397)) (lf 1663147)) (node (node (lf 9887652990688889487364) (lf 14362001413) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 1008905283181477940) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 8117396136133673811988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007251)) (node (node (lf 98966046916740) (lf 1035926879268028468) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648923) (lf 918829987132964910) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 7674701308757696561188) (lf 136904298930377) (lf 136904298930377)) (lf 139104664395965)) (node (node (lf 7010483411371519295630) (lf 12080889908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953832472922519257092) (lf 1135020364117213262) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 114362363281476) (lf 843875) (lf 843875)) (lf 3408175))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 138552156323916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 114358605185036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211047)) (node (node (lf 7600770206283894702214) (lf 17046683653) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 138549069316180) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076869) (lf 8117315072439892623382) (lf 51133264076869) (lf 51133264076869)) (lf 2072821)) (node (node (lf 5972893719) (lf 138547391594550) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 918833285667848244) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057749) (lf 8117540261217354580006) (lf 68725987057749) (lf 68725987057749)) (lf 3416479)) (node (node (lf 11208532131) (lf 12482723884) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1144046255204073556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 108203214782563297027211302) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 17046683732) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197967) (lf 101164599672846) (lf 13893197967) (lf 13893197967)) (lf 16040911023)) (node (node (lf 11879456911) (lf 95666437472300) (lf 11879456911) (lf 11879456911)) (node (lf 34638307680279) (lf 98961684070444) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419007622332438) (lf 120956346138646) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712130775)) (node (node (lf 14564139161) (lf 1008919575289135182) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 1080976068271767606) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603679) (lf 7969840217733447778360) (lf 17114603679) (lf 17114603679)) (lf 3211535)) (node (node (lf 127005338443943) (lf 11677630510) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 936826794463068174) (lf 13490512069) (lf 13490512069)) (lf 13282160193960348811304) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 12482723894) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 12751495230) (lf 42336231399437) (lf 42336231399437)) (lf 892971)) (node (node (lf 1812062219) (lf 1089590) (lf 1812062219) (lf 1812062219)) (node (lf 16174686383) (lf 139654620758136) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 90169885884436) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367650955440)) (node (node (lf 14161207443) (lf 1008901982968873006) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 1144037459110920236) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348761) (lf 104464342564896) (lf 53332287348761) (lf 53332287348761)) (lf 1121531562716496056)) (node (node (lf 105014166282383) (lf 1117015861816655968) (lf 105014166282383) (lf 105014166282383)) (node (lf 1597507) (lf 8855365009061525962828) (lf 1597507) (lf 1597507)) (node (lf 12986944727638820388896) (lf 8117540273311982485564) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178785))) (node (node (node (lf 106501) (lf 3457387) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 126456320278586) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 87970325725196) (lf 114912724033677) (lf 114912724033677)) (lf 7584194637)) (node (node (lf 918813498284261508) (lf 15033491552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834773) (lf 131951999451190) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855446076609772716176) (lf 7674728321559367811092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1728691)) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855787295844221098) (lf 9371864819434403758126) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1117015867454570648) (lf 96768163708966) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 139104597278908)) (node (node (lf 158336117121048) (lf 13825720398) (lf 158336117121048) (lf 158336117121048)) (node (lf 13758931139) (lf 9371981930616901648462) (lf 13758931139) (lf 13758931139)) (node (lf 15637979301) (lf 114362497499206) (lf 15637979301) (lf 15637979301)) (lf 3375413))) (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 34637904994343) (lf 123159127523406) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 81373390077966) (lf 44535523106831) (lf 44535523106831)) (lf 8523735143)) (node (node (lf 1140973581) (lf 95668115906606) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 1135030262003892320) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045589) (lf 8117396137233185439766) (lf 64327672045589) (lf 64327672045589)) (lf 8523817079)) (node (node (lf 3825475609) (lf 102263507550266) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 1116991671688134708) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 7231970450385677025328) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 12013854883) (lf 14362001452) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 131403384938639) (lf 136353804124246) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 104463134605326) (lf 1712209) (lf 1712209)) (lf 1974385)) (node (node (lf 14026940557) (lf 113258623778860) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 1080962874132037676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667287) (lf 91269800181786) (lf 16577667287) (lf 16577667287)) (lf 1144050661371723990)) (node (node (lf 155032951603210) (lf 117656670355540) (lf 155032951603210) (lf 155032951603210)) (node (lf 12819341497) (lf 123151745450038) (lf 12819341497) (lf 12819341497)) (node (lf 2089167) (lf 7969876246530466807864) (lf 2089167) (lf 2089167)) (lf 3178773)) (node (node (lf 1035920284480454790) (lf 131953073193006) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 10738229280) (lf 14027399365) (lf 14027399365)) (lf 16712016103) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 14362001462) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 14764761180) (lf 51132458639373) (lf 51132458639373)) (lf 811051)) (node (node (lf 13624254603) (lf 12482723847) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 112160789856300) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 91269397528596) (lf 123709085556937) (lf 123709085556937)) (lf 958547)) (node (node (lf 1220629) (lf 1116988374025961518) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 7600869301964008489006) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 118757993938976) (lf 66526426865737) (lf 66526426865737)) (lf 1007675)) (node (node (lf 10671579287) (lf 1080990363332509798) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1144026463994544204) (lf 13624713411) (lf 13624713411)) (node (lf 15101272273) (lf 7969885257028256448574) (lf 15101272273) (lf 15101272273)) (lf 3326241))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 33538124898317) (lf 139650460008506) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629957) (lf 91268860657676) (lf 130306960629957) (lf 130306960629957)) (lf 7315497005)) (node (node (lf 9961448974183116652550) (lf 16107233392) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 927853684028194892) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 118757188632596) (lf 14430134467) (lf 14430134467)) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 113258623778870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855786745484361882) (lf 8855446057362144362542) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 7010609516003201613862) (lf 1810643) (lf 1810643)) (lf 1720444884832141422)) (node (node (lf 10805829785) (lf 15436333158) (lf 10805829785) (lf 10805829785)) (node (lf 47834058006599) (lf 1135024762163740756) (lf 47834058006599) (lf 47834058006599)) (node (lf 134156258181284) (lf 118761215164496) (lf 134156258181284) (lf 134156258181284)) (lf 3424567))) (node (node (node (lf 598023) (lf 3391869) (lf 598023) (lf 598023)) (node (lf 91277957943850287122169894) (lf 138552290541646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551566) (lf 6493974567954688507918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523735087)) (node (node (lf 2214731789) (lf 10604306486) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 1135039058096914544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 103364159832086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523800679)) (node (node (lf 10805780631) (lf 1135009369605242938) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 8486511179185817124916) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843415) (lf 107763951239216) (lf 1843415) (lf 1843415)) (lf 3293449)) (node (node (lf 10773132748219717271556) (lf 16643981356) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 9372081014206750490710) (lf 5973286983) (lf 5973286983)) (lf 1071984270166769830) (lf 3227973))) (node (node (node (lf 1384581) (lf 9060384773) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 131956428636256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 114358739402766) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488510795824)) (node (node (lf 1204243) (lf 136348368306220) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1008918473160097836) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134423) (lf 104463939911706) (lf 14430134423) (lf 14430134423)) (lf 13872496543863466164312)) (node (node (lf 10671579275) (lf 126452763508820) (lf 10671579275) (lf 10671579275)) (node (lf 12819308705) (lf 1117010363385823286) (lf 12819308705) (lf 12819308705)) (node (lf 17114521759) (lf 118759604551736) (lf 17114521759) (lf 17114521759)) (lf 3293461)) (node (node (lf 2751782949) (lf 12080037940) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 855775195309785126) (lf 15638077641) (lf 15638077641)) (lf 136904835915977) (lf 3260753))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 117659824472116) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 936845487771353136) (lf 13758980291) (lf 13758980291)) (lf 16712016073)) (node (node (lf 1384601) (lf 1294471) (lf 1384601) (lf 1384601)) (node (lf 62125695688745) (lf 136354877866086) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 6124994653782087483412) (lf 62128917192777) (lf 62128917192777)) (lf 132507057856689)) (node (node (lf 1812127763) (lf 95666571755566) (lf 1812127763) (lf 1812127763)) (node (lf 94300641405253634983526424) (lf 123151745450028) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804116066455) (lf 90170691190816) (lf 135804116066455) (lf 135804116066455)) (lf 136905641238745)) (node (node (lf 88521357615255) (lf 139646903238740) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416589985) (lf 8855355991966666555450) (lf 12416589985) (lf 12416589985)) (node (lf 53332555800609) (lf 8117423179721670639676) (lf 53332555800609) (lf 53332555800609)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 16912449590) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 5903624713299868942348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941675)) (node (node (lf 7453250302387237781643) (lf 13825531982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 918829992099020846) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 7010591491709087449108) (lf 132506252353737) (lf 132506252353737)) (lf 811059)) (node (node (lf 810731505810817156) (lf 98961684070405) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 1008901980485500974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930391) (lf 96768029491236) (lf 136904298930391) (lf 136904298930391)) (lf 14020088513050138345532)) (node (node (lf 10671546511) (lf 1144052852743716988) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 9371981929517390020684) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 7674737355146901635140) (lf 123709890896033) (lf 123709890896033)) (lf 3260711))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 59927477723149) (lf 126457528238156) (lf 59927477723149) (lf 59927477723149)) (node (lf 8117504253868195217548) (lf 103363488743436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941709)) (node (node (lf 96217938911371) (lf 16912523388) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447603) (lf 117658348077140) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 87970996813846) (lf 48933972369429) (lf 48933972369429)) (lf 16980582645)) (node (node (lf 1677910037) (lf 126452763508790) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 8264979113515059462196) (lf 68723570810925) (lf 68723570810925)) (node (lf 120960373571738) (lf 107763280150566) (lf 120960373571738) (lf 120960373571738)) (lf 3195139)) (node (node (lf 1008894837821472912) (lf 11677319212) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217821735768226848774) (lf 1135033558256894036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273252903) (lf 3309881))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 16107044948) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448463) (lf 91268994875406) (lf 14027448463) (lf 14027448463)) (lf 16175194287)) (node (node (lf 5436219409) (lf 131951999623280) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 98959670804524) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 108861718052886) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7986667575)) (node (node (lf 14563877013) (lf 1080976069681348684) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 9372080995515052818484) (lf 17114325167) (lf 17114325167)) (node (lf 17114603735) (lf 127555160834096) (lf 17114603735) (lf 17114603735)) (lf 3260685)) (node (node (lf 88858040197222780681601030) (lf 102266258800686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 9372063005305799114848) (lf 5973352521) (lf 5973352521)) (lf 66527500754985) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 136351522422836) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 12617277500) (lf 1663171) (lf 1663171)) (lf 9150666052579047833768)) (node (node (lf 1138699) (lf 11678048302) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 138554572243056) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 84672327663636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1085498367919587504)) (node (node (lf 14161191059) (lf 95663149137925) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1135024762163740716) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 101165807632416) (lf 66526426882133) (lf 66526426882133)) (lf 1121531563521933496)) (node (node (lf 88521357582479) (lf 1117010363385823239) (lf 88521357582479) (lf 88521357582479)) (node (lf 104466222547104) (lf 9371954898024021098554) (lf 104466222547104) (lf 104466222547104)) (node (lf 1585320401323098144) (lf 8117459208518689669180) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 12482936890) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 84671790792716) (lf 121509793849485) (lf 121509793849485)) (lf 130857723052202)) (node (node (lf 9887797105876965343236) (lf 14362386518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837768498751226002) (lf 1135006072748081204) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855378520966094717072) (lf 101165002326036) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2007219)) (node (node (lf 98966248267908) (lf 1080962875541815348) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399583387) (lf 7896125293534955274286) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930329) (lf 104464611000356) (lf 136904298930329) (lf 136904298930329)) (lf 139104127525053)) (node (node (lf 1318945) (lf 1294390) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 8265105228598277226574) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906709701) (lf 118760409858116) (lf 15906709701) (lf 15906709701)) (lf 3457327))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 120955675049996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523751535)) (node (node (lf 7600842263877932630150) (lf 17046741118) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447573) (lf 1080981568917209174) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076821) (lf 91269531746326) (lf 51133264076821) (lf 51133264076821)) (lf 16980549813)) (node (node (lf 2214797333) (lf 139646903238710) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 8855364995867386429492) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057741) (lf 118758396592166) (lf 68725987057741) (lf 68725987057741)) (lf 3482023)) (node (node (lf 11476967587) (lf 13690830892) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1144050653250650196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407277777095) (lf 3473723))) (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 123159664394326) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 7010609502809062080526) (lf 16040714439) (lf 16040714439)) (lf 17114718415)) (node (node (lf 14026940559) (lf 98964972404780) (lf 14026940559) (lf 14026940559)) (node (lf 30239992635415) (lf 963869282075574316) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 127553416003606) (lf 14564384979) (lf 14564384979)) (lf 17114783975)) (node (node (lf 7969822190145161576596) (lf 1080977169192976462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200551866527) (lf 1144026463994478646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1761487) (lf 103366441533496) (lf 1761487) (lf 1761487)) (lf 3244303)) (node (node (lf 127005338427555) (lf 117659421818926) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 9530269710) (lf 14027399367) (lf 14027399367)) (lf 13282196222757367775272) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 13690830902) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 13959454800) (lf 51132727140421) (lf 51132727140421)) (lf 909411)) (node (node (lf 9597722763) (lf 1105974) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 139654889193596) (lf 16174686377) (lf 16174686377)) (node (lf 114912858316945) (lf 6789149498030877360148) (lf 114912858316945) (lf 114912858316945)) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 1008901983103090734) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424494424216) (lf 1135033558256893996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287332425) (lf 107762877497376) (lf 53332287332425) (lf 53332287332425)) (lf 1121530463204868280)) (node (node (lf 10805829775) (lf 1117015860944044039) (lf 10805829775) (lf 10805829775)) (node (lf 4765294659) (lf 9298086866831360507980) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 118759872987196) (lf 15101305049) (lf 15101305049)) (lf 3211553))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 131953878499386) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960662733) (lf 7674584201973245181964) (lf 130306960662733) (lf 130306960662733)) (lf 7584194605)) (node (node (lf 112159649513604) (lf 15435874309) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538930286629) (lf 138549069316150) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 107762072190996) (lf 1728595) (lf 1728595)) (lf 135256306499762)) (node (node (lf 10256777044238889312262) (lf 1144013270325116980) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 855787295844221082) (lf 8265069182209072152622) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117012018962432152) (lf 6936804525309719674918) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 139104060407996)) (node (node (lf 158336117121040) (lf 1294420) (lf 158336117121040) (lf 158336117121040)) (node (lf 13758963909) (lf 9298239990318203011150) (lf 13758963909) (lf 13758963909)) (node (lf 15906414757) (lf 118760544075846) (lf 15906414757) (lf 15906414757)) (lf 3424565))) (node (node (node (lf 139271) (lf 3187075) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 126457662455886) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 6936651389728249266190) (lf 43435743043599) (lf 43435743043599)) (lf 7449927759)) (node (node (lf 2214731791) (lf 98966650789940) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 1144037461258649696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 101165136543766) (lf 64327135043605) (lf 64327135043605)) (lf 8121147495)) (node (node (lf 5972959257) (lf 963872583764852794) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 1135006070466052148) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 103365904662576) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 801734203301724323) (lf 15033172012) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (lf 135805189808295) (lf 3547567))) (node (node (node (lf 1646727) (lf 1089543) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 138552827412566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 7674728318260832927758) (lf 44535523156041) (lf 44535523156041)) (lf 62129454063665)) (node (node (lf 11879587985) (lf 8926167084) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1144013269854748716) (lf 1515577) (lf 1515577)) (node (lf 14564384919) (lf 96767358402586) (lf 14564384919) (lf 14564384919)) (lf 2039929)) (node (node (lf 102815008776339) (lf 117653516222471) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819341489) (lf 126450682986550) (lf 12819341489) (lf 12819341489)) (node (lf 1695903) (lf 8117450199120411656248) (lf 1695903) (lf 1695903)) (lf 3195157)) (node (node (lf 1035923583082487942) (lf 136351119769646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 11006664740) (lf 14564270277) (lf 14564270277)) (lf 136905372803303) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 15033172022) (lf 12416589993) (lf 12416589993)) (node (lf 59928551661581) (lf 5903597691702104670220) (lf 59928551661581) (lf 59928551661581)) (lf 614443)) (node (node (lf 10403045515) (lf 12483354682) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 10603888684) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 6936768486617095995412) (lf 132505178579145) (lf 132505178579145)) (lf 958515)) (node (node (lf 10182836929063844724740) (lf 1144009971790233646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665770) (lf 810743596075876398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103971162662587912732344344) (lf 120957017227296) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2072701)) (node (node (lf 105014032031887) (lf 1117019160351539302) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161584323) (lf 8265105227498765598796) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 114361960628286) (lf 15101272225) (lf 15101272225)) (lf 3195173))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 113263388508236) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 7674638245168773726220) (lf 121509793800333) (lf 121509793800333)) (lf 1974509)) (node (node (lf 9961593089371192508422) (lf 16643981317) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325524299797) (lf 1008918477321011276) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 120956211920916) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 963853893275631750) (lf 5637586949) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 9298167915131978907694) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 7231970444888118886438) (lf 1810635) (lf 1810635)) (lf 14093884496544902529086)) (node (node (lf 10805829777) (lf 16107421808) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 1144031961552699476) (lf 56630687948871) (lf 56630687948871)) (node (lf 129757942939812) (lf 120960238452816) (lf 129757942939812) (lf 129757942939812)) (lf 3178809))) (node (node (node (lf 139269) (lf 3416479) (lf 139269) (lf 139269)) (node (lf 91277957943849737030778894) (lf 139651802185806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 87970459942926) (lf 114912858300559) (lf 114912858300559)) (lf 7449731119)) (node (node (lf 3288473613) (lf 102265185673274) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 1135043456143425656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 8117423158830949711894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800663)) (node (node (lf 12416393367) (lf 1144016568860000314) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 9298167918430513791028) (lf 12819325103) (lf 12819325103)) (node (lf 1843407) (lf 108863462883376) (lf 1843407) (lf 1843407)) (lf 3326217)) (node (node (lf 12148056227) (lf 16912449580) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 9298194964217533874272) (lf 7047028807) (lf 7047028807)) (lf 1108013067185733798) (lf 3260741))) (node (node (node (lf 1646725) (lf 136348368306183) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 136354475212896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 118756785979406) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488242360368)) (node (node (lf 1543675923) (lf 138547391594540) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 1080976068271767596) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 114359544709146) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164280)) (node (node (lf 12550660251) (lf 131950321729620) (lf 12550660251) (lf 12550660251)) (node (lf 12819243169) (lf 1035951066443415606) (lf 12819243169) (lf 12819243169)) (node (lf 17114456223) (lf 120958627840056) (lf 17114456223) (lf 17114456223)) (lf 3326229)) (node (node (lf 3288670247) (lf 102266661453876) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 936839988602601510) (lf 15638143177) (lf 15638143177)) (lf 136904835915945) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 123157382692916) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 11811971120) (lf 1679563) (lf 1679563)) (lf 16712016041)) (node (node (lf 1646745) (lf 1089580) (lf 1646745) (lf 1646745)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 6789077440436839301140) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507057660081)) (node (node (lf 10134659219) (lf 837765197128482862) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 131948912214060) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 91270202834976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641107641)) (node (node (lf 88521357615247) (lf 1008923970718318599) (lf 88521357615247) (lf 88521357615247)) (node (lf 855787295642878112) (lf 9371864826031473524794) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332555735073) (lf 8560145037491505184828) (lf 53332555735073) (lf 53332555735073)) (lf 3293463))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 17046683702) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (lf 1958091)) (node (node (lf 1155085) (lf 1089620) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1008901984646594606) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 7231952420594004721684) (lf 132506252353681) (lf 132506252353681)) (lf 111830139851395718072385586)) (node (node (lf 83572884127876) (lf 98964972666932) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559987) (lf 8264979110216524578862) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043081) (lf 101166076067876) (lf 136903762043081) (lf 136903762043081)) (lf 114852565098911132447113276)) (node (node (lf 12819095703) (lf 1294380) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 9298239989218691383372) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 8560181070686570725444) (lf 123709622460577) (lf 123709622460577)) (lf 3309863))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 131955086458956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 107761535320076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980484301)) (node (node (lf 113811198828687) (lf 16912449543) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973740181) (lf 123155906297940) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995624981) (lf 90170020102166) (lf 51132995624981) (lf 51132995624981)) (lf 2040053)) (node (node (lf 2214797335) (lf 131950321729590) (lf 2214797335) (lf 2214797335)) (node (lf 1423171021246464044) (lf 8855274923874838855732) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1810525) (lf 7969885243834116915238) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 1335331) (lf 12080021548) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 1117024657037197396) (lf 127008023060679) (lf 127008023060679)) (lf 108203214782563847118798918) (lf 3359035))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 16643981396) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893198023) (lf 7674638246268285353998) (lf 13893198023) (lf 13893198023)) (lf 17114718439)) (node (node (lf 9731956877) (lf 138549069389948) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 837768490630152236) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 114359276273686) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17114800375)) (node (node (lf 12416458905) (lf 113258623828046) (lf 12416458905) (lf 12416458905)) (node (lf 17114325151) (lf 1008908577555300406) (lf 17114325151) (lf 17114325151)) (node (lf 15101255839) (lf 7010609525898806263864) (lf 15101255839) (lf 15101255839)) (lf 3326221)) (node (node (lf 88859811084653856798556166) (lf 112161863598126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 9372081019704308629600) (lf 7047094345) (lf 7047094345)) (lf 66528037642313) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 138550545711156) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 12617474108) (lf 1663115) (lf 1663115)) (lf 909421)) (node (node (lf 1006739467) (lf 12080685108) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 139654083887216) (lf 11879702697) (lf 11879702697)) (node (lf 114912858317001) (lf 6789122476433113088020) (lf 114912858317001) (lf 114912858317001)) (lf 8892402629997261095088)) (node (node (lf 10403111059) (lf 95666437783598) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 1035951066443415596) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 8117414157129253093408) (lf 53332287348809) (lf 53332287348809)) (lf 1121531563521802424)) (node (node (lf 105014166282391) (lf 1035951068658057312) (lf 105014166282391) (lf 105014166282391)) (node (lf 104465954111648) (lf 9372080998813587701818) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401323032608) (lf 108864268189756) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 117660227125306) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 6493974566855176880140) (lf 121510062301381) (lf 121510062301381)) (lf 1941613)) (node (node (lf 81000834017446539126980612) (lf 14362402902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1144013272002838580) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 103364025614356) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023635)) (node (node (lf 10256632912558071889926) (lf 1116991672560844852) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276699) (lf 8486421103894734667822) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 7674728330355460833316) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104597410012)) (node (node (lf 158331889188880) (lf 12483543098) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953868503918762827780) (lf 9298167932724164952142) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906709669) (lf 120959433146436) (lf 15906709669) (lf 15906709669)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 26941189349415) (lf 13825114190) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 127552744914956) (lf 1695823) (lf 1695823)) (lf 7584211023)) (node (node (lf 7600842271574581174406) (lf 17046683655) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716973625493) (lf 1117010365936238678) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 96767089967126) (lf 48933972254741) (lf 48933972254741)) (lf 2007221)) (node (node (lf 3825410069) (lf 918836587491065914) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 1035926877187506228) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 127554489745446) (lf 68725718556749) (lf 68725718556749)) (lf 3514795)) (node (node (lf 12013838499) (lf 13825065004) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1144052852273938516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 135805324288167) (lf 3522875))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 131403519221903) (lf 126458199326806) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 8117414147233648443406) (lf 13893165199) (lf 13893165199)) (lf 17114718383)) (node (node (lf 10805715085) (lf 102263507337260) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1008905279020367916) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 87971265249306) (lf 119311441748119) (lf 119311441748119)) (lf 17114783959)) (node (node (lf 1269787) (lf 1117005966212005966) (lf 1269787) (lf 1269787)) (node (lf 140200551768223) (lf 1008919572671742006) (lf 140200551768223) (lf 140200551768223)) (node (lf 2089175) (lf 8117423177522647384120) (lf 2089175) (lf 2089175)) (lf 3260687)) (node (node (lf 783718705347707014) (lf 123156980039726) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 9932922900) (lf 14564270279) (lf 14564270279)) (lf 13282196226605859799080) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 13825065014) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 990910671921840216) (lf 44535388872717) (lf 44535388872717)) (lf 909355)) (node (node (lf 10403029131) (lf 12482723845) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 98966650126380) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 6936723450620822208532) (lf 132505178595529) (lf 132505178595529)) (lf 974965)) (node (node (lf 14161240211) (lf 1080959575597105157) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1135043453861691436) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 108862389141536) (lf 66526963769429) (lf 66526963769429)) (lf 1024123)) (node (node (lf 12819112095) (lf 1135030260460388448) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 9371873843126332932172) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 120958896275516) (lf 15101305041) (lf 15101305041)) (lf 3244321))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 136351925076026) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 90169349013516) (lf 121510062301325) (lf 121510062301325)) (lf 8389501005)) (node (node (lf 112159850864772) (lf 15436144742) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286613) (lf 139648580960310) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 108861583835156) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 118208171548823) (lf 102263507337270) (lf 118208171548823) (lf 118208171548823)) (node (lf 855787295844155546) (lf 9298086850338686091310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150593986187843141784) (lf 8117396146029278461990) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1139544861982818492)) (node (node (lf 1297089471455625232) (lf 14362591318) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 9372081009808703979598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443285669) (lf 127556637229126) (lf 16443285669) (lf 16443285669)) (lf 3522869))) (node (node (node (lf 204807) (lf 3219847) (lf 204807) (lf 204807)) (node (lf 34637904994319) (lf 131955220676686) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551622) (lf 82472901722126) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7449927727)) (node (node (lf 3288473615) (lf 10603642885) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 1135033560538775654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 7010609507207108591638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147479)) (node (node (lf 5973155865) (lf 1035930177802911802) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 8855401024664405458996) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218701) (lf 104465416306736) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 1351717) (lf 15435874348) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9371954913417183887446) (lf 4899528773) (lf 4899528773)) (lf 1108016365787996358) (lf 3178821))) (node (node (node (lf 1187973) (lf 9060139013) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 107761669537806) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510992464)) (node (node (lf 14027071633) (lf 123154362794028) (lf 14027071633) (lf 14027071633)) (node (lf 31339772813353) (lf 1116994970222805036) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 101165404979226) (lf 119311441649815) (lf 119311441649815)) (lf 66528306077785)) (node (node (lf 10671579283) (lf 123154228576340) (lf 10671579283) (lf 10671579283)) (node (lf 12819341473) (lf 1008923970718318646) (lf 12819341473) (lf 12819341473)) (node (lf 2089119) (lf 114361557975096) (lf 2089119) (lf 2089119)) (lf 3227925)) (node (node (lf 1035923583015338118) (lf 138550143057966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 11006861348) (lf 15638012101) (lf 15638012101)) (lf 132506789404873) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 15435874358) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 6493893502061884063756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 109412288176133264657432618)) (node (node (lf 11476787339) (lf 13691297868) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 123155906297900) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 7674638249566820237332) (lf 132506252353741) (lf 132506252353741)) (lf 974947)) (node (node (lf 10182981044251920580612) (lf 98964972421172) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 7896017207143898185774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048106303450790821912) (lf 127554087092256) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 14020088513050675347548)) (node (node (lf 10671579279) (lf 1144040758115811430) (lf 10671579279) (lf 10671579279)) (node (lf 13624729795) (lf 9371909871923351961676) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 8117540274411494113342) (lf 15101206689) (lf 15101206689)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 13690896460) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 96766418878476) (lf 130305886822541) (lf 130305886822541)) (lf 16980517101)) (node (node (lf 81605370723237347941498886) (lf 16644087928) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 1080976071359070284) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 127553281785876) (lf 1728707) (lf 1728707)) (lf 8389566549)) (node (node (lf 963857191877664902) (lf 8926167094) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33539064504365) (lf 9371954891426951331886) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810587) (lf 103365233573926) (lf 1810587) (lf 1810587)) (lf 1720444884832141374)) (node (node (lf 15100813471) (lf 16644292728) (lf 15100813471) (lf 15100813471)) (node (lf 98530627489893313900199942) (lf 1080987063388209236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155989450916) (lf 127557308317776) (lf 134155989450916) (lf 134155989450916)) (lf 3211577))) (node (node (node (lf 204805) (lf 3441021) (lf 204805) (lf 204805)) (node (lf 97318524510375) (lf 14362001492) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448519) (lf 7674584203072756809742) (lf 14027448519) (lf 14027448519)) (lf 16175194343)) (node (node (lf 5435957261) (lf 10604290132) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 1144050655398183032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 104463671476246) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 14563877015) (lf 112155823800325) (lf 14563877015) (lf 14563877015)) (node (lf 12819325087) (lf 9371954894725486215220) (lf 12819325087) (lf 12819325087)) (node (lf 2089185) (lf 114361021104176) (lf 2089185) (lf 2089185)) (lf 3178765)) (node (node (lf 810740302977712260) (lf 17046683692) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 9371981940512506298464) (lf 5436416069) (lf 5436416069)) (lf 1108016365720617126) (lf 3293509))) (node (node (node (lf 1253521) (lf 1294341) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 138553498501216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 120955809267726) (lf 62127843434513) (lf 62127843434513)) (lf 13577312604388730732592)) (node (node (lf 1812111379) (lf 139646903238700) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 1135019264605519916) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577650887) (lf 118757591285786) (lf 16577650887) (lf 16577650887)) (lf 13872496543863466033208)) (node (node (lf 12550627475) (lf 136348368306260) (lf 12550627475) (lf 12550627475)) (node (lf 12685090993) (lf 1080987063388209206) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465017401502) (lf 7231979464182001549372) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3162391)) (node (node (lf 3825541159) (lf 112162266251316) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 972868785621631014) (lf 1663051) (lf 1663051)) (lf 16712081641) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p28845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8cc11886b5097612f40174f1d9a2236442c48d949e37194c2e4445d81da117478cc0a101953c5e36385ff0e15379e200847708b51c563638de70b711c4e38986a90e293c561f783f507453b8e2958ee29e27198c24986909e23198c24c86909df70c3c16a47cf844e0d5c43387cf0faa3bea3a8c7170ea13c3e0ca81c49e1b151c2a24f0980823ba2783c5ab0cae1b8c7844ea186b23c1a42dcea110b53c2e0df838e9e13078c2e44f078cb61cf638b873c9e0b253c2a789528e431c5c3904f038dce3bd23d4c83f0f513c066948caf057235b277fc03b0082127c22647238e2e1c8a6ecc2291bb13bc62fa86e91de139262fa87f38cbe1a3239ec7211c921cf23e3c83f0fe51d463a887c69dcf00f401f8ee69dfb1c6c114835506393bee4398e769df318a43484ef78f5a1f326fecdfd0d4d3bd633087429de719841b387429de3197c2ec4eef8a9237ba776c6eb0a4a1c2a775c66505261a32774c6c70bfe16e2773c30f05b502f602180bc9d67194c2e3475790961d5c035479b8ffa06c43e9879a8917122c759806a9dcb05740454ec9836e3b24290480990121dfe42a877e9dc714b40454ebd82ce3af2770c2ed1087217442186a69dbf06c4763cec70f053b76405877590ae1dd257ccaf506822be276dc3e10a453b663cb81b89daf03f40984ed582be04e271cc1af0ec338e43b04ed38a5a3b46253808a9d9f21b43ddc8530f75211642988450d4d2036425880c9d9b1e4c3b4c8550ed13b2e0d88ec9901a3b1e42587969d8b208c3e64ec38fee3b0642b87609d7f05a475ec0f501153aee1a1834111d93ae607b808a9d6f1d8442b87808eb301ac3ac880e9d673acc3ab4eb5901a3ace42587f89d6303b40454eaf82d6022a756c297052a022a190c22706860c82755c66504f50e8625c83a1079539ce3378e729d531bb433387429d1b1c6c1ab881a90633a343a1480790a6201a30fc64f08f2187c41884569d4f05ac10e8ea581f2022a727c7d50f9d208e41f882290cf1c6c1ab8e4e8e7b219c3e386a18e321cf4350831c9d4737d442c4ea190ba205a3f7c8690fdd39462d58e509d3f1b6c329873a9d3b0ef42e34e9b8c7e1cc274cc3f7011539ae23985e10d15372e6e483391b960aa47354e978f261e2e42a878a9d2b1e64749c75900d53726315823104663722748c7970f83212c3e04831906221743f847c590261f12747c6410d153a3635883329d17193439d4e898cca1a42419c8330c3d2d4e35f8b528e971d2c42d4e8788f219ea3a8c75110b21c82742c22d06ba0cda741c22d0c591d0638c87409d0308cc0c083389cff020c04381c490371b7c39f474f8e9e206a73ec10f028139ee32686df0e7539d628584e68a6718e473a873a8a5f14bc04385329cf3196c38c86df06b61cf273bc7190db6194c39e45cb8b56172a394c6370d7e1ca273ac4550e4939ce1b587429ce3085410785ba905f1d44417861e8f57187c12d883110ba1eaa737c7270c3e2164434882e9cdb0a4c1c64e6b8556103c206802e9cd31024202802e9ccf20844364e658dba1cea3f6c83f0fd9398e0be83369cc319e472fc85b10ba20e272ecdcd106d396e3268e598e321cf272bc6cb0c8616ea72ac0c7045a0da413d47c9845a09ea3a6c2830cf51156724886684bb16ac3e487cd0e961d343d5881f106609742e584550c3d208642988209ca70894141825a9ca30ef42e54e479c8e096a727c2a10639393625b84e49c9705f419d473b8e321cea724c86910b11eb641f87ac9c8f1eb441f886e9c8b07bc33581f29c87013c0f7866b1c193906183806b0f861d6641a875885bf0e641e642d585aa1ab416f4e3f809e084413281ee9c7b053407f811d036638ee3ba8e3990ae1e5271bc0db035d042e086810b0d6938d615183329c6700f4364812c9c6313b427986b49c5f00f40b1808a9c3717441f88e1a873f01441cf8403079537561a18dd488cf119c1cf83ca9c5b38a471583d1079e117c1cc84429c570fac1f684429c53119c6e34e27801e000426883a89c37013c70d4e25809e084c045412582120492711c2090601388608481630249387e203862c9c3b020c040806f1c3707cc01683ce9c330fb422f84b09c2f01441f8808a9c2b347c33a8d189c270de46854e1182120b3c09240b1807602c2707c37b070a355a3cec8570f39382e0278e0a9c1b083c02781cb03e5382e0f9801901151f8e42a87e29c131b9c703449b8936022a703c66f06ca1d0a702c6430d961cc2701c3110626022a700c3fb011537fe6ff872710b21d443e38841063a186c3534dff8c22184c353831d1bfb211442987ca9bf7041c0954df980fe14c26fbc4b70a1613920bbc17702f600ba6fac8690f8d12be6f2858a895312a404184ae9be71c641ac865b04521d046ef83209be30a8c16e4def8a16162a6f6c78310961db26f5c4070a8937a618782d89bcf0fd43854de59b9a20526f1c6c50e6537861d9802e9bb71b0431c83450e41375638c8ddb0ea221646ea87c90e9621ac39f87410d2e183c3904dd5863e1a746ea4ddf90d6377642e87c89bb71c643e38867063e1a8439f4dd9853e0c726ebc4770b15375619086130e41374e3b488550fe9374630f886b10ba20c26e7c6b90c6e1c826e6c86910cd372e2a286b3067137262a284bf098200ba6e3c39f07a5371620083bd08ad) (q (ReplayFast.packedGroup 6 0x3fb61038e929ce70dac1168e730d620cea7a3c6bf1e8d3fae19a83370d6218a43a14fe98eca1de27f2ce931fc93f9e369873e9fcb203c28f4fe38c6e1c92398c10f02750d361a687309fc31b4c7ea4fdf8cd21bc41e485d69f370d044244f9986c20d2c7cc8f9b0e613f76366834f0e613f6e0d683869f6f18dc7db4fd9854612f471a4fd78e961c9a7eac71f08aa1cfa400c80110d53f4e2928fc29fa31bc435a4fcf8c8a3f3636785b89edb1b1c7b64fcb8bc23c1a7e4c6390e3d3dbe3638f6e9f8f1ba47dd4fad86ba3eb27e2cf3904f53f0e3758fba9f831b9c7dd4fbf8a1a139a7d1c2a11f453ef628684d69f771b24187870e9f73056409c4fb78c722bf27dace671e0d3ece2d586e310893ec615183349f5f08cc19b4fad845a3e127d5c8030dfd3ea6308871e8fa31f443bb811c978f1ae435f8bc69d2b3a540d74fa783c6350a7d2c3b909d139d625b8e749f470a745a34de98d9237a27d0c15f027d3e7e10981f49f3b020404281c49f37188431288309f331aa435687430c520cca7cbc3310c593e5630a873a9f2701fc2594f9185460b627c7c15b02713d6e25b8f5a9f1b0a8c35a42b18fc2200c42284d905621bfa7c5c86b0e961c7a7c4c09901613db63748f6c9f0f1afc36e850b102e16327c2c3491c693e0e35a839d873a0eda7a4c35d1e913e06187870c902f205c40a874b1b9a3dfe38f860f0e753df61dc84e49ef717847bcc3b90bad3dde29d86b49edb17cc2eec5d70bba18843358e719ce23db40f74f7588aa1c827b9c66b0bad3dc60e781de9edf1ba42f9870b0e1a142418884e50772175c2ee86211c8a3db60e585ba9ed714bc6dd4f6987320f2a76bced710c53d9e29585fb0e153d9609c85069ec70d947544d179a32345c2298c5c8fcb1f943ec83aa9ec308540f74f5f83a607ba7aec3a90fa601aa7adc50d09c93d6632186cb0e5d207642a86fb103a21327abc50b0a961afc25b84e50e3e1d2c40247158c0a1c521dac645076a16e279fc6431e7d3d5604e80c89d671b1475983fd0e1d3d4e3a5884e9ea3043c7a7c15d02713d360e18e029e9709ec13e822b03e53d2611683328f63347c68d86f91a190a363aa87b105193d1e31c87269e8b190c2dc4f438e8a1daa099c1331e831dfc3a44f3f8d9616e279ec6cb0c86154c3974f3b813a032a420c6e110de21044364f3985220a3c04548419046201c42084e50bc214243894f378a9a3cd631b871e9e67191c2aa872e9e631bbc703485188ee2142797c34b1c093cb607680ce9e43191c3984f1b81ee071276bc74f0b153b4e2a58dee9d7b06b41c74eb38d8a1c3274ec10f0271394e35d85170df538b628886fa9c2708a41924e118b7216f43678dff842e077a6ecc399079d371628686fa84bb197412e448b8092122a30fc4010c3d14ce38b853290d31c5c6ff485d80963c8242bc4a51da521563708e9c90a7014471648518caa3712425c5ab1e35212638d8dd8908f011476b48418b563aca41fc21d1d790c8638d8320907b1944729481b8e32206a41ac1631c2120ae1bd8e12823b00d408e45c78b56171a0ecc03703b1076e01b81da875700e41d543a980720ea21d6c039075902be01980ae815700cc05540ad806602b2099c045026504c60228130826b011409a412f808a04ba090c035024102ee02180ba817f010c05f40c1808603020f3c04703cd079602381e4824700d409143af80720eba0f4c04703d1047e01a811e878301241e043c380920f0a1dfc049077d0f1602483c48e7f1c6439f45c98b561722400c85d10011d6e434875a903b21a440e4013906a004a3eec8350fb91e9641a87a48f3f20d43cf4765906a1d92414c83510551dbe41a876e8ff720d43fd47e9906a1fa23a3c84b0e8d1f9e42588288fb7212c3ed47a390961e8a3c1c84b0f051dde42587768fab212c3f347b78faa1eda419c83f106520b641f883c9007214c42847b590a61ed23f0c85310051f4e3e987e090231f4c40847fd8fa61ff23f5c7d30fd5204e409882c8f63204c3d847a790261e9a3a2c8570e891f6642b87d88f1b215c3c647a190aa1e82353c8490d4d1d7642386a68eb72104353406b8eba01aa3aac75b00d51d4e3aa806a8e931d4c03540138e92004a3a3c74700251d163a280129e5721cc72c431d8e360c72192c71b06490c7e38d831e86471c6c191471f8e2e1c7a393c7170e4d1c9638b87249b9f1c5c6e74f1980963c6276ac04d1da93b9e3648ee69e2719047894eff8c823bfa1d0c0510741390e1078e429c8b013c7224f2981e202c216fc05105bd39563388e549cfb013473e4f278cb23992714c0511c51119e02884669c4300f47104e1b842a386a092c03d02493c9604b80b083df013c0f741f1809e07c20f9c04f03e507de02781f6879f01441e743d380a20f4a1e6c05107990f2e02883ca87a301441e84dc780a2371a0fac04f03e902d601d80b4825700f40954127807a049a066c04b019937ee01e8dfa8277013409d413d809a04f20a0c04d028104fe026813e819f012c06740c980960322065c04b019502ce01d80b2816f00ec05b4129807a04a209cc04d027104b601e812c83bf00fc0ef43b780820eda6edc7171bb51176025845c9dd318f4774423d848208f461b4f23881618b2245c3d909153c86064809f014302843164f1f9aca358437c8d50897b) (ReplayFast.packedGroup 6 0x4364640805b0df231ac83982af058e314c764c1b70f2a1dd408e405b80aa015c02d8ec8822731f40238c65009231e486e85c30ba2175486c8c810ba6011c632805500ae016c02c811318d61be40db87970fce17b2089c15d20e604f415381130d6943760238c65009231e46ec8e0d1c3616fa4c3cc7d008e31940248c79130e25e4286899521b2376463b84cf18a6436e0838159027943662e885d50e15174e0238c65009231e42c0858918f60fb422f90310a02119c1e8802b005a17442e9813d010a01fc0f78e1909561904346825f13c143560e581dea1a70aa411883329ec3177c7b085d6a18f170410d85b8a18706047d750c18dce430a7ecc0f701f20e321d8c641093a0ec42234fc381d23d524f0c6870d0618b23f7c693070a1c4a25ece030116182c389436d8dbe39621a6c7ef13e62784367836d13ee18fc1a6436d86da27b425e886b0e9627ac2ad89ef2182424a25ec36d13da431c4fc89e1097a27d436786d31116223474f873f13e20d4c37883491fb112f61b689ed13c20a8c364888d11161bac25e86c905460d247e1830f067214a481c82d893c327841b689ed0fde27cc86990d513e9435e32f85f50d154356375863d0d8e17fc78b85bb0e1a38c410c82a903bd434e79789f721a621ac3a58ddb1389434e86389f90da60db44f6873b0cb227a42bc89a8a1971dbc3c850c786da27b437787ef13e63ec633090c286db26a41b6857713f10db61b689a90dba432c4f7873b10d61d2c7d8833d21a6431c4fb50d39352432c4f7836d0dba1cec435874b06963ec67d88e0513ed3ec60be90c7138a0d144f0835f1f61433e7ba873aa18f405c4f5436d9352431c4fc836d0afa3aa44f4865513e1431e4d486590aea27a284bd0970e2614ac29686959d5a1a4e34a86210d25425e253859b094a380c3894f798c82127c34548558b5621527afc6c51d353d5e28882f91af53cde3598f368fdf1fbc359909713f2222c44683611e6f14ec2a08dc90675279e38f8f530df520de14e86e50eb5207601481ee8fdf1fbc86789e30dca27b23f7d0cf21a620743f786310c6627dc86a89e68fdf433c8698f57103a27bc84b89f90ae627a423e864f13da1fbc33b85e1106e4364431874f13d63b4c86b4837a12e27e437389ef13d211f432790ad13ce100441b89f71e6e21843e3885108ae3de44f84837a12e431a3f7c6e7215a20e441b874b0fde43644f3840110a23cdc22b89f113ee0ee436285d71ebe1ad286cc9eb2126435e4fb90d58d8a3cca40ec9ef212e27e42b989e913da42b44fa8511103a27c484b89f906c23aa27abd09713f2433c869857313de27a43338f9913ee18c44f689f1077a3d5c4f5481d8c9e16ac2f1881ca1a7425c2af89f8a1a3057409f50cfa12e15bc4fc50cd90c220b433b5097a12e27bc865c561135143263ab8ed8a13b100422b5097a13a193439d886b0e96425c79789f6a18f3e644fc50c582fa0cd2861c3610e85430631c89c48f5f393c795428b81ba0a2c0558ec10f5d42fe72c8617063913163da8803108a0b0c26286fea17b1bc42eb50bb8be2197c34550b9853a1d6a85bc5f30e2142d61de8f2710de1f1c22b50b38c7a17fc2dd82cf0e2542be1a78732a15b42bc85689e0a15f42bc4fb8643215e3f744fb50b1844e0c72857c6bf13d542b636189eaa157191c7ee50a98d620b5a851c2a32145429e2038e810896110c07980b0a14b05fc851cdf105ae058c09350a19b9a396284fc6450886112c2dc80f30c0e1814045509d8dbe278a84bc631212d426e36083410e41426672e873aa12f424c4f5509589721ad2849c54b21231afc38f4f5f8bfa3d7c2ef508f9daa0444089908d8e0a1c0435a508b821641da844c25903c9421e06a81aea10b04f4841c11302221ad2840c09501ce02c283fc3bf0ee31fac3b8507d81fa0482226c6210c4e111a222c44d0c461112216c441085a18b23cdc0e30f36121a83dc2a904620ce23bdc11d06021f143bd507987ae0e5408f9057075141de0b08126a0eb17140f3507382ba084c18a50718efe04ba837c03301be1d22836c6250c561122835cecb0a3941a61678128a0cf1b3c2e050658fd61e22831c3a90fa61d9a830c0f90965417e21b84b2a0bb03cc258505b825e00440f2505987e20f4282bc7d30ef941560878ed4a0a73ffc09385390d92042a730c6311cc141461ee8756a09f1b3439b504d885210e4316504b840a00dc02281491d25412623080cc8ebb208c3ae5047822a1ad2822c0fd023d410e08f8ff5108d41062d08530a07f083c0f7503d89ee04f281dc4df0a6140e60848126a06f1c2418a50359fd2047a819c0ff023d40c622f8501079540be04b80b2a05b17cc6ec502b811e02f405690299d821daa813c11d1fea04c2812c399076d1e3e082817302621e0c3c75023812202ac0b990218f161d7a80fc09501ce032a350c8330f9a21bc350501d8d3e1a9480dce592033377c18e4e619cc21c7a80bc6bf0a961c8a74cc0411d3140563078e58a02737f442450118eb62132807c105025d403604980bca017133408f50098eaa204c2f750078c721afc39050059ea61c8a6ecc3eb1bb1400e2dc83b51bb14006020803b088d3ffe0b2812c9ffb05a4298808303893fee07780b69ff303a40674ff7823a3fd63ba87809fe7039c05b4ff18cb639627f7c29d1f65))) (q (q (ReplayFast.packedGroup 6 0x190c28251b38a8a12e42bf51a9a3520c6c4dc51b1868628c28d7c645089146a618d91a90a9627028d6c0e91e7546a618d89b49d570a4c7554c5382c2049c81c810d0a892fb60778f2486370c6c0df81bb0a8e2fb462c8407032e164435586af18a6422c8d488b111663cdc5188577150246b46d084cd196146b61ab8a1ca35306fc5304c5398b2101c6294c5994c2153c5214c538ae21aac530853107ea01f403a852f0a8e153c84f8a4297db06fc53f431b8a8e46a42a585491496101c18d86af0b23062c2a244d39b9a3c9a18dc54b0ae229d42bb8a950dba062c38c85470a92152c5258407032e232446281ad0ae215140ca857514ea1aac25a8f3714b6142c8458a391e4e21b443888070e9e13942c8845318e631646298bed0636134c42251a98a8e229c4548a690a9a28fc2038197032a062c0c885770a8a29ac35586af1e6e422c51691a923570d5c50c51a998e632c467d8cdf012603f482291a782e61e2c3b94ff581fa3fd2822c145208944d6280813aa1c343840975047879644d41e74117822e411a8d2c4192347023c06980aca34319142dd519f872a458a8cec1c903c9466e82680b2a33300e41ef8e92803f007c00b816507f2022a4cac9950159465e1f7808aa32b19ac3165193812644928c8c03301c644fe0a3913ea31f1c0c383810aa31b06440e24979834a25e28c5c3ed08c20f2a8c4c46f032a407a76ec11f1dba147a8c3c7eb00d546163b180ad08220eda8c1d0510eda40328c0c2af060145fe6f6812ea2fb170c0f9517b804602c28bcc0550a3940de0b59036a2ef17440f9517582d61c241fe8534931b26340d7517381de02ca8b8c11d1c7738ec0d7516f81de02c28b6c39907d60eda8b5c433095545a61fa8530a2cf037c20b80aca2cb0244056514d829a45328b1c3d9077d3b7e0a38edf02614586110808aa2bf0524106915d825e456e18390e18f8a1e1a7fac1451fea4382398c1850e61456604780d30179455e2ff91558c7a1a328a9c1af1d220c1a8a8c3ef0795453e3ca81b8a29b03f487a514b820e015a8a4cec10fb2451e20d83a9001e02b2881c109220541460249050803b005400e808a9c6738cc09351458216049a82ac19b20a9450e20d80aca28301fc0418538a27f011474a513d87f203dc255513b9086207c2e55139801602b2719ce3302150b4602483951eb90b1e09482c705a21ad289bc3991bb20f2c89ac6690bb144ce0a69032a2630b34710512f8132026c316512d87f244ae0af84f50a6144a612c80baa1ab083c86a51278f2e06ba892c4530179448e12a80baa1bb00d486e5121806a05441f290dc9eab0e542e283c0833b06747aa511f807603bc045511d8f221d94056511b84c609bc316511983361cc288bc4e1026144560798429013602ca86fc1ff21bd444e2c29111899a41aa887c599038944363aa87c50601442e01b814b008a0fa47f65109828e041476f812ea20f03fc0a884cd220b047c76e851c88d711ac78c510382ca049a880c46f079537e60418df8a1ff07ec0e481daa1fb088410c85baa1f711bc79d5043828a03f48214ff59fea047a87cc4b10956112e320844aa1ef027c13180cca1eb06c471d811ea1e70fac2378f689c0303e470050f184ce07c401280cca1df00e41f08e92a1db024c05d50eb85a221f2874c1a910b9439e4e189af06b226a2872c2b7029e0472871c14521c303f409750df85ca0c0286ece930ef2047a839c0e7012a0322838c1650a71417e0ac8107024d40f604a80cc9c7b05ac1f785389c4705840964e1d8262202428e4c7d81a63a4a63bc769017526563b081b0931b41c43c94987804602ca4c0c147026125e6232901e92eb3b04055488f911e2244045493191162234045487d82c604b243ac06b0fa60eba3acc3f301e610cc259473781e6417a2eac0f30955174e304868a8b6f0fec344856981f212c2282c6cb0e6d13f632686d31cb1014e022805318ad0f1e3ac851c82271d543e28e2280b71884312827a80af057c81e4053809231e4280805280ab1f74407405380aa011c632804918f2014c70d8c8100ae31f402d808707d604fc09e8c77021e041c62c8c530d8e133c4c089750df21444635897920e606fc1578e3d18b9016e02b8c7d009231e40238c651c36320402d813d028205640ae8c5318d61c4c37c8981131a133c2858c77132a15a47b4405b80aa041c62986c70d9e01540238c6520e631ac37c89811262133c15c8c770b6e318202bc04918f201540af83ef0d8e14d202ac04718ca012463c805502be13dc1f7813d0056420c2ea83ce80ab012463c8501008e319402b8213042a1c4c6358c7d19021be44c0805518ba056c09f898d037e142c4c34057809231e40238c6500aa31740ad805b18d6015c09e8029210617540f94057808e31940ad804918f2141402b908303a604e40f983c7037a21d4712405b80aa31740ad804718ca012463c805b0226141484181bd0271044e09e8e1d0baa420a02dc05518ba056c0238c65009231e402d81f30052074c02b813c80b731f40238c65009231e402685d10baa436464090830df204f443e83c70115015e27e85050d6901560d6804718ca012463c811309fa141435a908303a601540f981f7010a0844109813906c60e3a02ac04918f2141427e86b509be31f42e9804718ca001c02a80570ba2) (ReplayFast.packedGroup 6 0x27522e5c6530b953a861a182270c723a82089c20902254a2e1a19006a3e30d048f8520d818609d2905c1df24164832878c21121e14a2607480ca98b3084414c4ba18a9e3cd25cec6f50a5e15645ce8c5917414a1e6ca8d990df235b2942c4b724e549de37786b498b3316493b52838c7e1cba190cea306414876918921ca5031f8442f8f34a4ff0b2435a527d98b229fa93dc76f017512860ac84a0a4f3196c7ba51ed8cbe17c48f685b8a4ef14346e05275997a37042678daea41305f490452738e3249ca352c71b1bba1a92117c22f0a8932ee43e8cbaa4b3124c92c922e966b196c59a50a1a142216280ec7cb203949ce06286a7108a393c80ec86d217d031630d901c814b03140524b358cb22cd28f8d1f110913a0e3328e82a4e336546c584cf195d49be04780d3015d49b61fa8538a1f3131442f46a58d4a210a25fc5f10d1d08be25f84c1045e18b2800c07d008200ec03b90f9200148be3208493245d49ae2498403088d3fde07e81451fed42e636c90b8a4d3199c2eb50118dae40446e25231808200fc2e0521da43a48c2931c3a524c5499e1de913a9f7f12dc7df5265880e1122931c7e109ad49862a78a4ca4bf143492ecdc524b7492c26b5259a10211c292bc7770ff149568b685b890d30a8435f8868a4a71afc38b84b719551a9630d86a5063921a625b8868a4a30f9c864524f8d8e431a926c3e70ead492e2f083a50b710da61168369066d492637485d6a48f191487b48698dca21a2922c04f00a2177a3d2c1e50f4a1e12921c6d9053a1312920c1e310793b0e7618486a47f072c0f846d58c96178c36a85c8884b00e40198424a47b3b340d849958122036c4ca523b81fe04727fbcff7025d3b2607f814d1d91137601a803909b932ae2d58caa8217042c095422f845e08ac017523988f246da8f7c6cf23dd48de2d58655106548d601683b3218d371635d8dc4a4271aec9094fbd896e3ef2919c64f24653c8e3388f229b8b1b5c6e2523388f219da655c6e11089131635d84c499530fd41db4ca79952329c6555231a0ce48c42dd4fbf8dae3efa918c3f7076d48be20184489c3f190470f40b381e202ca6b9c63b106532a665584cd09a235ca653cca7099632a2916c163207148ae5468a910bc62a1a743c64f1d0d37863678de0887f10ac21f862ca45344bc059522781e202da912c6210c4e110a911c6510cf148862f9921f8dd217626f0c6450b7237842dd521d83ba00ba90dd0c724160eda1cdc39b076d486603587fd090d485e36385f31eda16ec2df83eb073219141db5215952629dc909c6d70a1a1bfa6bcc0f31e4935d62398444995735e465584cf1ae94846359832b0a89483e86a85cf0b75483630685baa417431c04483f703be16ea6f0c1dd1bc1431e2e090c703bd2ee636986dd177148261168369067502d604b80b4a1531aa4854520782ba04ea902c5e10cf11286083813a8937128424d520386862742900c6e70e8547fe31086a90e853dd67ba8e589da3129476851fda1363a8c7cd51f3837e0d8c1c650b1853e0cfc85851dd85f21b6437e513b8b5644ea84fc6c7213d3e2e3188f8aa2f318c48f9511387c245e287ac14d21e93b760aa911282a3054476e42d187ae0b42163c163058d1dee0a7877a8c3f18cc30f47af8dbe1eba02ac3db00a9474e0ab91dca2930fa48e94edf820a3b7a891c0db229142ce04991228d931b248594fb9820e3ee285ac6592169400e3229002a3f70fcc812501d8c2a40728fac2a123e93d863338f6086db19341b651df82ba477a342c21f0d09473e1f491ce9d73013475c519381b2464a892c0d922493d561f18f54a26f0fac89b51178296445a878c0eb21e147e60a6811ea057034c8155075840241d27b3c6e91ecd47561f891d4a25b166c8965037844240da8bbc21522ed44f62d3913c876310141d850fb833e43ea834c16320d1215632a8854a17718f485d503187da40c27dbc6311f6d212e36d884a908f05144234835807a20d24f2c34d13c947de0b0903880a7010c029503d81ce40f27b4c3eb1ed1390e0e58e4285bf0fac16f47af86ae1ebc43351f5844e0d5c18e4f618dda3d827c5cf8b06d9471e15391c6a3e73dd41b6510582a244128f8ce4f10ca1c8a8f7c601076947b68b685d6a3d710bc2dc51e98d963cca8f3c5550e694796307861320353abe1fe85388a3f0874757405582960e5427083ad00aa147a3dcc8430f720bc2875c16321d546868d083b6a3c703cc05b48278fb2209a8f0c3ed08be0f428efc3150dd604f2875d0eb2289477637c8306a3b7022404381ef005204f28ecc04502961d5a7e6cfcd03bd076610081c903b143de36385ba814303ac06690f701411a163428298a3af114c06c87630ebe1f543b483bf001e02fa8eac5d107993cee0768465033e3cea805c0ff02a2402a8e9c20d23a3055c3ab517ba2f6049a8e7c1570df2148a004c0390fb61d5c00483a8a39b03c47924dd39ba6121a001c001000605ca3b0c7611c6d472e0798437205d007e0b2801f024d380610f8e00a39303e410f86890531471e152802ea07f072c81f51c588ca470e07684aaa383198c20191bf8c8218b28dec17f005d3ae60ad8eb8a2f345e41d451bb8dde3bd28dcd11b01d621728dbc401083d46d635586af0e1d45fe1f683cc84fb4034082917e84eb09f431482748a0b)) (q (ReplayFast.packedGroup 6 0x191c8f34b3b8c7a1b3c90e4b13a3ca3dd2555c8590c2e37d443340a5814a2aac4dc836715012aae59d8b130c8628c41508b130db20294555836313de2d7c80d4aab96263f745188e05067a03145554b9d8cd642f25afc33d1c092d7617c921296272c4c59dc0a506be26e2589ca7f14620a84052835325712c3e25b884495f74054308861521421c7a56ac27903c20bc2553c86d18322112494c6411251265e3678ae29253010401d926b2001029650e92bd014923de318871e8f9f01fc14c41b385464292052c1b31e5e0292196c30d06163ab404584a30d2102960d98a81014a2ebc05287cf150206cc35d84070c8a0cb40be857115f61aac25a86b30d5e48c419d8f370c52013c4cb924511ee24a448a8b0f21720d6c5fd432d83662b5419e80a50f9e2a0438c86d9154e2d74609832d140e0be4921886d161613f459d432d8c8a101c32f85f12176387c94d849304620cb4708842f23652b5605287cf1502101c0d98b9d03662c4c86190d30c8a2b543569231246a2d7a5cec17d0ae20cd43598afb9e1a2bea589c2ab02fe0cd256ac1b32186434c36c86bb15aa2f72587c98f03c6245256ac6450a8e304402090a6814b1f3c0d9822d014a15645d6833706761ab415492110c46103490d40a583662b5411687cf0dea101c322862d0cd62c4c4dc817d24121ab415582a92422431c587843d01492c4e203822d0c8a18b433590d321863a147a4817f0d5a2c3e3229231241648d4039802e95ab08b431e82930cca2c447758e831e464a6c13d86910c02117458984aa8f9f06cc1a48e350c4a3eb43e78ad515021bd429781b306920a8c19a817f02fa38d431286cf2462430c8698fad0d762a9c58792931b422e842868b9d17a630449554bafa4fa15641a6835b1b452a9e1ad8aa6975b05f44dc4b3d82ce0712587c6d910b237345858aa695f71c6437a852f0db21aec2ba8afb10d61d2c9468b3d17aa2ebc1ad92ae95ab06cc1a482a3066a05f456a81b31f5a0d2436782a3066a05fc851903f02fa39f471a86292186434c36c86bb0dea1c64587927d0ab22eb43798aa71f1a0d6c58584b517a233746a08ee110d52eb631e85f117592c3e31e86cf24622c3c2f885db00a237825aec6d9069a0d6c585886d10d61d2c7e58b5d05f20a748f64fcba00e27525eecaa7161621ac3a5928d15a51f3e2b88ad503660d2436782a3066a05fc86987cf03ee15c486186d90d762c3c93e8559154e0d6c6a081e314f12c3e3679231054630445538b0b10de21ac411874b161e3f244cb8fcb17b92c3e47b8b0f1f973f2c6f04c118a8e429c1d98b5f916600ba588c641080e3a0a585c35b1fe12bee59a873a95c7143435d925c953f16e48b685dc836706cc95e8a8090934a7427e47cf89723f420d9ca1d146206cc062833f13a9031617c835705421b4c38d901d018a490a0d9c1b3140d06d68c39162836706cc1a785050a8e1b2c7908a3106ae0a8436981b50e361bd43e78b1109fa21b4424852f18222c2a424c571153d1f3e518835705421b4c0da871b0dea1f3c297884909fa21b46088a6c909306d453d47cf844e0d5c53d864d09fa2bec3d7886f0fda20b4521856d14a63a1c20084790482108a39fc357054215140b792a90e7d06d650e81b314621f3c5af81b50c7e3f7436c8ae305f238145ad833d13de0a841aa884923da1f2a5afcf3315021aa477a4ae396be15dc55547cf943a28c41ab82a10da606cc0da91e91c0a0cf43e782f916b647b43e590b110922b8a8f6c7bb05e229e40f189ee96b718fc14986651dd61a4495a860123891f3e702833d0c7e3f745ad87cf15dd3dee11387ae9043078c3e587bb05e106d67548a81143a20840da4bada4aa176a410c575137106d632f81b30c7e3f7437a8bad10420a5c36585f1036a42ec90785db07da12aa5d6c6f51ef614bc518835705421b4c32f81b30e36155470f92a104460cf443387cb1c9e3044439929f17593dee2b884b925861bc40d98f7b0369208632f868d0d2217dc2fc882109553dee32f84070aaa387c2a280a3046a00a40c1482180fe03dc18a838e8dab178c36c882110061b5417286fc97cf100433b8f7b08ad2c4e04080c31e9506d631f86cb23d906ce95d8b13146101960d9806503692c4e95e8a1d0dea4b04297871b0d761b64150835717ce2f5c25b850d1832211442f928b16254b0e31e85f11dd54b062b78a1d06ae2a02747c4931d1d4afe79a84551e4d4af62bb89b8a57728745188a7f05424ae675189d4a56f3bac95ac275042a3d2a85cc71721714abe28684b70db23c9c43688071006304495784e6a5670d147ba52b182ba04f294dc63d2535130e2618844a55719347c54c118d764aaa5e8c6f50a5e16ac608850d17a14a4e37a8bd50a5e4a4a751c22706864a2c751831ca55f0b8c90952ad8e36089c6b9c4011ae54aae25b850d18222112954cddf06494a9e1758844a02b1c5c421884510d6217c80a50b99bb642e442c52a58da63a2a808c6bb096e404292fc4b724bd45ce04b9172a5470bd41c7525d8eb61ffc426925c9d130a4c744501b86b2196c114901a95f718d43198afaa54318fc39a529f8cb2396294ec86b1bba42c294dc5f10d1920be32e8401105d4a667638134a52f083474a52958c7a16e280ad0150e3d4a4e2868da0a5230ecc1d1528f86a20e1a946c71f0c72) (ReplayFast.packedGroup 6 0x29da17ec5810d76031436c82a10e362c2c5a684e510be1f84401884509ba2c5428692131b8a135c17e82fb07c6306c60c85a10b4630545f980e3119e43225a6c0c51e7a2a52598c6cd215d2c2e35d80c50db20a8438d855116622c2c59bc71f0c622a3a598c55118362c5435d80c50db20a8438d88430eb6213c3ff921305f22cc45ea8b64966315447ac4b1595aa031453b4b0b90be306c4224ad58ade2b52584c64324612c0e2b889c295ff17c42de4afb80fe12aa56dc34f209d2b562b880c513852a9e75189de9093193c23e86768e7f190c7ee469b8a2e217c43188030e9e394c735858a8d1f024c3c7461da10604e2212c6430d96145c35d87e11006109230cc3a50bc23cfa2eecad70bc62b6a2ddc6d905f20d0480286fe8b270a8477e44e58e3e3cd43188ba8896b1d6c42787ff084b496c72943ff81fa409a145c229063909063198e868447198c23840c595f6031436c822304822c2c4fb424184461b6439f886d1006031457d824114d2394c2f085170d761bfc17c861d0c8a1b3c2dd903f100e160437a82a10e360a2c53a852f096e39d45ff8844851715c44e0424186ae2bec062822310d6377415086d910da1eec7e588710e9e200c3f0886f0e7e1c6c4ee82271822292c36782410ada29d41458a68848327dc32d8a4b0f8e296c1208f4908ee100431e85ab08ae2a1c1dc85f11ce231da145c5110d76152425b84dd1fbd0906589882d0b0212a4120828b16622e9c1418635064b11f433d428b9e9211dc60a4241966e2ed45ca8283090618cc33d42239d1a21b44018afb0e7e031436c82231ca629a2111c86b1bba1784111866505260904320868f0bba101c57d80c506ae0a84192816f13ba304446288c90d9e47ac117424184462bec39f80c50482089c27283fe8483088c14986650bc221ac6ee886d0fc22bec39f80c514d21aec28b89dd1822292c367863d0a9216e41d2842509ad088e4358ddd049a2bec062835705422a342f18241080e0a2c1928223044e164a145c24d0482101c0628afb151a1bd439f858110e21d3c0b78a690a2e2a9c46288c9245629d4322866b0ada08bc52d8547169909060628afb0482089c4ee4241818a2bec4358ddd151a17a42f1864d0bc221bc39f858106ae1b64150871b064a219c2ac89dd0c6a12d452582410515185e32686768bbb088c70f45938c8a465458a44e595fe1524584442585420d5c4358ddd0bc21b6443687bb1f9621c43a7880310de1fb457d873f018a1c6c34d861709ca177430784250846107c1d283e30c32145c37f859305fa0bec37bc0db1d291866584863d216216e43678b548c2f11cc31e868e8bbb1a8c438874f10de1394419863b1612145c2c544e58802162c28b8511175615b45dd43ff852619942f088710e9e21b43dd886f0f8e2bec39f80c506ae1b6415082230c2e089c57f863d1e461a3c58184731bce162c05c86f915a90906326854705420d5c4358ddd064a05bc433886d100e21bc4168afb0e7e031436c84830c66152433d8b09178a09044248b550d9e12d41ff86af097217745dd83b90a2213921ffc6330c9a20b43f683ff0a8a188c74244b58e3612d435183ff10650a2e2f4864d10de20b43f684830c6619ec12084230c321bda120c09104820a2a37bc8710e9e21b442286f70b153d2632c8d728c3b2bec0628a0e87ff18741ff4b1b88ee427257dc73f1e922c6c35c83570db20a848008afb240612dc4e98571134d400658d854b240512fe32f84be9fbf1b6437d86ff0df216342c580e307ce3a3a7e8c8170b1538760a58e1c9f97011c02282f29d0b19dc92584208e7f03147428fca87ff0ffc39f4fcb9f960314584920316353f2e0628e851e9203145344f4986862c6a785c6cd0e653a3e17e82fb1d292ffe1748bfe9d07038474a40c5818a3812553cbad0a2e1aec36c86f505421c6c26f84b70a5e2a9c7464e7d93b20cfc5054b5787d21d5a5a8c293169f0d8c7854b218a8e16a2575c49f1d05031657580c5067a2c6c5848b1da3ea393c4398e8c96371b6435c8aaa95d70cf436c82a1203603141a78b1b0d7a2bac58e82270f5e19343298b5125862d3a58dc0c516360cf41ab82a10db2407440187b505f2477416085e1163f075c72b4b1b869e280a586d12f016113f673b8a82818b031419e84fc9543198c74744fd8d763d2436c8e8d10d6377458691f50ae22a82062ce7d014a1b6435d8517067a0d5c150901d10061bec2f09273096e031480d834f16362c7c59084fd10d637748fa856d15d913f627e8e7716ae3f7c5414b21818a0d5c36c8b2110d637748fa89c6969b11f42c54b2189fa396432c8b4c963f18fc7754b1b95c22c7c11387af0ca619645908fdf16353c361138f0c9cfb0cf435d8f491e7a39f27a4c6d9155539f636c833d0d76156c1ab82a1250a29d2586c3570542377435291f5096e2c32589c65b1cf92aae150835723ca1c845558b129d0b2eb474282a106ae3a8c2b089a69e1b19343d74ee18c46189c3464ed9810201fc18a47cf810a1f3a742cbad0ac22702741c6411d1139f632c8b369c6b0e4471f838a9c23127c3494c778cbe176a3aec5ab0eba3c1a609c29323e530461ab90b1141d2fee35d86f514220be490a4b5d93562d744db4bdd98ee11625eac6450d9e2eba5e8c3010f823b625d7c6bb24bd2eb60528a1c96bf)))) (q (q (q (ReplayFast.packedGroup 6 0x2f668008be50a162f62857c6cf007e00f416d4e2d8d9e0b5c87582dc8d231b5c7164099880e1904348844701323ca2855c1cd04693d26320849f080e3d22853c34906be0e2a852c55b14ed4286345868d01f212aa84ec62b088538d60f7830b1c693d6e36b8f5aa0b7061c8d6504f814a289a813c5e11fbd2e266e68e7896e72e240628b72a03b05f46f55015849603741235011a4063df44e550058a92292a800c51717593f7e32f8f789fbb0d6c4d64bd182a62f427e7c0c514493f2e1a189a69efb0d0c5164f539f5a0d327a4c55108852aae1a18aaa9d4f0a4c3494dfd9d4e299a350c7190cb2100435048678e320a846fe88669e8b15646de4efd8c9a1d02777c47d2126216c7694ea78a9e2922751c50b1ac13a3607f8e87829a45c2742c6df155539c631890929cdb111c2ac432186424a2a735c049008e172a70fc35f2189379e18087c1224d367e1a483349af73d4c5604d4b8cde1d0a65dc5511bd5306e27a852e982b0d7c1a490c49673193c3288b3897ff1b1c5ff4c118bfe1a4a5ffc6610dce2f525fdc3ef079d2fce04e818297ab18f42ff91571e2e1c543458ea70e192f161fd9160977711dc777469b9bf21a6a5dac6dd1d152eae23e86310b16216c38f4ba18da61cea5cac29d0d86210a5aec4551581074610881d104be07ba5adc7830f46416a5acc08f01752d5609f81390dd6420a5a6c6c50e5d2cde6b08ca1099e356a58ac16102492c2e3bc812095d703f486e45d99cae43542ec4ae387c60eaa56dc3d923ad2b5610691d295a3035c85944bf8c7a12fa566c6dd253d24a677f89288b971b6c2e54ac18d7e2e82556c63f1fb90ac635e82b0954f190434649979bda02ea427c14d21b9208615088210b251b361b18e6c8d370fe425546118dda49a225ac1e304b90bf64ff854f141d029625a8ad50d761b6437a82a10e36184434d80a50a5e145c60c82fd096e1d6c426857716b90bf634d80a50a2e1bd456a852f18320bf425a86bb0db20a8438d8a0505f21bfc6bd884f1086131c65d469b8abe184658a84b7096a2b5435d80c50db20a8438d869b172a2fec3088a108d370bf42a38f588c23213c3a588430c22426a2abc33f163112d606282fd096a155c34d854b0b751a6e06282fd096a155c2a38b31149615242ddc55f1759155e2a3926116622a5225ac2fd096a152c5d6855f096a0bf42a58bad018a13962b089c2896b0bf42a38adb096a15dc4e044b5818a42ac54a42fd89ca1c7425a84b705fa2b5435d86d90dea16ec3308557014a14bc28b8dc10ab2190434d8fc913a516ee27284b5096e0bf456a86bb0aae029428b85770ae616ec431874f0b162b3423e8ac08b771c7c3188a7089cb12d425b8ad514ea139417e86f515aa155c29780a50a2e370425a85bb0db2155425b86bb140a0be46bd86ff109e3774702833d06e6164c7548b5b13d9139637a8ad50aae14bc05285171b8212d417e8555096e145c37a852f14e2139452045bb896a12dc56a82fd0e7e15dc56844e5890636ec2b984a8896b2b5435d86d90dea0a8425a84e50aae029429785170b76306435d871b108a217c7e489c68bbb0d044e344e58d761b6415084b50e3a2b5437a8557014a14bc28b84e50c22305c38f855910be1f8440184d71ca60e942f08fce89cb1aec38d884510be1c7c3178b54896b2b5437a84b509ca155e2af82fc89cb02942978517183112d617e8ad50d761b6437a82a10e36210c3ad884f0ffe265c052852f0a2e394c26b84b509ca2c2c55344e5874a178479f8556896b0a8435d871b0db21d6c3ff8997014a145c26c811b1086213c72985e10dfe1bd456a852f100a211440c82fd0d9a2ab425a86611b821564320868b08e6162a25ac6d905fa1c6c15086bb1086201437a8ad5132e14bc0528517109e1bfc72985e10eb61ffc26c811b0d9a2ab426b83a50d9e12d42df864509ca38342ac85dd1a960d9c1728d9e955b0bd41a782d509ca38346a682e909cd1b3635d871b0eb61ffc28b84d7074a210c4278e530bc21b3453a499785421aec38d86d91086213c17e8ae324260be44cb8aeb0ad62ab2575c71b05421b64585499785421c6c36c8ae3132e1c6c15086d905fa1aec421880515c640443ad87ff0a1a135c2f083a50d9a13942b585dc8d9b1b347a24ae395aa0bf42b589b6932f18f44cb4aa78d761b6437f82f90aee2ab22abc6d905421c6c5ac82f90dfe213c60c884289cb1bb47be926885fb2b5406284e505fa1aec06286d90aae2cdc55385bb15c6217c3f0880309ae1bec1d285e10c7a16e43678a1095c73cd45264aa7818a2a5459b8ad50dea2a9c60c8c1b0aa614ba553c2fd0c7e3f7456a86bb018a1b64150871b1699155e17e86bb018a1b64150871b0c822cdc58a85570b762a9c05286bb14221b3c57185ab0c222a2484985f110be498c2dc4aa78aae0bf40628aeb054227e41aa8aa68aaf155c5cac0c51529155e59b8ad50dea155c29785551b81155e17e86411fba2b5435d80c50db20a8438d855718362d36421884f17f52cde2868b1485fb2b5406284e505f92b6e3238ada85fb1aec06286d905421c6c17e8845169a217c59b42fd85fa029428b86f515aa14bc60c4b4d818a2d3454a4b558d9e12d25a6c2fd014a1b6438d82a10d96190c25ac5170d76210c25a4b0b8d96190c57142fd95aa031417e84e5896e) (ReplayFast.packedGroup 6 0x130c1cb8413040a054c06d83e315c61f7c3ec88130ea639ac2f6484b807a00fc64946fd90de20b430b46fb8d9e3e0228dc6df1555131601f80410c8a1702261c64d0cf10f2631f8b4c85c3011457541579bb60d1417c829d21f1044e03d807902260c5426188591bea217c4018861105a0b844ae88870c720dac45f86b90da61c740ab8317018a24fc48f894521620d4c46c83c90bc217c437d89472002193433c81bf05024a3a1e4c1570986216445f836b018a373401f80410b7a18f41e441578226130c42c8dcd06d622fc01f804102ae16fc2de86ad0c7a146c262892124122352262c4c310be200c1b5895d117e1ae436984c50dfe0be444944c592ba221c1a2807b00f2044c18a84c310be0dac45f86b90da61c64020889305871ed417c829d098a0b0c2678c0a8a374a944be41578986217c401895d117e1ae41b586d30bc21bf442c8dcd05c2055c17c89450be20f26952894682af130c45f836b022621646e682e1125617c4952892c8227130c42f880310c220b44ae88870c720dac45f86b90da600fc020807b00fa0abc3678fad20ce16fc31e86450bc2183437e86fb05ea142485786b10d66044c4a98959129e1434326867712aa11e41e489508227055c01880c5127e21e44a3851b0c9a19e41448112898725744438639117e1ae401f804112f50b864ae88870c720dac45f86b90da61c6401e803f0b5625bc437886d10d6208c401874b1bb61c7c390833d12ce212c37e86fb05ea0b5448f892705c2130a4bdc71f0e420d0c4bd8fad20ce1914782497b92ba22fc35c88870c721c844bbc07900ee01ec03e91dc92df3a7c1b549678b5600fc02085e10bc616f42df863d0d9e251c4be892d068a45c2433c6df10cd257658488c492af011409943c980f2005c1e485791ec925066eb8de5174124ee32c90ce91bf0cf47f146ef8c621c921b5c36b1c1223321b7c6311ddd0dae1b5836f12b916ee03c803d008201f493a8e310a690dbe1b58079003601f42dd897f0abe14e44bb88df0af60dbc4b98ea90afa14444bd83cf12de259a2ddc6ef0b76157c53e45bb8b761bbe03c801b00fa160429c86ef0ae6250426f83cb12ae029449d89851ec625124c2c51712dd255e03e801b09be0f2c28b895106ca3aa44ab896f877a36d24a0c9411e6225524a0c0a50ade2502377c94900f201dc00b801b00f601f41b28e071d521bbc705899d079e04f44c5850b0ae625bc1de8d4719c60bbc6cd495b877a39324a5c94b014a256a1b5c8cd1ce601ec337836b045a00644c2827f1d5207ca4d1c94b12660be44d0498580ee00540cf8573019525764a68985134602944ae52f1807e010432292310b7a1b1c3064d7b9af63712584c6cb16113b0e8d184531d8540ee1ca806b0fd640ec1df4c5981d6316263ec033008631f2146c67507ce0a32977c0d923314bb67ff92eb8d9e45124c6c14713193b1e76381aea5d3480c53052e5945615e44d74e5390da200c7298a2ca5bf4b7c970ca2b0aea26ba96fd2e925ca4b8451d86cf13fa1adc3698ba110da200c96f86fea5cb4b94974c6c7146d4b9e36f8a12a5cb4b748008a2ca5c7152c5d552e18aee26ba96fc2f914254b762b089aea5b72e5450952d982c20712887c161221d4b5e18c8a12a5ab0e541df47a58f4a04ba7f4cfe922c94b4e1ec8e92a5a30f74749514f82461dd48a752cf9bda438a0cec0eb03394b363a98ec122c94b2e07f90dca593088474c4eb587ca121c75a851ca47b48f487652c79436031451752c5820a3872961c2211c5d4b064fd80c513f94af644e88c1018a22521ffc14507fd4a7e2cf929e95d7051457551d187b64742398c15b0e614aee2cd818b257303dc957c16903894aa607781c4a53f05840c58f1a920b0bbc482529d886e478a94dc51d200214820edc7950f3a1dd40a782050572047400881daa527023c055419d84d60672942c0ff25094a3607181b0a50b053408e527383fe0ba40f24ecf9d9e0bca935c2f915ed49a62f0870ca4c719e472f8ef6971f08540f94b6581aa43b457cc7690f2606ba2abcaf9171e155c5b2525f8ace3ee292eca6b152a152c540525b93be495651d83431529007600e80b0a4970f942464af995f20d141a18b48a48708540f84bb38c96193c5d95235853e0d04160522ba28248761fc84b097832f0453e52158c4a18a4346520f81b6482e0a681ae97832eb45e04eb187f23ac22e5ce9f1cce172a901cbad14f947ce68e8dc10b1236f28f6cd5f1a6208fc62551eb8e0e38c28f3cbad12ed47761a2888e9e830f8c7a051d78b0e16146dd51d3a0021bfa305c6090c16022a8d6c6eb0a71465e03880750a6142d620090b4974319645d046ed8cce1bb492251958bea49228c3c3ef00ae13dc620c02b079530e661c8c41042607ba8b8c29d05f213128b0c14b0f1d431602891969b3f0a8c6cf4ad98aee2b62861c15d2231195e406852284b7195c12d50bf8686089c1ac865b0e7942f61a290ce90d30d5c4344b0f8dca1b0c58746558dc2195285cc4b70dba49ca410c6e3104142ce8588ddf159909061418240a033216439247518ea20c8a5c4cb8910b11cf639e90b30d3a4062859ce590d2e1cf2851c34323e90db61ab836c9def18c43904e518dbe42fa12dc3550b26078c77b825a85530aa4118833a982b1b3c85146558caa39425f2c2a31829)) (q (ReplayFast.packedGroup 6 0x234a00ac01500ee0e5c4b140779612239c0f186e30ca208e414e836b0e2e1b04267895112a6255425b9266807b23d41b388d88077005400b896511ea01ec03e839725e23aa41b08900802b0dac00a801712da00ec24188f112d100ee1b5801511e60dac01880151216005c4b68651161225c431b82390d821c5c03b807d082212b401d804100f608941a28283053230f46ac8c030836104c737401580ee01f400b836b082212b4018803b007e01ec00a891908f20a648f688ea802b01dc00b803100f60a6432e807d06d610442568239007a00fc020841d002a0944127822508b230146ac8c9f1a46300c15d8d7310c20afa127c017161223e412788fc883b23d400b847908ee157c4c842bf807e01dc03e801706d610442568d23047200f464f82bf11ea2c2420e841b0e4e15dc473445991ea005c01f8257050608fc22c88e484a300c401e803b003200fc6138c35187a0ae412a8c38802b01dc00b803100f60a6432e840100fa0dac20884ad002a033411c8b09007a00ec01f804118ea308462f8c5104a2319c22d841d047e0aec15f87f11fae23f222cc3671a55093e23c863300ee01f400b836b082212b411c803d007e010438b86c1049e1c8438f8459083634bc15d8cb288b300f401d803f184e0aec61a42518076010463a841b1841093e23c86330cba100403b807d002e0dac20884ad11ea005401880cd003201ec43088590f8e20b433d86770bc2094422c8beb077220bc308824f03e2318a128c4790c6600c400c807b04a2095441781ef17f9159636088f6899f18c4262c35523f901e63a59092802f21e403688cd099e005c03d8079062a2c241b08fb123761aa4358855f120e16ec2b284c50ab116ee03e80790a6a25fc49f8f5712e5159603e80790a6a01ec18a8b09007a010465389a30a9616ea00bc01716120d42267c8d50c7a48c200bc879161200c400c807b002e24bc47d89a1068a22fc0f78949053a2c244d087170062246c01e803f008218f444085bd12fe26742f086e303c61d7469e84c9192d005e03c807b099e0c5448f88ed161224cc036893500f201dc03d807d23ba01ec018801903de01e400b8d6d1a7e0b941748d8919b60d9c09c44cf80f601e447f8315007a010403e888b0aca14d4462889305f235a46518d6b099e229a462cb09118a0d14443488b80f601e418a888b00f601e418a807d0a7235b417c893f2002365247fc06d11fe2c2403689a5068a00c448e8079003201ec0f7894d062a0be469a81e31102267a46ac6a900da24d477988d4913f13c4298488b913e222a121cd55187e090c6924907a3ce264a481c22904b524064ac8ad9128e02944be48f580da2332478c06d0abe2332477c03f008248c42df862f240901b6036895c913f00f401f82b5056e324a445c03d007e349c15d8cac90970a7c80d406d913e240403688f11096222c750828311ea24da445c84b11e2227c4808031128a241a425c031111623c4449889f120201b4326835b22f223bc062884b11f5240635b84c491eb227c03686310c9a00ec0208e7906b621bc955882d0a8e35d433d48f1806222b444388f512020d1447848f580da22b444386310c9a23d449f89270dbe0d6c49148f580da19cc44f8887050623d403b803100f60a64326803d007e010435f8903193a354c32285bd09a217847304903915a25dc44348f5915a0cf4478c03111ea243c49386c111e123d6018807900ee01ec03e86bf126223c60368ef710b2373473c8892913f23c444f835b112523c603680311212243c56088591b9a23c244fc89f114e01b432686bf0a9e3e2c44948f19cf6240a161c54d090636f2036c92111e218dc1618031008201b44968ee9124e25fc48788f5068a1b4c32d8f7506b624fa036c8f1082201b24a2c51b120501b60368017002a006c59d492d8d82249a495c6dd219d23c616188f111e924a632f919492430b0c4be48f185862484478473d86861cf2490c6cf098a2582478c2c3124223c2491c6c12565248601889271bb621646e68e79121d23c6161893e917f1ae4360892e85870b0c44948b986b242ca440c63d110122c61ac8f9a85870b0c45c484b807a00fc19e8efb1d750b0e01886df0e32212c43c891b018a241c018891b0d7e01e4020807b11d622b418a89011bb60d1417c885f05863eaa456c03d007e1b3c1a48df0910300fc0208afe90f30104774484b9cf221ac3a58ac110963c24320889e909721e473c886b0e962b04438874f007601044258923125e101c3208f49088e24a4901900108e6151c2c5484b95821afc01e803f0d9e212c31c851b1f92401c8498547067a480c77f8df1129d21e673c86df10f239e4435874b1582376c784864111e121e6435874b1bb623ec435874b158221b440186bf00820be437f90011e92227a425c6cf007a00fc47d80c5109637c4477484b869223ba419ce8b0227115447b403192ba00c4453803b0082044c2a3854f0a96134426688b1113e11142cd8dac86d715d4440411392ba229c35f836b022623dc42c8dcd11022ed42b888ac8227044c02088328063221c0898041006220ce77488b8872f1b1c262423980f201dc03d807d111d00c6425836b12ba193431c88a70d7e044c37a8719007a00ec0188041185232d45f78243047e08e46578ef7194221841bf8383104620b44198cad1922) (ReplayFast.packedGroup 6 0xe8a145c5e11ef1018e0198039080218cc23c842080c321547338f2680033cf400088c280bf03c414c40018002017c2b588ca80bf157c4744001800215744514001916a22f445583bd1e4e000449e86c70ca61b6c43788230b8e178443b886b0e9621b440387e10d7e12dc26e8e4d158221042a3850912720ed424d4001916a22f445583bd0ca61b6c793886f1046171c2f0886d100e1f1c2e585070d8e00cc01a890b0002017c145806112be21ec32283b5200616e46248cb70866234c6d986751aba24cc4864061900e12dc176925280bf160402e805f00c601842f789170fce20a43cb880f09d20bbc47181b7037e0d8c6894001917a22d41de86530db63c9c43788230b8e1784227800100ba018c03080330ce63ba431e8eeb0bde37644128c490ed240f405d8c7885db0bb427544e980be018c27584e9096e148a485c35b121522ae45585078a4a141c29286eb1fa63c5c363870f0e1617844ae86050ca624c474f89610d7e1b0449249618c6221bc435882d0e9619dc38f8473164125762b388e289370c4c1888931093616a24acc6bf113123ae0828170898f095c47541038206131c08f495585d23fda4a9c2b70ef50f360fa81f7011200b41e64015802a3ac2305c0150c15254600a90c4929f00545ff4695802a1a52196c015065905de00a8176845f0054117494d802a378224dc0150935252e00a8ed09293005475c4947802a471a28fc0150a3d251600a8e00897b005425e493f802a3cda49bc015212d24d600a909e9267005479c4931802a3d32497c0151dc524b600a8ebe907f005441f4857802a215a493c0151b91248e00a8eac924300546e5491f802a39a248ec0151c49246e00a8e16805f0054017408b802a022a48cc6cf06ee0dec8fb8de90d62244e2ff870c9217078c485490fa07e34fa11fcc45047e34a2485c6551cce2b32244c6590dba1cec6f28bba824b00541fc8ea4817f052409740af811e034c3b1876d0ff202bc05f82830911026631480988213042409248bf809222fa440c881207d1fce17787f2921304144c6490780924742480cbad16e5100e33184028463028c118462f809218ba145c479051523fe02192ee91fb1b0491a48fb82b6463247cc6bb1f7923d62a5900490430d544104009828a0022479c0ff21c912ee07684ba91e30f5c96a403d87de00f2477c26718b123b60fd919c91d7035487648e78c9a2ce2472c0d316b123763678f9091b31b3c7c642d78d9e0b5a16ec6cf05b90b6636782d891ab061c7e146a98d561aa416348d382c60594389440388064962466c0db228d06ce36781b2918b1b048f842d180720b4208ec54b1f0d00663199238801303f408e4005882e00243b180ad000a003c00c412582c204947d68182917f038c96948ad882e1072453c3451421184e3a58ddd053e426c309831c91332e2479a48938de24912445c4d101fa051483c450780a2013425c86eb0a0d221e7388455176912fe79484be8463005411891bc910300543328e0d0dd243543678bd490f30594417d071105e1bac298482f82ca414a3f9c25303fa2d6a16dc6cf05b51fc627a8fa08ebb3b2c94d47278e4e400453e850b159d1c9e5638ac50a222b221cfc15d027204fc2819082806319044948ef11c92435c01881d1073e27822fcc5f90fe51b8e00a8e028d3b117406780cb096212ac04f8665237d194600a8bc48c5f0f7403b461180664b322fdc0d52479076e0a781db1c6d0efe3b787e9017a003c1df45f7802a084c0ae804f0bee07bc0f98e450dd2420c09e850109f61ad45ce82ad0bf608b47e245f782ba084c01481d323be04f427d86b48b7b053c15c83008b770e541eb83ac8afb00cc06f87548a330f7c01c80e302a61d4a25dc461019512b60b283f50a7214c438387030e12463c1639069097646820dac0490a32142c0da44598d721b045a9441d81b64592209c3df07ce369a1cbc035006630921b5c16525d90afe327882d0f8e11e45f3428b8802193c22b4251952a1534540424f8c6a08941418246847303b4824407d87c20ea203dc1991ea101de01b8fec80db052c09840578cd6488486a9216808318f42ff90f6807f00540268ee4807b13dc02b802b079d00ee17390e28063190432f849d0bee1a2a00dc383070a359a00cc039082e0f7c7ae40179e0e3b142c94015802e226400a803f0082419c443801b006225741a1803b00321944141803d107237742c98892807b005477386b1061e1b3c9348678803325741a18019006100ee4ae8343006200ec41c803d003301b41aa85931c9e219400c872080db18f44a3403d802a1b3c328828311dd00ee4ae8ddd0e96164c39086b9129100c600a86cf006200fc02090670b7e18bc31e88eb006224642f0806d123a00ec430882d11a615ac48988490afa242a01dc95d00624a2c487401b802a00fc020862f20cd006601f8041002a1b3c2df85e120ce18f44ae869d0d720a2c54587cd0be6208c4a38f071335005e456801591ea005400b803f008216fc8ff85bc802f23d400a8ea9002e0064020807b00fa18349008621249d005647a8b0906c2005400d89a11296260a00dc8f506c20d9c46e803b0c62006c01e84c50471006e47a836700ed005647a83670062234c00a856f11e9005603e836b11ea00f41b38361007600c400c801b07963d8400a40778062))) (q (q (ReplayFast.packedGroup 6 0x38141a583c9146a38141a783c9049e0cf41788b6315e60d5c8fa8e4f10e639dc2e58b6085e30f241568a7107922a3c37283c91c0a0cf4127834b069e3e8c17884b70d860d5c352886b0b9613f2178cb07179647d4727887305e2172c5e142f186ae39da127c2ad1c0a0d3c19e83c905ea0dcc7ac872d05e2093c2fb8a21100a1c542db480585e20f24702833d05ea093c1b985f714422c1c5e591f506ae393c439896d09f91c563618a8f13b229c411384b710ce16ac40a8a828bef382475485f70aee2aca2fbca83104227ca127c2f11c0a0dcc17a82ad067a093c2fb8715100a382475489c913ae20844e248059392274c14f86c313be0d5c85c47158bee093c1788f590a8e38141b982f5055a0d3c1a5833d0d8a2b94576871515ea0d5c2a98f3315de25ec285897c8e2b382475489908c3f19c438a45f785e2093c7028f590e5a0e041bf837306260ab41a7834b067a0f2430f8805102a261417a897f0542089c38d86c50d863c3453b88d1151227e425b86e50b563ecc3ad87cb0f660c8c16089c302de075c2fb4805902a27ec14f86c3144e286c36e84b7112a089c38d82f50d8a287c2d58cab0d4e1f2c3db831d06460b041ac816f03ae26b44f185f78bee395c2e080c32591187e1788227049e1c6c702837f06e60bd4156834f067a1b1470492011d5219b44cd88051436287c30f8f331429201638d82a112fe27c479e89ef13da42b42d586e10a1612dc1de8843100a39324bfc2a10e360a0c1aa88210b2630045048a6f161e1f2a127c2f11c0a0dcc17a833d049e29ac50c8e091d5227ac4108a62849f0bc48d5824f055a25b436d82f11c0a0d3c19e897f2162393c4398e5a849f3d64702837307921b142a98f33160a093c2418d9d153a26962ba84a892db38141a782ad1eb21cb440ac6c510290bc6702834b05e228b240ac5f312da3db42dc86691ed10bc6702837f06e60ab41a7834b07920bc470492011d523e7c324866d146627f43618a2f1396284c51a89e5145612dc3708283053a078c1de8bf922750bc67028f590a8e0ab41a7834b079227a41788b4916862d1c4d288150aa62d142418dee85e31b0c4f48411055a38141a583c9147628bc5098a350e3212dc14e82f1146632ac54dc86d176927a6702834b0d8a3ccc51449a59b9a2ed24d1c1d303e5093e702834f049e2d2a4d0ca15149a0d5c514499f86aa289a4cec089096525ee702834f12f51b6e36f86db0dba2de24cdca5513d2208450b49938b1233f24c8cae115e22b944108ae6931b0f94291498b81d6022a4c2c33d13f616dc4fe8a111e1a271a4c1cf0d143125fe7868b40842b013c10a808a8e2b031c7a545f784ea17dc0d542ad8dd638141a7834b0d8a190c38a8f33212a073e156921b076e073a4bec483095e3bf24bdc24f15d125de241847714ad25ce53d8a4308f2294a4b8c30f21520b541b58fba92df0cfc508835713f525a61ad89e492cf020c044829892cb33d467e86751a05258e063805a8e9b1d344b183bd16ee0d5c5eb496396de0d5c5d8474d96fa0d5c5ef45d98bb22e345c08355167d17662ec8b2706b62d9a2ecc35906ae2c92127c24f10d617646ee90b1139917667978a2885e31ba436286430be62a7a12dc6df05e1093e12d824f0ae629320e7c1cf0b81096e12782af0792291c72d8e770da2291433485d8849f290c1e484a912c6259419f822721621f343d4874d1726259c5cb8e0916520a0c12781d71cae17cc5c8825b16d1259e1e48b930c9a3dec5b4474d92c60f24254896512ce0f243a68ba90aee2afa3a6c969149a11f43278e090af61d345524969a1621f2c40387cd0f520cfc4b48b6d173e1b944b88ba512de2ccc12785f3163d25c61de8df7173525be157866b12db1ba42ecc5f30bb125a623e864f21621f2c4038e090e9a2cb459186e512d22cbc7548367154925a61de8df716551d3631a90b10f9a20b43a64965879225944b48f2f170a2e1c23e8ab906ce36724b4c3c912cf196477e8e590dbe2daa4b2cf2f1705258e1e48afd12c63bf458049638aee2a6a4b0c20d23210ab6015802d0559257e04480850a61257632c8e59159a39dc36f8b78879317fc1e447ef87c640221e4c63f0d8a16e43628f330792154c556863f1ebe395c3f7837f1bfe1c4c0168ca88fdf1a4c34683f30cc60edc255802d0102077a34ac6e3071d12f60dd81bd0c15070e3268bb510de21ac438882d0e961d3c33d87250b1e0a0419e8fda8383070c0e084bd0c1614ac2d38694897b070c0e084bd0c1612943f7493d894e129437187130d120e3a49cc4b924ed216e2c7885b0e4905d61558175066924c635d91d2924b2a0454784831499245e17c86d90dfd243631984830cfd23a60438f928227044c5da48e385ae0a940f747f38fe6449a469c0fd21c922f621983b6916b00cc06e8e92915703a487d48a382960f6c270929a90f716140aa91129013052c290880900d921de06f91648c3f16ac1de861e8c270d0430947a5a2ce105c831428d820a05ca006c20b0519002e0fe8b5b0eda02ec005800d0f4920a60b29168826b0b9c09a480f86b23fc22e7c389042e0b5a2e5c6e90be6171e363870c88c30fb423091c28b6f0d3c5054507841e48fa275cded22b113a61fd84b289bb173c706449b837a06ec04544218506488a1d1c0f90b6e0ed425842ed880a) (ReplayFast.packedGroup 6 0x316c0698c2e93af120c23e8aba9323054c0a38c8681cf012c073808a930b035463d467f829a453a33ec0db01aa307a307c67f0c1e19f24c1c5871abd25fe31886b924c524ce36d8e58924b01441f5808a923f36fc2c38dc28fe7051c3f9490d81ae037460e489b95f202f244bc04925a10046008927290b71b1c2dc48579dd60a4c02d481b829a38ec89947a58efe14c426f88468ee30fbc27b815f0a6d1d0e01c8f5c8e7f05a48b44725804a45ba2e7c30b0b9d04ce02280e502651b661ef83950f491b5622991930ee223c2333c0df0e921d5c3b4876322b211dc05642cb8d9e0b2c35a46439a7207f46a84619839638fa05dc1af1d9a02ea30ad0570b75162e106924c89fb25441fe8f728837099c191c21103dd0a6e7d7802e80170954005429185220a6c6268415188d0a6e20b84191b5d0a466d58c4b083636f2121cc6908a6357211fc20504123492002c3df000908f6121823d047d092e0628a8e83870a8c0e1873f1471070e15181c325ba28c20e1c2a300f2284c0e18a3b103621ac3a589cb0c72424c51641f7904228ca0e1c1c306ce215a0e1c97f13ca0a8c5098079054a070c3338a3303ee3e9a0e1c6b10e8501e615189830386284c03c89e506b606ee2bb8a3a80f30a8c0e18079146e06ec35d8a2c8377070c15181bb130a28c20ddc1c3054606ec5178a1300f228dc36c824b146a1ac42888e0714762ed44368e53100e200c36a85e10dfe28cc1738fa51ee506ee2b8898280f30a8c0e1824b146a073c51c86311c1228ec326830f113a260c1a982a50d621ab43868fbb0bc20ff427e8a3103760a0433c883900f228b20ddc89d071e06ec14d424b8546070c509889d13060d4c35886ad1dea28ec1ad89e50526092c51b830f0e1a12f41c7424b83860a8c4c18a130d620d4c77a8a3b155a28e41ad89e5132228c41258571145d094651589cb174211547e4424b8c321ae428886df112e226c40b858d0b16038c2ba8a2b174211ec4368e8f1f55070e0e185771305070e0e183570c8609440e183570496277c1a78a950c720b1419e898506aa27e438d835305210a6e30285f30c0e2e3c906808a85232a5446886b105361ab41c7870d0e1e0a0414985e107fa2a3c499852924ba29ac53b87250d7e1b9425b88591cc218543ad425183860d5c12582c5130606ec0de88d104a2190a147c3f30965094635886ad0e1a1814303808a8497070c1ab89df03860d5c32181c306ae0a445478635051e06b44c28a810546381454a925504962684492825110b5092e0e1835705222a3c4c28a811c0a2a541519255061e18d41138983051e06ec1aa88d1054a0a9c359829b0822247c486872510b237d419186350d66260c486872510c61d3c43087a9035a232c153812705aa075c123824b202a0a1c04880ad0ec61d7c3b490ed032a064442d858d18aa12148ec490d8a8e1642148c1c306ae0d544fc835305260a4418783888523070c1ab8642851f070c1ab864306a6070c1ab835513f2261454082a30d621ab4702830f152a0e1c1408291051e0a4c54789df0c62089c92a89d7134224942a6872510c21ea44168247121a19ec0eb85e10c960b543888a8902ca25447b949d783860d5c70282a306aa27e41a9830f070e277c92a8227152a0a4c54786310502260c4c288d1054a0a9c14d891f13ae05bc92e872510c21ea412381d705aa417c0d586452235275e11387510d7e29aa4cdc30f0715190e54980a514d5070e4c18a2706b2278c0e18a210c8628744c8cb51058a304a321ca270c8628944c8898313920d0c31c872510b237342b8857514363c9c50b41c38c8628945138985143a070c51186b90da6264441941c3944a28740e189918a9628620e1c30f143a18c44c183530ae215d450d8a1708fa070a4c2c5611305190e556834f13061ab45108a27039e288c952886d0fc2200c2b88a1b0a0a190c2a38baf1431260e42b898313860d5c4d6498390ae24f41a9897f8d62352a49ec9a906aa26b242bc2a3135d18662a58a2c894f22741a188c8894b24f425284a710ae1b8c14a838e883f18cc41687ed083e186433b473d844e1cf24becdf51b9a0a841ab8e5092f719343d7496d8d9e49fa433c639217d1ebe11383430f5d20867da8e788a43052c2708520802b012c00a481f872a1f6c1d54815829203f415b81208fef10541ef80df090e1fe43fb87db1d82389c8a14805839a077a3e5c10507ca4b1480088088e2b083401a814f20a10f0622991930ee20f02352c05107e24b0a2e4c43323c516de07983f322d50f260aa906a863b043c90342f181fa2602156c1690a61093e3359220839f1b14702834b069e093c15686e71d66190c7ac8f33039e3dda156c3c91c0a0d2c156824f05e216dc79e86a5053e1c6c361833d0d8a190c7ac85cb0a8e1c544ef8a7715022a2411384b70a1616ac32586e11956210c353875b0f96207c3db87ff063a135c1d285c11e7e075c2f082c10b920b945134715849e38141a582ad05e216dc1e486a5067a1c544e98f0d14351c5612785cb079238141a582ad05e216dc352829f0d860cf425b871b153632ac4eb8f0d143d1a9651d8a2f0e3212dc36e8bb510d6172c51985ab25b50f261e48e0506960d3c4c245f78a1612bc5da45b785e229ac70289d1069628b419e898289fb14b44998b4e85e30bc41e48a2085e3)) (q (ReplayFast.packedGroup 6 0x5140228737082200d426f885b0cea36fc6db8453015e1d5c142828715b649ba33acb77022e1bac1668b41028a00d433a820b1b6641443b191650a7e259242dcb6b18f51cde29480e90ae207121cbc4f5022e1bac16685270ce6137c42d8b2b198a1cdc596842f072e01146198c911a3e342c68a8145108e082c06e8f4090b7309408b8b2d086a10bc42d4c2596c2137c08b86eb059a2d04423877f0f263094596843d0882216a612c1471c6e2d12602c7930f2a1dfc760913902612fce0a381ae859b0b347ff4bc59656137c4b28b6116d3051c0828ec702612d0e4238eb722c9247e0828980852326d44e089b913661afc97141178522045c48f91411e49247e3398571123e0ff41488b4309da3d646134b438ada4172148cbc50ae23d641488543235e2d0a148c4ed0ada2da4148497581de4aba48fc1170ae245049578bc517e6045c2788b2b12ea050c0b28b41006a4ba44f8891e92eb2cac8a0853922f60f544ba8b4097e713d45e28117228215c495784f1168a00cc59d8b2b13d24ba42c389831b7e339c4f8820b227d2f1608b8bb38ce60c9e2b6922a830712e46f54117822e0c9c38285290ae22d5208bc117064e1c241c781cf178a14a4375857109be46a40e280ef01d20dac5a18411030631346b18bb318fd0c9e5e281cf0ae230920c1ccbd108e33aa08bc377039e2f14375857109723094382908f211a0c9c6138183022e2fcc6024c279bd62d0a612cb23167530864df89c3135e03144d6400581be00125d1c3d9174514861ed8520826b051c09a44218c6a1082440c04f110116f610285bc80370df400d4c1f828a41f24c3c0ef130d30760b092a8917b0fcc45e4c13880a4a42605c6af06d50cb6320832c97630594719461181b618425d1c0df1d850036072800c88f32ec423c8ba2978b15b45e2432986520e3a5e2c5270ce62f1482e8bef18152bbe908832923d62bba605c4f50ae2073c602cb230cf9300e5168a310a9628e2591c9c11372152c4da41838d6a045c0c142918a8a2c8c1484bff8a522d524bac035029a4ba448fcb3b0b0e260c48f8db301c2082c5ff467d8cfa25d2600c1a3071d2ffe0248e9497fb276c4e580c513912fe636386070e192fbe1fc8beb81ee12c25f3c6df13f52f0653e890117812f7e6268cbd18fe33ac275884697ab06641c749759a3a25d46b14bcb9aae333c1738d50879b17441e64bc581da48725e1c77f0f26482a5d9c7810f0a3b043b7926f05062392146c09305192ebe17382e519952ea62c3928c974b0ff43808534973f037c7f44b4b969631fa5cdd2bd11a12e4e72d8e5d098509de310862504ed2e461738af0971f27044d789a71baa270a197c32f06e12e3621c8b0c9713426433d4b8782ea367c0944b85804a02c24c3c98720ed2e0e1878390970303fc6604b7d81b203946344b7981b602b25bbc0dd01be357a486c20503fe348233ec90d0cf916862d084a892eb25d46754805900a18b25b9c9f1130a432257fc0d501b6308a577d2bb071d0a465778291147e23d4521432ba39a0e3a0c1c0970656060a577c9731b79104e20990c915fe2bba5b7cd0d198a0ba46834b6d937e26d44d680a5135d2dae33a8c8096d319149324b5996b23592486c0e112192d8e11e89a696c333b4667867519cd2d6669985c51ab92d4e17782e91ae12d4666f8ccd05ca33525a7cd1919fa339c63d8985028e2d360828093165e06ba5a5d02b18992d261b28298968f11e452d4b43938226c416189b8963f2c7c5a14b45987e313c33a8c4a96832d046504b438abe14ba5a0ccbf0cea32e24bac147189a25d463f42cd8d9e0b343864b3f84123a5259dcdbd1ac619d46e14b399ac632842688d5a963f157c2b98b1e96670fe42594b2f9d2e05ca596c1cf0ab12c7e2bb81cf163d2cae70a8d0a85930b247b84b299f1210b2190c9af136a270419089a6801705240054409881246ba593c58724a12c96325864f14a92b0e70689a305b50a6e8698175053508ce119802e957b251c16c49d793ae2af423c8ac280170ba40054aff88262bfc8644b2387ea0e6a152c2a505b52c8601681f2963f26cc4da89b713720dbc4e04b1782d60c52587c9af13560d044e04a9d940e29fc1a08a3093232a4451b8341141925de4c88a9c92e719cc4b9897708fa28f2584c3ef07a12c1e3268bb2960b33446b382ef1a692bde58b834115ed2c060a68e9495ff0f8c1ee8da495fb18c48668af295f305349654af38d823bda578c15322a52bb610b8f710d6927a64f48aec95df36c41eb8da8953b2a746418149191d2af64eb8abc93d303844f44aed93d2039406e8c3095d70b9c1778d3695d30b9c4844ae58c4a427256cc09311352b3e07192508827038c0d887970f321d5c45f8412957f00e40718abe932305344c84ac9828e4a640d74ac583be00b40e5904692eb023c71b80bb0f2a0a0c4ba4abf87be432255dc03707c621d2242c4851d252ae6027821101152aae88c8cf485bb40fc16e8e34954b105c8b387630fb60eba54fc62504563f3216ec2a505b926160718984953b053c0a681451985262e025898a915b33d461f88ad1ab52a6e027808a94df072493949f39d220c22182c2e9060927c64f88dbf07ba36ca4f8c3e707b236da4f6c7730ef21da43b2915908f2468a4f4c9e901b6038c61e49e9985e037c684467d8cfa) (ReplayFast.packedGroup 6 0xa641b8832f042e08440c0817f06623e5c0ea802f08620bb22e0c557093a12fa205c407081612a21d1c3a30951150e231857e897f282c54683411469128e3958a65151a2a3c5108959148d127637e8efc8933035444d449791d23b644ce8314859b259c830427991620b345658279092615fa13cc2cd159615fc13c92a11382125c3938dc0891308b41ae8eaa859b0b344584403921628ca1d0c6410cc6100c89784bf10a50b3624484070c82128c24e84991bd608bc16686e3236908be332822e859b122424c849d092637ac1d086af0d664a8416685431c5a0e2c58183530e461adc81f8bfd0b8231dc31c854b0d7e1b6c7ea42cda542124c6f586af0d56042c166872d0aae18ec44c854b202118ee4fb8a3914ea296c4ee88b9141d0b362518641016210cc16644998912127425184930afe12640d086e307151266249857f03421b341c5854302de11cc95084988a870c34185897689331c8c35b8b250a962592244c4990afe1b3424c89750a864a8424491e311c204b431d48e197060c3c470463b92da18ec44c89e99f761ac46f44899913229ac2ab89f114ed22662e0872d197a34046e08d1d189a03fc28580db20460d14502463b952a27dc51c8a7514b629a452589dd0e322c4c1ac82290a162b3431d8401182e3742244c49908e64a844b68899091227a44ef92551b2512262e086bf13d62924539848914b1150e24c8aed0a85226654a8a7514b629a42448a4a8a8712642a1857f034205ec44c838d0d0e1a244f090ab21ed226623992a10e461adc2e084970d7e27ac52489f51132288a592c45912ca27ac4c889f51be628da4f5c6d30a2e3f424b2cbb913d6280c51683411095126613c85751841125e47a896484f3126424b86e316061c4a0f6c1ed04f12c0e344839095f70d0c5fe4aef86860d144fe4aed8d9a15fa56dcc4311ca31ba391ca390e462a4256cc6b91fc12b2e0be892093e3142c6c949418a92145c4a049e997b22ef4288850b17991cb63968d96916322c48f949d78c161c2a4bbc4a3093a022a4bac08715f507360e682171f991fbe10387ee92db23d453489658a9a28fa489c20b1d2524066d085851a25238634487129163475c68d85831a31216e06a8ad88e8303cc9144737892a1942396cd950b0a344235bc6b715251cae395854b0a9a2e62395cba70a922f22164c66309260b24789424b951628d41258a208e473f3c54a470592022a0235bc6b714d508ce08c82a904660cea35bd04f14751a76076869c8d4303cc8cd469f99ca33b42e28ccc8c93199495b45558c72089c3a844b982ca49b2238c3fd07f21a4a164d1b908e1076e16481db0a52149c49185711109076e2b785270dd60b240ed84b905921c143498ee10d420b243828aa70c921a4c25186411606155434f8e490a521bac29385470ae23c6c19e872b0d6e1c1c391838f10b20d4c6e68e771cb21b7c5ba472b8e1a2384371469f8ae2073c5654555859212e438286931dc21a8416487050d2611cc34f833d0a12151c2b8855513711c162ff82c88d432bbc0c1469f8ae2073c4e045c1945a27ac43389d084bb1c642e089d51462287453c8a5313de18e411386df04b9170680b88591b9a1d022aaced7202d13b635f90171d0a21644fd89e31bea22c225cc2c90dd6073c1a886cf061e244a12ec1e304ba47d20edc6c70c7a076c87e8bf8859302bc2b889bc85231afc7428a20850f196431d822721621a84727869f1e55076e02086c71dd20b247c140af8ada0a447ac829109e61cac1b580af070613b4143837f069e2bb42aa8571244e076a23ccf192235076e4eb8c4b1a3232e46bb81db1a6111068d1902911c9032e065847908fa2e5a1e0c2e719590c9e3678350850f19cc05783f90ada15a2065c48308f102be05780cb02d23abc0e78290822f0f641e040cb819614fc08b40cb81960a1c8a080b7022e032c1439141087a1104148872b069e02c4166c025218d0a462b885090521032e057828707fa3abc0af91410ae21c141668327076e15b401380cb13ae2d3a193c0af07fa0a1c83887051d5e057c26f841102860c9a166c705015e0a1c757867307fa021430686f1022e1cdc2ac84b90e561cb416685c08e6f191420384468e0b0a1c5d9467594ba296451580c5142d18760768b328c0f0e541eb83c2877f0f6474a42878ae20a1a1cbc0db16d10c9e4f48397064e06bc3c987950efe3b041df8c8b180a30a21dfc847198221dc6154287850e2cb408b439793d2339c68c8b6919f90c9e6488c3319de2d0c66242878dd602bc38282870c0e191408b843d0b8213b4166d09512da3dc2143c0af0e0a2ffc05782870c8a1c1408b842f0b8211cc2f9856d0dd6178419e8b2509723ccc4b689c115fa26aa143c0af0ada0b34208870909be0a1a166c6eb17610a1e4bb89e9137226cc23e8d191972312c1438ce6815f19cc16680af064d0b362b882cc85e30bc43bf8793241d0b3608b8397059a057c27c85590e561872166c0af072e0b348a080b6872f15c408b85090aaa0a462b68290859b045c0579141255e27a429f8bc4850f301490740af8ce614a41cb80af17de15e478d40af822e2cb427a8397015e2d142b88974815f0e5c27889f116c21cdc37582cd1682137c5bb80af1abe090c6ae8c69050b211c1df8784815f2ddc1cb84f113e21bac1668b4116c2))))) (q (q (q (ReplayFast.packedGroup 6 0x258c32442778526195442a81e10bc209dc77544fd897a1a5225fcfc7097d1306332829322ad12fe1498665061e1c4c1c781952569128e2f1897e885b1ba436390b6813702dc0588387085a10fc320809b0885006e00d852e88970d7c6cf84a2803715dc0e7801b0a12298425f8575089512fe53f8a610d7e2a0453686dd116629ec3268631176a433c435833d0e962b0447b8a430a8e37ac56586b3181612fc54e416d86be367a00dc01b02fa28c200dc4c1150229b436e88b3034205bc00d853d02da27bc6fc829309f9130653d817d150229b436e8a61150219340e78a7f0c621afc26090ce8a7b0a8450e44fd871e11c4371416d901e377c0b6444b94da2a0436e8a531e4e21b44038e4d077224a41de8a788467101c225401d81e2007200dc52f003606f41c28577046611c445986e2846705a40de801b06220c3c1c281cf06f60e0438387090e060ab48cb831b032a062c27e8337066a0a6c315823289fb0fe454e8d890a7a176459d84fd04ea268c7bb401b832e006a005c0d70015122e31186270d150da636782d9064f1ac438642338d663c5202dc6ab0d5e1c3200dc2330aea14bc02d818b0322073c2bb82ad12be1cfc1f783fd064e006c38686ad0d9e387c54e85d91b11006e0e78389037a06540c886b11c3e17641b486730982361c00d8c6d1b0635fc6c08cd7041a052406c803908a6122a1b4c29907110c9e1fe83ef039e0da426085c70dd236246b68cdb1b1e0b9c3a68b6680b7016c119c3f90559016e1c181950466016c4af81bd064e09d4586866b0e4a07ca29ecbe317a62f845df8b7f10d22e2a193c2330e6614bc1c1819500b6073c2ac84070e7e39b2119c52f031615d4399853b0a7a1cdc2bb81910e020c9c396870d055a465c3568f1504650c9e38883270e5b0ff41564327864e1c32380c71107061ac437487010e5a1a4c1568f150466145a39bcfff10521b3c16982ad07fa16fa399c3830e220ab418d83fd08e22cec53d472d931e26244a1899912d6242c48a4711839e14ba366c6230c4e101c914467d81a609f231dc1ff041234ca307caff01a631721d0c09301b20e8414684772239180649f85448bb708640ef45d7932633ba2e0c6030c02022a2b4c0910126308a22ec45d0d0e1a0c8dc45438cc6455225dc4bb004e462a274c0f90d1213a228dc0ff234e48ea276c0b3004a37fa125c68304950e86069822f851a432c80641b785ce02fa085c7fb249502d608580b50183073c97440b5821608bc05a8921098228c45368a8114fe29844348a1c816b042c05a819f137102d6117810b0a362b2c0d0819b0982364c6878cd918de36140aa80d5036e1e4c3cb8769101a228c6c685d9049a030456d844f016a47346bc8f6915ca489413d425d8d8e1c3a117c4ed0216248428b84ed021649f46f586af080e24845e0925d0c8208bc1d080311f76176459a84a314fe097453043a1a45e124c1d044ed89da2b2c28dc10b1371145e53f8a8113aa28c453d897b143913b608584ed034215d428b8a8114da27545188a53143a281c1ab90b28a2f1c144cd8a7c89db042c569925d158e1afc4ea8a310a362872260ca7f2362275225fcde91781128e53f8a07068a275224bc6c1053e1d4224ac50b14e50e8e1d18a6684f303e413c448f841a4142205c5170747144452f438781e609e21a6c07905b10cc606a82dd856e3a32148c0c513c509e65c691e284971a1c3a041d589c20a120b6c3591c25042e0ea810b04f222c420585450d561cca085c10b1161050651c8a0f067e2772085c1d504f224840858141061e1c8c12586b70e5a404439384551ce1050620585450d5e1acc35582d9228a021c03f88e909621044227857508c611945c6867c8217075413c840b0a8a1abc35584731242042c0a082f502da0a44190870b0e5a178419885c0852312fc51a8a65151a0a44547416d8e5a496c25f89910e4e1b4c43688031262404453441418816151435786ab08e6248416e87110bc20fec0a091b30ad20e1c1a9836302da0c8447385c1093a2a5457e8a1082db12fc51a8a65151a13b454741418816151435786ab12420b7438885e108e615d44de832102820e1c1a9849d138505062ba8545098225140a0816c85bb102c2a286af0d5611cc396839124b612fc4c8828101f219343938e1910de20b41d1860f0cf615d423185e10bc618c42eb8ad683ab0b740e781d504f222c45af8f0b092d0b7616e88b086630cc416642dd83aa35e431d8acb063a0b741878e211e7615fc227834d12da37045ef850b13690d3624a848f0dc50b760ea82791af218ec565831d0a823cec2bf8543113223647d686f3069a1b34429837905ba20d45b142dd861a117c16e84a30e6e176a44cc57f089e3cec6bc8497082219f65918b4a8c7709e420581d502de19f4189830f0c7606842ba8fd909521b8c1f989348c771cb492d8b8f066318ec198467d8e5a496c2398bfd0e460d0c7be8a3718061afc4f544a392da19f425146cd927a1b32429c9011b451cae73e8a348e4f4a945da8a7283ab14140ea46fda58e29ca0eac1d511611b364f28fdd138518ee4b789fd068a28e2198c9cb06ae2722197c6dd0dbe286a0eac38b03420752190c6310c6a2772176c86713a507561a9827902de0e4407c8e190a82150c0ea835d06410b3654a88a713bd075607c840b059a) (q (ReplayFast.packedGroup 6 0x42521adc35b0dbe49e2400d1e512fa4062393c1cf16d91bce7cc81cf0aee2db2364c2f9144d0a4636489f913ca0a444e283430de50a4636489f913ca0a4436489f913ca42b40e789f71d0a278a379c9f7039e0a42364c57713510a4614889f480230b9c0a490df04b21ef43bf87a1002202fa181c14921c20c0a35dc571003519de81f88e28bbb18e439044318d2a29dc36b8a92828317740a044278862109c31646498d72279a31bc61713f2267c51d461792d2284c1ac89e28bb3081c694433f8b2a0182143c33f050d154e50a8a2880c3154c2cb80608a7729cc50d8a5f014a28ba272ca731492299c3248a58858b1bac367870f058a4252194c32907211156318861680c3154403043c392d2288a115c395078501862af855b0a8e19dc22a806109ca1a541d285610aba14ec4f890e7045629d45488a6914b623e44008acc845726fc56c8fe7136a18dc436822b148114ee4c9853b0e7501862a3867708aa13942b0855d00c114ee437886b0fda1d2c29d85d91496296c00c8a8c8bb33edc848453b947e299400c8a4e80c345b403086c9125227c44f590e711b221ac3a589b51382269c5878f4680c3270419789bd13363a2c4f7872710d63f1c2f085b30e96018446f897088ab156c2b085d90d7627042ae853b0d2a151c22a895d0de611644df89d50e3d11562a38993137a1cec22a88f68d77176433b83a514d629348528a930d762a542a3928111f1176633b89cd0a7e1b244f585d90bfe304415483790e25273633b855b0a8e15842ae89bd139a266e4f5899a942b28540628a4892d30d5c4b44a1d8da61b7c51146258c4a18a434549f18c7a3a22364c6c913df04ac096802b010e0eda4f5c30f0e263eec18786b10b660b6a46ec34911b9273639383f70b660edc015812b069225c233bc55f0cee13942b0855d138227344da89d5158226c24eac8591b9a2e844d949cd9dd226fa4aec6390c6e27322eecaef0bba272a46cc95d1cee29520bcd0d302f11bce46c90bb0de511e6075847890fb28dc1ab8a228e4f21f438946778a8e19dc2af872715162a3c5238a8d178e18dc38f88591b9a2752393c55f09ca19dc2a387270a8e1584952886b0e9623dc4e04727952223dc42c8dcd0ab61c9a4eac55d1742295a33bc6770ac2157c2ad855d137a1c4c1878547133726cc4d589b71382270c79384550ac919de2ad86769333397c9194991955e2b7c17c8ab68cef26442f085470abe26644cd86950c9a157439d886b0cee1d2c47bc8f7133b1afc35c8a6693372a2c5238a8d14ca35ec538499995262a5453b8a4d1af629aa4c8c5610abe26424c9c64d0cb2295a4c8c55b0aba17842f989908cef292c53486771519018651e8a4100c2291233bc63310de21ac416874b0cee2b045a34991936e26ec4d980611385125e1a084968aab371c2aa44a583821292470c59f11c10c160a483048fe703843f941ed8cd607b20f5c66b03d5263e0298b72931300e481d46678086199a4bfc3df154906d61ec81b48ebb05543ae41578e2e055a43dc35f170d02ee06a80ba8fdf00dc3f7473d8c721cf2182c1ff0609207e1f1881e8a4b132c43d451f81f20fe428f41db8a4a076a4bdc1a721a125d692f90da92df132c76d496b8ea61f642dd46d589c21b5243ec30f10f925967dc82da854b40fc15281ee92c708fc886495b88ca12a24acc29512ed21565a882e710a9250e1738cea8c8705240a98cc48b830a5c31486251246170434583f3252908d685582a5046918ee31d8642927f00a4095493d81ea0a6249ac4651e5921a607b8e188e831d0443489568baf175c67f49219a862d4c66f45839b2e36542c18d90922f0fcc2554915886e12a2474c4370ba9239e01683b691c3118c5f548b9a2824aba453c02503bd226e29780b4902b1dd440a40af815e2c7a14dc0ef167905e614d8179005d2266100889690d335c442ac2ef1a71203e4078b0519ae0ba469d460f95fe183c619474182921d02429cd5f1aba31a46ad86d519e921063128ef8801734fc0058d54901f2c1417382e5199120162e892428ff7081c55d47c995d62ebc66946f985ce1be48af474d990e32541778ca4885b1b1c49282df21fa10b23a0c2e712ad04ce1f381328a5340fc72187c88a4f14a4293808a8e7f084c72247378b121f2a1e3c3e5078d1cce1f684b08e5b03c4594472584361914402471182d614c2385c6e112b518fe32f863f0be242ec36590a107e616e22fbc47d0bed1c16288891689fb182427e46bd8d7a245a299c65b0a651816363860507690f3e01683ce8d2b1b7434a4449893e190422447018cd6492234ac6d30dbe2dea115c7e111f107b611581ec8bfb164c72788731cf107ae0f585fd243d19a60ae9084853f12dc14f4655877a3d6a14fc71b053e1b0c809464996ba3c9a315c6d31fe1189e04589230bf1188e1de88408bb71b1c38545559c560f4228bc4b71729006e2bb801a897f05f42ed401b8182006a225c669243d006e00d8be50895006e51889d514fe2a0400d886713dd006e28b844b00360d8c38284bf14f9112e53f8a070aaa189c22586228c4f29fc5038a9d0c4727542ba8639150229b436086dd1276294a2aac17d02de29fc50386c114622a7414f855513a9176e1af834b066a1ab474d45d98bfe01042ed87128b8f03646e9900c857f18cc15f453d818e) (ReplayFast.packedGroup 6 0x2721a7c4e11aba137c1f2814b02c201142e3844f1ed2356c26582e1123635943fd8d25069e08346a882cf1c450d3e022814b00720f9443a42e1811207e41e583930e85021e6b1839d001e33d46b18145020a167c6af8581023e1dcc3bc87690eca16746b083e5220a137c2708d5d0212356c20a8877187e03bc8c48b7d010e0b82084d0f31ed231a45be844f201902768b68d5a801f003c8fb8ca0801f16646b1859f1abe003c63483c9028a03f41c6400f8792167c6af8581030e420446a905b013a30fc227810916ee32840a280fd001e35741ec834f0832121c92b811e801f420482d8469001e356c2cf8599235e45b21e4d1f7194216646b1839d899a0e6e2ce8d60801f0e948fb800f166e168c59c400fa3ee328407e81450b3e357c2c0839b001e420461f87f7069f16646b1400f8b3e357c8fb8ca1028a03f41cd834f07be16046348b7d090e1fe43fa87db0ed20ea400780bc8737113c82d8c690b32358c1c6c37317da30fa1b9d03523490d3e2088417063f45cc61f42eb886645ca081cd0b05d6166c0818d61063e356a175c34f0b51040e01c8d0b028e01146b185810b36358426583e105d631a406a914d03620f248648ca10f2a1e5c27081f9020620346ae8c3f1db601441f680f300f238bc67a8d5105f64422175c59b1ac2342c79d8cf505d627121a7cd0b062a05bc68581471ac6166c6af8ba90f261e2c2c08cf5133e30fc1468c690aba158480f43299fe631a218fc3f3063e30fc2198079073a0e6c2a2431f85d60c5603c8cf485d7358c0aa858501b606c43ca81031ab61dd43c9877f201632844ba8ccf020a3b7c88b84df1aba0af622f8f68844f358c2c289b882070f84265912280f71e943c940799ac6089c08182b300f6260c82a8f3b199e31a406a80791c42328407e8e8680f3358c03d898305660fe42c0822702d61b3c15e81a11aae01e47188530857b0acc6b1807b20aa333c0a389831e7631a41fc822702d6221406a8d6313060c2c59881af011627043ca80f30a9a3b048d18c3e80f7089c15e822702060acc18f82eb00f6333c4dc86e71ac600243ba87951752166c6af42eb8dce26ac0b58d57065244c465083152186333c7fb800905de1dd4699879504260bac0d8431f8566040c1138561063d0ca60d6838c862b1b3c26f8314863f281c00d86cf09be48b4650831587fe333c03d84ef09f2355c03c86b4857b48b465042b3857a0acc6678d631ac216140aa8103044e06b40d0819f18d203540d887950eea0024650913107190af61598ccf1ac635842c281550206089c0d68885137216a479d8c6901aa06c43ca87991d821dd40048ca102c644c441a8d252216359432880f3187e08f494942b38206089c15986cf03360e7a159c19b1355040e1138d63055e388465081031ac2161426680650f2a1dd4822831f199d040e081824981b603542a88c3e8207040c26f8227055e3884650814d006a06b40d787930f321dfc4238ccf00f613dc1c68d5d03b609240fc8221112e3592124cb17044d040e113816b055e3884650814d006a0bd46b18c09180e430c667824906a60dcc6aa82bd05660aec692821905d606bc3c987950f321dfc3ba90e3208a040c59c83f5108e1b943dc91750a6a1c0c6b281e1040244dc44b8d5c85d7038c06a8d5f002a31a2124c22702d60abc7108ca105ea06b46ab838d04920cf442390e30dca0bbc17590371a66084c18a870706520344071891d07f2357a194cd65194205346b18c09180e06bc3ca87990eea411408186c316721a9c1fa87b70582075c31791a10732357218fc19b13690926650814d1ac61dfc3c98ba91abe3cec8438c68844f06b419481ad044e0e441578f5906a1089e75e83531aa205bc0d6832907220684113424797fa277a113c33d02a626ac4d789ad069e0a8418f89a713821f3431c82270ea21ea435c8249048e38dc10289f293ab0f8c6b249cd882e16cc6ad49c5a10230fa4d4c3e507b20f7c6b08d5d1ab611bc4c6c4f11ed1229e07180db01aa357c61f897918d1165e232859707e61a72394c3e107b6356c6ae839920611b9e0a3814d199e3ee46504551a10231a2043c0870b3e357a043c087010a16040ad8ccf02d235840b08ca102ce050c0778c6916fa0f942a88d5d048607522a8cd61194215442668b371ac610f4812455187ca2df401a8d51199e014c1d78d2501621dcc3bc877d0efe3a4c408898d05f6438a058cc1f055e229c05843af81fa412c15c8b0a85c3051407e82e1023e07e43bc89250fba0ebc6ad452d8d1216a2295c54f0e51127e37388df1de900762ff801c8893289454a8a7514b6242c543401d8a560704708849f09161544224807100e601d400e452b9c22127c2458551089216a4296852b135201cc00e49a99c22127c2a885a90916112432080f1125e085c87b499f8832265214fc4cd0a3905c604980fd0f261e543b4877f0f161dd4876884702e2002482286e5053d266e70681cb1c8a49224bec31911d5257608282ef025d010e047804301b600cc33390c88ce3095c05d466b8ce219ac16f48f985de4b3c89448df91be157c2b782c906f223e44af8df9129e2d2247cc6e704b923de63282e918ad237e1b3836116d91cb622f917e8cef084433b44938e5a489a164c3671109026624991c10c82101c86b82c9013215b46ec48d98dd6))) (q (q (ReplayFast.packedGroup 6 0x51c0aa814d199e35846508107095a1aa42df407b9abe08840c282191a4a02040448085123a34cc0fc8081205e33d403d80e3006e011c3a4876923260ca20c4cba91ac5061e6a88221007a061410c8d25006e02040448085123a34cc023813f1a1604246af80e303f23a540a38155029a333c6b0914b194104266a88221007a061409f8d0b0432349401b80810112021448e8d33008e07e400385c91ab604242ea905d11d2104421c8673154e358c2fc8665207a31a406a818722fe15541c984df075614943ec8d610ea613dc0a38cce830f35946ae8b59072a17ac41383aa82133544110803d0b92356c0c2813f1a1635940408089010a24746998007089e04242598411030e35741ca87e51ea9061e6a8803d0b920204003813f1a163864084c44f043208846ad81851a4a00dc0408089010a247469980471aca07e400386731e2640bc0848ff319ea31a4806876d0faa1f9c3ab8f550bde051c0aa8d5d0dea333c3b88d60830b359400383e707c6357c6ad85b70a861d6201ecd51027e342c10c8d25006e02040448085123a34cc02382211aca30fc01e8185034e06840d48ccf19ea31a40c383e707d20f8c1ee8d5f1ac2356c6ae84f10579061e06d81f9010202240038749232218443b48d5f0822456422784aa830b342c03dc147029a0614667403d827e342c61f82191a4a00dc0408089010a247469981c9044207e46ab803d18d201ec0d28cce830b417c650407b83f202040448085123a088410c8d251a66072401b813f1a1630fc6ab803d18d2036c6b2814700f63584885878512ba056e0cf8cf480f7051c6ab8c3f01b608846b280810112021448e8d33043207e4003815b194201ec0d7415b9a4a00dc0238007095a356c1f18e930ea61e143ce895d03b233d4898823c807b036c69980471aca023c12c91290eda1e8c84481e705de170c5ac8ccf007a35840aa8b56827f003c66782191a4a02040448085123a34cc1c08e0f0616355417789fb057632847108cf510f64b5a09ec4650d3904ee3c0878d02e5004604280071e36021404480f7042a34cc0078ccf0276041407e8cf51942061c0c48b1518d2355c15780108277003c6678085011203dc10a8d3305d2086c69281c9006605240fc8045025e1e1c3c087a70f8a23b42de8301049a328415782b5162a04a46aa8cf500460ddc0488d570e8a09641ca8c6904723572007c007001e357c07b88fa824715c44af4111a53a358a026c1db0a71003e00388fb001e328402683811aa2053c0818cf5006a056c003808301d203bc0de812318d215a461f902b137226cc20b84830902356c4de86671e2216d411f404d809a003c088818f02b632840d6882b1aa2355409c802b00462af415b89aa822306441c48d55020633d40ad813902220cd41cf8d5706324b7a091c44f048644d42808c40801f041c83b4007801e001c6b081550276342a007c007001e333c09d8d0b02a605346a88ca1020e048c003813b1a16003c667814d1942041c0a1813c827706fc2ad80070286003c09f8cce824713e427782c6810f01e46854007810e048c6858315000e35842cd80870246342c0038d611ac6003c66785811abe267c5d484f5187e1e543ec8185089e04ec0d2824322a23da41c98d5b082a0f7c1d5413b889e057c09d901f005645441214185810e048c6858d631abe2ea43c987690b02267c61f80e3201a1542091c39b000f003c667800712ea3282087c3fb0429001e28480871ac6003c6678581099a001c0ae810f1a1616a4453872921ea3b7407f838c821f003c667800702ba021c6b185810b3e06446af83e5021e33d41e49106821f167c6af800f199e064400380871ac6133418e810f0ac60612003c0871ac60a7c8058cf50246001a0c2d05b16f9048e0078103199d043e0078ccf0e62137c0c2815b021e021c6b185810b3e44d42b18d5f20b6090c75a841108320c7a003c29f1aa2021c6b184cd006a14240078ccf0b02342c2d491f9114e1ca409180070362432415cc79705fe195a14fc00f199e16043ba8795053e342c45381b0853f35441ce8c3f010e358c26685810efa20448e78d650ef21e7c0078ccf02b603bc14f83fb05710a7e0078ccf02b6021c6b185810efa20446af83e503220a7c1e4c4df027d0e760438d63099a16043be8811239e1dd43ca87790f3e0e741e480db0b3e342a1e4cd6507f6003c66785810362342c0ad80f70573252410a821b1a66349415c90fe873b1df440887790eca14240438d63001e333c2c08d5f0b520f9420c815b053e21dc1c6c4df15550d3e10688968213036c06a8329187d021e043834e8207043c0c28f8e801f003c0818109069f16546b04109801e040c043c50900c1003e2cc859f1abe003c5be8b771389003e2c0859f001e358c2ce8d61010e3284084834f1ab6357c1f2816119ea0e346ae855b073a29041e48c3f006602445d180ad18d21d8c3b3804b01d220348ec87fd0a4207e424685e91d3235921e4c42b18a50e762088419130e30fa1c6c5810b3e003c6b1859d1ac2021c6508109069e356c6af83eb073235841f28cf50b02156c8b6910107961044634844f0b8d0d3e6af83e519ea04142658e1c8213357c67a84df09c235741a78c3f16ee024420c80ad0ebe1da40848d5b099625fa1a7c4e11aba33d4077918918d22df41a78411082a) (ReplayFast.packedGroup 6 0x464c89490ed017a3574699824d089e0f340c58cf5001e333c08280431ac201b43c2876f032a31a40088d5f16fa065c6ab8093225234cc876824d1aca004e885903f1a4900460cb8d57032a31a42b88013009e0042009c0130006126a009c00f199e062c67a81050086358403687850fd206546348093008a000c1ea83fb07e60fb46ad8d5d00720e5411580130b862d640e381f28087003c667818b032e355c0ca8c69000605a4042807b01ee010a03dc18b032a0214001807b00a2126a03dc1951abe2df40078ccf031633d408281971aae31a40038d5d10a604fc1ec807b050a1e1465081b7095a3542042c3f907ea0fbc429407b8ede1fa48ac919311e230fc6af85c91ab5010e54d808b1a6609d412c8904807b072c8bb40119a6609d412c89108007000c67a818b00224a8c01e40118006068467a40038022342c0078ccf020a001c02180030035010e0088d0b001e333c082807b0007003c667803d0292137c09887870f4e000c17a81f9010a02040448195032e13c46348d5700863c7c10d82151a4a34cc12c8a6e80f70044685800f199e041401e82f503f201ec6b081971796010c2888a1a80f7001c4af4043999e052417a8d571796456c0db40118022010c00180810112001c04384370872358c03d85851ac2117c70c84f10bf20f4203dc0110086021c2198d5b007201ec63480d500a600f40a9800303f2001c00d90c909be0f8476f8d6109ee333a043c003010e357c00385891ac213c44af4087800e1aea03dd0810023010c208803d187e004468581530ec21072008c011187e024401e800f0326333c6ab8105027606da008cc3f012200cc0218411000600f40fc805318d2034c03d8d0b001e333c0a480110eae1d8c0564011801e333c0a480d3010a020404480111abe0f9c1ef83e51aca356c6b082151a660ba413e844f1319004600380111ab610bc6b18f592351004600889d480f731a40298c3f00861044001803d03f20204044800702a640ac4ca8611089e11ec6af87330c8217e42b883d08087000c01e80810112001c03d8c69013a010c22f84aa8087342c0a981f90102357c04380b71a16010c61f409d80f631a4029800f199e041404e8ffb187d027601e800f199e05240408007000607e4044803301a602746af84ab089e45b48ac8d5b0eda00444ea8756813b034c019803d001e333c0a4800303f2021c3a4877f030d021e1ef809c80f7000c01e82f503f202140038ff308c230fc6af803316ee01ec685800f0326333c6ab8bcb008a052408281b70f0e1e143e291991d260c1c6ad83e50dea49b46b0407b8006001c2308d5f1fe630fc0fc81a5199e26a48c84003810201ec00180b7187d000e0438cf5006600f46ae80031a16003c667810503121e140a4807b01020224003818f16ee034c255846518d1063e02481f90102022400388971d2635941ec8d5f0c0612ca0c4c00f199e061e0db81971aad000e6ae8049007a07e40a98003187e00cc06d8187077e357a0c3c08900e6020404281f9007a357403d808719ea000c61f818718d2001c8e2418781b600cc0a980070312357c2558187089e460c6b2418987b2010a0c3c049000e12ac259844f0c1640343b68757120e0f5c6b0926d1ab5000e0018007253a15c46af801b0b12061a001cd63007a054c0438cf500f6357402481f90112001c2ba85d51abe260c1ec80e3031243243c9878b0005021e043807b1aba0204817818f0316342a0c7cc3f199e001c06d81a1031e00f466782f517962b22084c7c52301021e007803d05ea066475e8d0a80f7357401e82f500f6021c007810917aa33d2084c00f1a1600f40a98d6308220bd40fc8109034616144c1912d1ac1068e0078d0b132a06c461f87930ed2068c6ad85c91abe464c0ecc1a518d1068e024803907ae4322084c00f1a1603546008c68810f01ec6ae8109007a0bd46678149010e33d40d18c6903520e3a0d1cccf0d1e333c003818f89be13840c3c95f1ac10426084818b19e9042603d8d6302de001c8d486470e5e1aac6f5407b9aba012401e81f900f630fc01981091a16003c6678149030e357c5bb83d91d261d240c587850ed233d48c9810518d206dc0c98d56830f00f40848d0b001e333c0a4807b187e00cc6ae842f1ab6062c67a8105030e034c0ca8c68830f0f5c02481f9000e3a4c3c291170262358426f895e821301ec61f803308223574024803d03f202140a980db0212357c2178d5b07ae184467a903916023282084cd5d00920f64308906f19ea1da40849159033e31a2084c19f048501ee2088d5d009200f417a81f9086e10f46af8d5b07be00e40c38d0b02a6038c03d81090e92349422782430f42086c107903d1a662d6412681a9034a2f2c0f441879aba00f40078ccf029204fc084819516f904fe0ca824280f735741ca803907be012401e81f9010a0204044815301c614643a487d90f422b8c6b282151a660724084844f048640f4126807a821301241ef803903f21d243f182d1010a0224003919f24322624751407b807a07e493981e5199e0b940d18d56807b07e404280810112354448e8219044234cc6928d65039204fc685803d030a04246af81871aba01ec208818f087a356c1ca83ab0fbe1f5c3d387e320ea3d54126844f207a090a0c7cd5f01c6349401b8d33008e001c6b189832192)) (q (ReplayFast.packedGroup 6 0xd40a5804507ca037c749863b039601e4634807b19ea416c46a82710b5e3c8a03dc9cd10ed01e6047912511ca3574126880480ef1dbc00180211a16001c73f8f9d001e333c0328d610296011478d81c5223e357c06880e9187e0f946348e93011e4494472863b1aba09340e5880480cb00846858003000e39fc43c8ca10006008468580071cfe05a429c806503b63ff2032c0211a16003c66781690006001c73f8539038a03bc61f80e918d23c6c6af80651aa235545b182b711a625544f68d33110226f2032c007000600846858065194205a40078ccf038a39fc14d8e0f06f60e0406880e9187e3554634808f16c614e447c830f039e34cc2948b0e80cb41dc8c788b880873b1c8714021804201e467a402182de00846b080030dce001c021806502d601ec667810500ee14bc29c926d1c7a137c1fc8d5b1aba02140988d5f072a407c3c2844f0fd2458a03bc06500f6333c0828045004235840b580430492000c37380070e1235940c281110e22137c098878500ee349410c80e70d1e31a2088c04300ca00846b087091aca0fe41fa847107de357c6ad8d5d0006001c4dc9081137a31a42419193103e1db203dc0211ac2000c08b813480cb00846b0800300f6333c7dc8135194201940ed8fa080f7354412480211ac2000c373804500f60f541fa83fd1ab6359401c929680f709246a88ae9008600846b08007180e21e46508065067a4204634920b02e22422032cd5104920b746aa4043804235840018007187e010c0b28fb9199e01946a8807b022214c203dc0211ac20f541fc83fd1abe25846b24065800600846b080431f72333c0828c3f0dce001c097808907aa0fe41fe83ef00ca357c6b289812322081c10084df1a4a34cc4cd852e8087010c61f824902de00846b080030dce04ec667807b025e0fe46af8e39115904be0108d61000e0444388407b9aa2328461f80030dce0924019813b199e01ec0218d5b1c7245941d39127008a03fc3bb87830eae4a1417b812e8277328402180211ac206b4001800702be04d408b8d51027614c40ed8390827709240b780211ac20fe41fe83ef1abe35946ae88ad0e2a1d8a09ac0211ac2001c60d411782be1c1c5aa4043987e00846b0800707ea010c8958cce808700846b080030dce001c021852f09be045a021c0211ac20fd412480030dce001c088895f0e22354409a80431a6638e48b28411076e172c5904135820a024409d411781221e3a088c10500061b9c26f8065026102de25c81db105101963bf87931c6d008600180070042019461f80db016e089c4dc8fb9137e14446678117123e044208bc0030dce3b1a05bc0210006001c65080b7200226fa05bc003000e26e42c28d63016e44cc088c53f19e902de0328c3f01b6000c3738e3a80430084032c003000e26e42c485850222357a010c003000e30fc06d806519ea02444dc85890b0a357c6b1807b0a1600847dc9161199d01ee00189b4804314240018007166e142c28a842f22da165c1f98d5d18d20edc010839300f6113c2548f17129e1bac2bf407ba0fe4032032c5090a7e0aca008c5cd08da4162001c07b18d2056c03d8c69016e357c0088d0b030e30fc06d80651d82000c6b08117199e051c0038105083a10442308d5d1d8e445a05bc18700ca3b040018d61022e333c03d8c690022342c00380b719ea22b439b84df09c243cc6ae4065822e333c0088d0b0f02019409a8847123e32849168cf4826b1e0409f8d57022e333c09a82ef1a66063c3ca80031ac20044685814700f631a400384e11aba11bc81e827104e606246af80e30b1206c20c4d04d08c104d60088d0b022e333c03d8c690026056a032c781027e355c3ca87bf000635840088d0b022e333c0a38d510312019c5e58135060e1444032418980220624685418f8022342c61f80db0f2a062608b8bf3199d000e0088d0b0006357c08b8ccf028e06243ca80e3035d06263c68117199e01ec634819f19ea04140c38c3f02e702440b9418780f61542001c0111a16045c667807b18d2000c00a816502d632846a8813f1aae00ec3bf8793241e271209fc07b035231a2043cec1010d045e0ec807b80f633d405bc0111a1601e629f807880f70044685807b199e051c06a8b4c80f7417c03d409d8eea021e3ca920a80f700446858ca101aa482c65080ff01262cba021c2e90027051c8074011832a065c6348d57002234cc13a82590521004600884df001e333c0c58cf5020a065c0ca8c69008a000c027801300f600b40e381ed0396187c69283d3006e35742708d610086126a03dc04f0006126c009824d0022003c667818b19ea06546348197008a000c1ea807b1ac213846ae83ed07e20fac6af8d651ab62df401c90ed0eda45248ec8d51040e1cfc6928a9f04f501ee0ca8003031633d463483f907ea0fbc6af8d5b1aba0e548be81168087024c1fc83f51abe356c8c983951e85004e0098d6102d2013c0ca8c69031633d400181f50b8606f424d895107f20fd46ae8d5f1ab60e5408b4013831633d40ca8c690126003c6678105032e355c00987850f2206dc6a8838112fa3552009c01109be003c66784e11aba010c6b28195000601ec1f68d5f16fa004a03dc04f0935010e1f888050ba20f3a008c18b19ea06546348093001e333c08281971aae010c6b0806d0f0a1dbc0088d5f16fa) (ReplayFast.packedGroup 6 0x55c4e0811110b237340388e9f138508b6148817f9cf226b20abcf2f0e4d04460ab8071138604444de817f0ab626dc5da886d1006201c3f086dd0c621c64322855d136a26cc35f84b70e4208b44df8231061e26ac4d68f6f1fde26ea118c0711386172c31189ba845b0cf425b855d1366101c03889c30dba0cfc43f88830a1a3efc9098f5b1b8a052410683b907ba1784116823108e611fc2218e93074a1de446984da84630bd403889c300de0a046dd859f072108b62ae85810b361674932901f131e345a0bfc9b91ce226d2088c11102af26c456089b4822301c44e1822d13763a7c0ab886d100e04444df89b5202e26e42ae855b136619544db4111822226d20abc17f02ae26aa0bfc33d045a26ec118866505223f2c3148071138626bc0e18e81067226b40bf88210bc20622118c22d137601c44e189a70c720d0c4d78fad052226d44d6909310420a2c4dc422d8be226d47ef86bf1372152c7e489a682af0d144d34111a02e14ac4dc801d136101c60888071137a15bc4db89b50de627041b78573136501c6038856f136d01c603881118abe26e2038c4df136a142c4d686e5031e26b44da86f31382152c2c089bf0a5e2db46e08c190ab2269c03881571355012e025811082f3012c0bc422b8096147a113c04b0b810886025895883db012c44d41e98096149a0f3c04b09f90796025862683c7012c30041d98096275a05ac04b016907060258976837b012c25241b7809607020d1c04b097904960258124833f012c32841998096182a0c7c04b129d05de02581768313012c4a641878096252a0c2c04b128905c6025893682db012c74c415b809624ba09fc04b125904ee025883e826b012c493412f8096248a057c04b1c5d00be025802e8117012c045407580961b8a038c34900e201d2051cce9198a1624673407585461b3c49c804b0cc23c4c320868d06c23bd47548feb10621abc82c8c13046101c646f804b0cc220c47f580a31e5201c40ba818b02f20e2c1d8832c80e3012c367829700e20c342e0407185460b641c592d90b3e1664038407388a6363a038cf8517da41b2037c64d17110196257873a80a334fc1748d6c809f0524032404b8096232402786f3039e2e6a027c04b1e5e2322025c88500de012c0be889c8097012c468804f11761934028889480df012c468804f11761934318807100de01cc03a88950dbe02bc0b6888f11121b0485e40af912a02bc2b088b2815f227402588d1009e22ec1b6886b0e9639c445440518f5e2222027c8850ac2221444a8571116615d4452804b11a2013c45b8e9f10d6377443787c7115e242c428888d11422c4444490a31139013e02588d100a2013c63b89290cbe177c2f08b9b1182224c35886b9112a22bc348884d2412373473c829080970b2437688b7015e22ec44a804b0522078c78191bb0abe22bc4608071009e01d445985370a223532025c6610dda012c039829306ca3d2a057c0af11821bb445b864b0e3a013c025812f111a0d94337827504fe2224140822d094e128a097c0af11821bb445b85e300e619cc03a860d009e22540f18d4e815f19cc37688b700de013c03a812f1166382444a829103c602bc44e90c10cda2294258847d1a9102be37688b71c120a4444a81e3025e01c4037804f06aa133c6a1889106ce237c7e081c5015e2e0a097c56b1109045e327832482231b3c4a386b481f7400424a40e78a1636e2058c43d130d0266104820d0cf102160ed82c480ff02642bf407b803626e203cc3ef0b2a227a03bc615023d01960ff82e912ad008600d8c1c801f0b3c86a40078b020e5401c8049040e01ac3f587d315c6120c23b87ef22c61bd426f852e80070084685800f199e01946b0814b008a000c00380771942058460e92d91e3630fc06880e91abe00cc63483e500f235541c083771aa2355c5e5807b162a04a467a802b01f619f405f86f9089e090c3c28d6523aa18ec63e407b855e0b4c4b14079867a001c00180211a1601dc6508c1d187e4b640748c69011e01946b081611e36357c1f28033001e333c0a589b916c6199c03d82cf1aa218ec10681cb1aca01e43b58ec1139a468a03dc0211a16001c00192d901d231a40b08f1b1abe307461f800f199e2c541d08cf480ef00846858007000601946b0800f199e01dc6aa807b187e26e45b1807f055e0adc6a88b3d1c1e03440748c69011e23e486a8d3280ff046c4d583ff13d214444df407b80ee355400180211a16001c7ce80651ac2003c66780ef053635441c4807b05d234cc5c2807f03de1c4c1ae8365184101fe00180211a16001c14d8d5100ee355415b811b00fe0b544d5407f800600846858007053635440078ccf00ca358403b8d5500f60ba469983890b6240fc26e835d06ca1c3c610407b856e03f405f83030f02400440a40778042342c0078ccf01fa046c01a8003000e3e740328d6107020ddc6a88d5717961be40db88db1aca1e1c3c087850f8a1dd42de8d2500ee01fc03d80b10b662cda03dc0030042342c003838106ee003c5e58ccf01fa35446ab81b70f0e1f142de8d251cfe30fc03d8d5f010a04f463440858042342c0078ccf01fa35446ab81b70f0a1dbc04780d311f22394699824d207d01ee0108d0b0702003c1bb8bcb1aa2333c07e8d57036e1e1c3e285bd1a4a1e143b787811d8201946b086f91aca)))) (q (q (q (ReplayFast.packedGroup 6 0x22f20cdc15d01e6067c6cc8caf046213b493882391a5104e603b8037195e13d46ca85011b1e0f6c688815509be09bc0cd81a7034a15e42b38edd19f23624638875d1b2e024c78e8437122a19c41258d5480ef00dc65784f51b2a14046c783db1a22055426f826f00e2066c0d381a50ace33e46c48c710ad21d7407f86711e3a35541188d8b24e201da083c06100c500de28184fb1a2209bc0838037058e04e201bc0371a520b2c6fd426f81c6036c06a8d91188a25e4638413982b2041c09c823d9ada13d46ca85011b1e0f6c0248d1102aa137c2b3875d167e3c746aa81851d2a08346cc40dda1b632ba055c3e5059240c46c840a798e234446b6808f014e000c0a980e1035e02ec3ca824d04aa3b0469f80ab207e08f2035ce050ab101560a584e11b1636641ee8033008a03746aa85bb00aa1f5c3e987e30c0e23c42e185c50bca113c69f806b21e2034c63840dd87ba00cc06e820b12d5098e06a811ba10231c204bc11b1ada054c1578f0105b2362401d877f0f262fcc71b80d101c6038406a8c451b223554638809704de098c8cd42d9849a054c86a8d3f05d207fc5ad879717e6038406a8d55033a31c216bcd6d041a0b4e2d98d9884eb037c0698d9118e2065409e425384a6166c6c883e707b236646c784f122e9094e0b585310a7213c43848d8f07ba3662109c59d0559083e1098d3f011204ec0018f9d06f636241298291032a09d2099ccaf1e020ffa027c1f9027e086410d820f000635b46cc8d3f07c60ba4027813301ba364421b8c4485a30fbc2ce84f105590a9e15382d685930f6c1f08d8f0732362a0fdcd2903f634fa162cb9f20650b0e1ca83d707510afe50f8a271392194c39e404d8566169c0b4804c827f085c09f42b387f2169c156429f8dd21bc429a4237a22e419411b42738b4a04b42ac8f1b0d9e3a6c4d24241a35a14c211bc4e10c0d08c610e83f301f200fa116c3f9208106062d192ae81cf084409f40c184220492054c45d12b624d4232843508f1018e35d89b880330a2c1168063152a006454880e714d225040cc80c080c7039c03180a9174221bc435882d0e962b046e789d1068a40441208f53140502a603187170032039c200864f053e18cc2088a671bfa139456082c310c217843f687c7105a46dc211867b074e037410589db048202a411b8291246e2a142f68b9d104a0ee45ee4063845a018c5354065830200ba031c22d051619cc14f841124c206642548f44803308b414580e7053e00645358a950a9e1c5c200864f0c662b0416188610bc21fb441686c7236e108c33d83a50b7218844ef8237246e2a2437482be8033006403880e71e4e09ca00cc0710ae221c43a7886b0e960064038828b01ce2b0453a8bbb0ac2030200cc0710516039c14f8a690ae2297c00c90b514c2298c2e585f3061e08c200cc6330dba01bc793886f105a115410584010c9e1f1c22d80d708ae0eec02487ed00c6153403280190a2625aa116c28b056610442ac822d00e10b0e319899915810ace145829f082219cc1598a690abe12a406088f51b790ace2af829f082219cc25482b305862982159c54f1b790a2e379827f839e039c14f827f15263cf438e80c114ce1524200864f083e21bc50e8e8a84ff09fc0e780e70802193c14f85050a8e107c4378ba11e5e1ada13fc27f039e039c379833d0c9e2a4c1a58a3713b63dec511427f839e0a7c20886731e7a12a4158871d0182102c7b540e781ce296c14586f504fe19d40738f2f14b509fe07386f314b5039e38e829f082219cc15984df04fe157c58f84a914a615342ac80e7149d09fe1598a5d04fe2ed2159ca51056315c4038429f882206644b941bf837e01c2145c1cf14b109fe435874b1582293a139c57104fd03060608a7e84e3124c231891482df038c59340a584e609c40b78a6b096e1c742c0925d00e21ae428886d70e3e217c3f0880709b205f451d80a505163fdc73a428b8d721c7c42f87170562186c24b42738c72277a138ca6b096e1c742c0925d0dea137c29786b90e2e144436b871f0c92217c42c87e11006136437f811b05ea08341388a1111ba28ec052877b020203fc5f8875a84e31c742c0925d0a221ae438f885f0dae200c36486fe82f314ec1388a7702f2063c53841798a7605e453a863104e229dc58f8a2f04e60a447e08a05098a286a139ce0914ed09c61388a7504e629c4517828b0bfe1bf2145c63d05da3bac14842738c9a28bc1388a7513a61ebc50d41798de609ca0bac17502f10a161af807084fb2814142827d14e90a1613f886b0e96376c4e9427f9cf6286a13ec1cf14e63cbc963427b8aea2942139ca7704e34b1c0e78a728493045c52e4243839e283211fc1cf0d6d03ee97480fb074508e61038af884631b1c3748f670b963bb490b8f6d06222b12116c57b163e01820ccc56100e1044614b819880e3055c4e0811110b2373403889c3045a015e0bf8509046226ec03889c302ae27044d3811110b237d442f8803135a428c4d78fad13561af402b89be82ff08c44dd817f0be608c44dd817f0dd2176a0bfc071138605fc4de81571382044442c8dcd254a26fa0bfc071138608e414881571382044442c8dcd02fd08e611f82391d4d08fe11885f1137508e64d68157138201c44e189a7022221646fa8dcd0dbe428c39d89af0cb2122423289b28463) (ReplayFast.packedGroup 6 0x584208847704e6364207dc0231b160e540028cdb020a041c6ca83e109be01b43c087d90759008e00080230b3a000401183f502c220ba057c1610b4620ba025d1f70001008e0028cdb1b2a052c26f8001008a02bc62280330096008c2c0859f1b220f9406f83c70a3a02a440583851d82000c06e820319f220d46944023815e31146ca84df0002008c07d929f19f103ee000800519b60584082809100da1e143b780fb1e35008e6ca8d9107ca008a07dc00102c206540cb8c711b12034c472912904ae34fc6aa80f504222a6c49283f31b1e44946c840e1a3ee33e2025c0af188a00cc0028cdb1b2a052c26f800102c201148fb8cf9020a03842c08515004603dc1f9808b04ea07e4015c7490efe01b2011c00519b600048fb8cf9020a00cc6ca814b09be01146c880df20ee00ac0148023021a388c02586f100da1e1474981f9015207cc16781fa81c3001466d800123ee33e408280af188a36540a584df02c201b43c087891d82204406e89b90f964a6c5d688a30af236441f48a7d1b1e03dc6cc85ad08590376048859f0b3236446cb841901be02b2057c001016247dc0c18986807f137c0008161000a336c9628cf9031600fa007c207040234a40078d3e80f30af46c54001800a336c6888147008a00046ca807919f203742c080491dbe44240d884df09c21e543cb87991b1e0cfc76087d9101a365c2d482bd07da362c1f084cb12de233487782fb188a07e46b680f3015d037603c8cf900023654688800519b603746cb80631e3a4a74622839709be138407d8d8f23c2117c1f686e9079643ac387802b0d9e04aa06ecd950b0a018a03cd22d00e206841c5400182ca344403c859b0b2a36446cb80dd1b16440c1b58cf907ea01242c0800519b63b7c26f85350dea051c0228ba5053e1c0c6cc8001015205ba06ec10700f2166c6c885951b2e10541ef8039074a3444024858102ca001466d8147008a049c1b5802b00522e9407f8d990826363c3cd820b0402114c06e407980c6059468880791b2e161c6c883f9105d01e6688807702ca001466d8147008a01e46c781070a6220a4297822d07aa0ff46c58d911b3200e40038d2901c24a5c6b6410789e60daa07fc3ef053e2fea070d18f20d101460028cdb22ea386c02840dd98e2355420d8d3e8093038c0248d9081833da46ec86c7205a436422540ab9a2210442198b79188901de06d8263188901662e28d3e8093036c06a8049188a31c42488ff28093038406d80d51aaa31146388ff3207a10a421c911a807f156c9544005800a064403840379b1649c436c40059a2200dc00280491b2a3c7403b90c312f633e46c4805902aa31c404986711aaa087407c803f0176093412c91db1a7d01de03b81a7071501de0bf8049809206943f84049a0aa33e401b8d1118e2024c0248d8f020e32bc0a6807712f636243388d5504563644229885a80ef01246c7905519f231c40af80c11b12069c038404982be00142c0803707de14c2002c0371a2209bc0248d8f000a430c67c807701fe31c4055814d01b902ae0d887930ed204da03bcd11006e00148618cf912f636241378d9502aa06c43c9876900b231c404985fb098e44a41268d551a7e087440e92b080b306940bf40058092363c01b8d1104de35b40a981391b2a02ac0a8846f034a43cc25d901f0942362c9388d91188a01dc02c800482a301246c781391b2a02ac688803704de014c86d8076827334446b681530092363c01b826f20aa33e40d887930ed203fc6388137a01a113c8c340ff87de0694880802b1da9012609b8d6d01fe415467c8107195e34440a6803502be01241378ec903623c043c987970ed21c548968d991b220ff410d83d92326022c59f8c7101d6355209bc0ff20aa33e40838caf1a22053401a815f006e09bc0d887930f321da489691751b2236648c988bf1132082c63881f91a7e35544c5826723b5041e01b90da8183024c6888d6d02a6216c05d867108a609646aa8d91018234fa07fc03721b636541ed8d1102aa012401b826f195e01dc8618cf903621e543ba900b014f041c6cb4077995e365403b9271014e02a66b682050151029e6ca8caf006a34440aa90c880ef344401a8155219235b4688815503720ae433f40379a2209bc26f84f50a02140c6ca8d8f02aa0f6c01b8caf00ee04dc07f8c45014e04e2054c2d71a51029e6ca83db009234440aa85811e3a16146cb80a7015205446388411085e468c6c592710ec61f6c16140a79a2236542c28d971e3a35b465781550006029c10488b50b2e3cec3bc9271206633e20a8cd6d195e00d46ca84e901f23664943820d0eaa3f944099271051e19cc2f740ff80ee35b401b8caf006a13d46ca85011b1e0f6c0248d1102aa140c26f826f02ba160478e858512f2365c6388437239633e407f8b3f1aaa13a46cc9287229205443b69271201a113c2db415d995e36541ed8d1102aa137c09cd1111b2e097409c413780ee00dc65780351a2209bc09b823c827301849744077806e32bc27a8d950a02363c1ed8d1109be09bc03b8cf90a7e3b746cb407780ee04e41cf8037195e13d46ca85011b1e0f6c26f91071b2e018436392e880ef04e41cf86cf00ee057401b8caf09ea36542808d8f07b60124688826f1e3a16140798d97033e10dc8e58d9919f203fc0cd80030416213c7a792710056)) (q (ReplayFast.packedGroup 6 0x244a01cc00519b600046578145006a01146b68f01027e000c07282091d2646641f382d31b15008e0118cf9001e364468880630b0e00b629f8d96804734440008caf001e3644071800519b603f40a2802309be2f0c09840239a22003c6c880e3000a336c3888909000a336c6888001195e36440718d6d05d234fc74682af21aa3c02007c3f9001e34440b480f7038a048c045400f801e01dc67c800519b6008c94e8c45012200046578145072e137c6fc852f1c7202b420885591ebe2cca011c3f9001e33e40028cdb000232bc0a28d9700463444031807100ee00b46b68ae91c7236240d48c71012600e426885491b1608bc8b280ab089e17546224039801e33e40118d11000201dc40d8cae805b365c0118d1107f2003c000806300ee33e4657816b045614e400187091b32082c01680f3188a206c0028cdb000232bc0a280450a92094c308402d8416001466d8071000232bc07e8145006a011448e808b1a7e08643f98d291b1207240d48c7101262b4412a876d052241443a381eb1b1e0e4c396402380460fe40b48d970a72378c591402382d20fe40078cf9000a336c0008caf028a14e40118d89032631c434784df0565008e37a83f901ee05a4045807503f2001466d8001195e05146b6803b05ce456a007c02d0046362c1758c45001e137c0028cdb000232bc07e81450072104409887811d82468c79d8c70807315b489e40238046003c26f8001195e001466d803f0ab200e201fc00f09be00b41fc80f702d2022c0028cdb000232bc07e8145006a00fc027820f026500fe208800519b600046578d97111613c46c740399b2e1344821402d801e137c0008caf000a336c6889043005a00e462291cb0866365c2688d8a8073001466d800105e232ba016c00f09be001466d8001195e03f40a281310efe1e4c68883f9005a483c622402d8ada1752011c00f09be001466d8001195e03f40a280230d8a378c7af8f212396168430e8c45089e31c4275813080472d7c1fc853902d205ac688914116664a848e58c4501b635b40028cdb000232bc07e8e8717e63c0404b87930efe438c174890e801f0fe40008caf000a336c95d8d1100ee01c40d08d890a7e365c00784d10a5e1c446c586f51ada02a45c8400f800a336c0008caf01fa0514005c09d023d000600080e1000a336c082800100163644011800f056600040058d9101ee008c0b0800519b6365488b8d8f0b3e0fb48f0845f10d212ac32081e4801f003c6ca80010016364401182b2801f1e040078c710f1a00b48408c44805b001466d810502e5003e0028cdb020a00040058d910126003c02e80d301ae31146aa802d1b1610cc7fd402d801636440008161030a36643c387c50f02001466d802d1a7e00e46c783ed027635b41748ad48073171411b402d8002002c6c880f702c2001466d8045157208441f68d8f072a08dc3a285c3038e07c4134825f209a478a007c093000a336c0a587850ede1e0408280010016364407b8161008a43b4126800f1aaa06146cc910b1a52085c04583f307da362c6c78039072a08dc44c87450b8634fc0e381f0801f001466d814b0ede00040058d9101ee05840228ad11a7e043c6cc83e9041643bc63e8d8b0b923112005c023009633e400580d1000203d400180e918e203bc6228033001e36541f2803f089e020c2298d8f079600b4040807321da2b4412681ef1a7d01ce000800b01de3114011804b19f2034407a800301d231c4019800f1b2a0f9401f844f08a6363c7b48d8b0ad21dac7609166807f001466d8105201a1db43c191d9222e082c0fe8d8f0043366470d8d3e801f000400580830046084a005c00519b6012c67c810500460004005800f0b463ffc05781810a5e257c16883fd0dea25c41878d99133635b48af8197101d003e6cb800f18e203640258cf90126002c0118001000a336c2ce88291b160084622914320420a32010c00b0002167460e8c0b0d9a1642007c00b000205840ca859d0389002e000802101ba36541f2800519b60114007814b007e3114837877f0ed215f440980df009633e40488021020a008c00080bd232601b40058d8e807f003c00080211b2a0f940028cdb0296012c67c8105004601140588d8b00724204638809301b21b5447f87490eaa363c3c28769102601b405e800b801600fc6cc847d0a2217ba005c00102c2001466d83f112361a9410a821f001635b2007c0211b2a012c67c800102c2001466d81f900e631140588d8b001e366448d8d8f0daa03766388195221d003e106800f1ad901ce0fc800102c201cc20884171b1627bc054816d059e17646cc40738042008c000803f03f200040028cdb1b2a052c0258cf9020a05842c081c5032e06546c48c7101ba35b437c82e71b3219f448d807281bb00041c2800304ae110201fc33f0036443a010c0211b2a0f9462280df1b2e10642398583009633e48b287670ffa121c227800519b61d8c3c181050046445c6c78f691b1611142658a3e804311cc2c1804b00460004010898720ee043465d4023800247dc67c80231b16041c6ca83e1000a336c0a584df000203ec2c085991b2e132c28e803f1016311476080dc81f703ec6c784ff00020584975812c81f7001466d8cf9020a008c6c581071b2a0f8426f839501f6132c8008d9700da20243c087850fb21fa447883ab0002) (ReplayFast.packedGroup 6 0x323418c8385195a0df40e8833705aa324c15a89fc804b0df4658402386fa32c46458385078100863a6802119320ba4644402185ce0b9464240098f920022005c141001500467c4809a801f0504000400d8e462bec92d400b87060002004cd410f9233741748d6e800f1bac0ed870e800b025420440018002000c03b8d10800700040018c7101b2034c06b8d91188a35542cf80051b2e001c1c3862111c21cd418d8e7e800f1a0c13c400589261a0c1384003a102000462280df1b220654232859f1cfe1a72000c0111ada00240038d95001e142c0058f1d001a31c40028cdb000232bc07e8385000600840c5819700da33e46c487850126095c93d40218012001c0058f1d002235b42c0838500063654007850b001a31c40028cdb000232bc07e829b06f631146c4808f04ae265c03640118002001c007927100123654285800b1b220f940028cdb195e03f40a28035008a0bd4054802a801f001466d8001195e03f40a2811f000e36540028cdb001e13846c784df001636441f28001195e051401a80450ef23a4c0108d6d075e07fc104820d1a5234fc6aa8d990396174440280110b5e38a412f862c8043001466d8045000232bc01a8145000e36540058d9107ca1de4749800f09c2363c26f80091e3a0e14001820b03fa0082005c0090b02001466d8001195e03f40a280250046002c6884023801216040118025006e363c1f680071b2a001466d8001195e03f40a2804501ee21a42558411005a137c2878f69079647842338d8b0726197c17087430752022c3e981670efa35b4090820d055e3c043928d98805b00242c0802c806f00242c080071b2a001466d84e1005b003c012c0071b2a00046579271099a365c217806a8047003463880071b2a001466d8001195e113c011845f03aa363a011c009000e36540008caf000a008c66d400d8012001c6ca8001195e001466d800d0047143c28a9042801b002400380231b1e00ec6c88f1d0b06065429f80e9000e36540028cdb09c200046578145006a011467c8037089e42046228039007a02241fb800d1b320324012802d0e921f8c0f78059078900b601680a8807b00e400480071b2a0004657800519b600fc07e8145006a011404890dd007a0e4c0da403781d2001c6ca800519b613840008caf25123fe480f8027011a311401b800d007a00fe0fc80a902ce022a01ec03523b24612006c24d000a336c0008caf01fa051401a804507ee36640068d55070a09ac13380a90e82362201dc0071b2a001466d84e10b02000407684650076065480f813d188a0fcc1fd927100a900ee2c080071b2a0004657800519b634442c28d97208649c42178916804700242c080071b2a0004657800519b611bc011803b1a223c742c280ed07da12ac6cb842f24e2410a01dc00908de16040749189032a22ac944846b188a3fe467c809f00760fb409e403b8012001c6c88583007219ac316843b22d900e6003800519b6000465781451b1649c420b82c4804711bc2c080071b2a001466d8001195e03f40a284df0a1643cc6c5811f0ef21d943ee80231b223c748c48195251231140469166804703b41f6918b09560e4c208807c801300240008007001e365465784cd014d003e0028cdb0002410c6574009800e36540028cdb000232bc07e8145008a137c2708d8f0012047c3bc800f224243bc03c8d90801f001466d8001195e03f40a28009023e1df440880071b2a13846c780690a46003c68880231fe900b610583851aa9008e17d8d6d070a00b2007c009000a336c000914d195d00260038d95000a336c2708d8f09be0004938850d0012030453e4009800e36540008caf099a0cfc6cb4007800a336c0008caf01fa05146078c0d000e16040078d110092008c87a81b10f261e543bf8775108e438c00484df096e1b0c14e82f7106e35b43d991750582081c6cc402d800607f410582031a7e366401e8d288047001c0078d11009216040028cdb000232bc0a28035008a4324011859b1b21008e003800f1a2201242c0800519b60004657814507b20f9c6c78d9903621e4c3bf884721c6137c028400f837e001e003800f1b22001466d8001195e03f40a2803b0072008c0b488d503164aa46388c4506e600b201cc007001e36440008caf19f200e468880e3103500e6003800f1b2233e40028cdb000232bc07e8145023e3fd43b987690f1601c40ca819718e23624049803906aa23aa01dc0230076062c02b403b800a336c0008caf01fa0514003811f0ee61da40118169049a003c6c88cf9007231c40748f0e807303648764023800e003c6c8800519b6000465780fd028a3444071800a800f003c6c88509000a336c0008caf004602241ea83f507de0ff46c58d8f09a2132426a803b108e438c26f84e30a5e00e400381ad000a336c6078c0d1cfe006c0cb858d1b124a9c40c4007801e34446cc8d8f1b1636440028cdb000232bc0a28035008a00fc69f899b1a52081c0038412807f00d40228201160100ee6cc8d91000a336c0008caf028a00d43c2877f0f2600e444b834f041635b46aa83852416344201cc0df01b2046c6224023801e36440028cdb000232bc07e8145004605a4156853909be1bd409887870f0a1f1401d8d6d00720c1469f80e700060824184403b800a336c0008caf028a00d4022813b0e12000c6cc80e507ce))) (q (q (ReplayFast.packedGroup 6 0x1b600c8bb680d7006458c406980321562017c1350552078c19d840d081e0aac017401581da00540ec40658e3237347ca875a80c318c438f88630e9e2184416847d022e21245d5858f04160fa42898e8280bb0a8c4b2405b842e445402f824b13c21a1c21981cc80b340f414c91c11fe5010e0a68042803347a479780590032073c2a940198d963cbc79e841100b21ce400c806300ba16ac351803904fe016c030863f10da2e8452a406180b21ce413f801900c61044369805b250618fc2a3842514c501760388575003201640318739039e19d432c8ba1128221bc51692ad13a1016e52b894114c901663798f2f047d006601c81cf00b22a2c00c805a80b3073c02c8a37097e01c202cc1cf00b2016e8f48a4880b3073c4ed81cf14b20c5c3798a93155a283443e828680af2f94038405599620aec696405190be21b47bf404f8ffe1f846e6885f1efd013632084468097059409783fd07ea3ffc367929480931f441a34041856e005a01fc0610b5100761ab82a10dbe200200bc039002e283c1218017141e3cbc01e92c11421005e00b82b11409005e00b803d1422280400e8063007e3c9a00eca010082280c01e8a110e3a1afc00e89ff05fa4afa00ec03d142200745068ba10a1a21b440388030e1637148138a08808306645058063140600f450886bf0a962f9c419403f90d61d2c8498a02807b15dc03840398aea01c200bc639138d003e1a8800e8017033c331885c80130c3c00280090722004448c81b7031e0934005837111ba0a8c0b083391e362102005c009061e0044002819707210026187800902e20014187824d069200243498713001615d400280090d26073c0c786cf061e0cf41a480850e261c343748017071e00e434d83530da23c4c51d8a95144e277c5448a5d0e3608a42c98639096900e6002830f002e0e3c1a480090d9e1c343748085067a063c0e791570cc60d4c01c85fd02f2100c51540398096112200bc30f000a0024349871308e20132005c005031e0dc41c781bd2571002603885f50bc202141a4833d061e00140c781cf03460e3c1a9800b0012284c5128867139100260c785e10bea002c004865b0b26393c4398932801728ec5138017151100260fb8a3a800b127c14981cf007a0024002800b06e20d44008400b800a00240e78351001500160048071052a0d7c002853f0552077c020402181fa254a00fc6ad064d0026004800500060a5c14a803d007e2cb2004c03d001200e40018297052a00fc03f4009800a000c14b8295007a00fc0e7800900921564320802110f202dc0b2801f0ba645ec22640218012001401c8003052e0a5401e803f039e01242ac803106ea0cf485386cf052617fc550805b0e1a1ac416d8b0903ea1564157828103ba304c8f781770482050c0af811903120234010804f144e0a4454489031475013e30b851b19f500860108a27144a185c025c2bf1425012601e804880230e24001838a801300e401e8003052e0a5401f800b00120044024c5ff0e2500d647b8c6a801700f4001838b06be002a002c297052a0124001803d007e00e4002801190523ba2002c005000600f41c58285007a001400580098bfe0da2002c049000a057c09783f51dd100160028375067a0a5c14a8003007a00fc01c8293039e01c400d80111de20a444b68009144e28944e486db0a6500460258375052a00f414981cf0646074415281d31c960d42002c01100960dd414b8049000600f414981cf0c8248bc01a815f000a013c0388541203a08cc0bd926506a208d43418426809f06ac03840058c8203340508683000900461ba8003052e00f4195922700221a0402d8dea806b190414a812f006a0fd491285d28097012414a803d02ca044401a805b0916440c2a24049800600f4389868911620a5c14a803f007201ea01fc15b00c214b4389403d852e01d4304803d0c4a122c189837906fe00fc8698333066e1ab435886b3022a076478a8064807f0c3c1bf800a807b0c4c1bf8039052a073c0018187024a07042ac80b480730a5c14a81e90dd63c5a005c1cf001d000e1c18e05007a00fc01c83830006002c024804a80730e1401c816111b9012e00589fa80930d144e4403f8016289201ec3830006002c01b403b956a2ac41a18a9880731b3c1c1837d1f5a3e1415185cf044e24f201bca13144a0d0c4e44023942627ec1a08a248017008c0b09039070606fc07a802302c2071443d80370072002a01bc6cf007203d40df802302c207141c1838506fa0c6c093905f211600dc153802b0ab213741da8ab880730e0c70240379b46250c6be4035830a0494389402b90aa2482011c07106fa0e14011802b03222152015c0230706000c1be81d100720ccc01b8035052225a4015403580e20e0c001837d03a200e41998037070a008c1a682930e56050401a92df06ae00b201cc385070601c4011834d03a20844001837d03a60c8c1498e6313463aa4356872b028200d679089a10aea0a2a011c0710316008c1c18003070a0df46b8807119f623cc3b9878b006a337c0ca828d18e500de108838506fa3aa43798ac3028100d61c2837d1ae20e0c00182b7029e063463980930a3500960ab8b0e8047008c012838505ca32b2011c023193500b635b81cf0aad008e1be8cb107060e141a690d5004500ae1aa8a3a80470e0c00180230206) (ReplayFast.packedGroup 6 0x126405d865d08a21eaa024c37504ca00b41af83790cee078401480090002237c1a98005009228341a2809c80930a044c8804905f201761a280a080932a8c315865b009100b61ba826506f219dc0f080290002237c1a98281005a008c36f82910cb63fc4024c2251c8d00a61ba800111be0de4024831700ba084413288e3064601ec0148079000a01d4477805f19262bfc043806c80f302ac506406f81aa01bc0158c6080bb34840048049062e237c4e482e9198e01e4024831706ea00041bc83631f72009616a8024809300241ba800111be0de40248d2113920ba4663805d06ba0d8c7dc82d519260adc573405d93920ba46638001010a0d7c02e8fb919260adc54b408593920ba46638079834e0dc2024c37904220dd413288e303c200240a9800111be0d4c4e48323005201246498075050a49ac5734075800a1f3c0944049856e01245708af501fa040473c86df1d9d01060208c9280e7179c5c9406f9a0a036c61b406d98c24a4c61b400d86ea0032035ccf118c20cc4649400d91be25c4006400980e2068403883790012069c66a400986f233dc038835f000634340a381a918d603540d787930efe002448f402b84d641ca00ec21700bd003600e8091001a000200ecc1503660a9c1bc8d9e800f01ac015801d000e0a4c002803d05220d6432d8bfd0e7a02da035c091005700740038293000a0cf402b92e9002e01c4148865b143a1cec436886b10061d2c066809f0ae2024c28886bd012d00760038005007a006e9748071014a15c453b4007807a007403b803d00e20074003806b00da01bc00d802b0ae22f5a015c33d0d723bdc430882d007a00ac140824880df00f4549401b89be01c400d803d000e0074052406d80e215e4003801d007a039c53b401d800e01c400e857100fa15d454586b9067a29c44ec89930c7224aa00ec007007a01c4140833d0c9a018c2b88039086202bc1a480170e7601bc435847d0e962bcc069400780e2001c00e864d067a01b43188073002e1b048678571065d01ce1a48085007101b61408063012e39ec437882d015e045c069401d800e0dfc19e807d003a0d2400b89d914421b0431c86df219e194c2e58a82803b01f41ba8003067a018c51a803914420d5c0ed89010039001e03886bb00e20dfc2e5800680d700f45474007807a2a3c01e8007005718c431a806a800f0a040368117007a0dfc1ba86c7000e15d4583867b0cf2032c2f08605248e1c4c2988e0d16e2057c015406d807a20ec41c8807018e01cc01e837f0d8e001c03a86e100f237dc1de857500d9031e3a5803d067a02a437740b3887e02ca017c17d005d03160aa81b102161e6205ac6d30e3212dc7df921305c6210a02ac0550001004618783490021029e07181af0f2a3b04047849908ee468a04cc1ff17a101ee01680c5004500e60bc8009833200f401c80e7007202d4004809100f6267406e407b807a02dc01cc0b50012018c01c80c700fa02bc04b803d00ee024403e8bb510d637741ab90b1054221b438d807b01063ecc25b808880f72ed443787ad105a0394148886d100e1eec32686dd00f6029c37a824f03c2096c179809902920c243e180e90bc21c041dc8df7011103a6261849d05121212072c2830842490441e81170bc2020c0f0844b0101031e01c80b5001200f404880dd0686031c2ee40dd8686177442c8dcd1d0a2ed451040398012037403e803d00ee018c5da886d100e1a5c044850b1bee0ee401c80810e163db404140dd812202d41a186bf01ba2c7450c40dd807a29aa05ac00900c600f404d89d913be221c4e8400981ca03744ed800901690376072803d012203a401e809101b2288c58e8a92816b1304148400981ca00f4048809b1392276c06e8009016903a606c800c81cb00f404886f5016e091c006863901ca039e052806281cb1ae436b80c5127600e450b404f8a961afc02784d881c31a647d440df8a96274206ec0630b26393c4328873202e39e453540d981b213040c78077012e1b7c04882910012005c05a884a81b3063c0cc80630122130414886370012005c46286130a9621ac5358e791431031e063885e815b0664031409180e202442b08062812301c40dd80910b0228b405686bf25ce03640bc8113096e142c40b804f1da6014451a84d708e6201c1d28df7077203745148641080e111c4e590811f92088c42c84d31455037651680d902f24b9c04886bf0b0202b440b8bbb25c1036696f8a2d01224b9c06c8a3711b2070c35f89cb016a18e449d92e481b3024451686bf0b0202b42b6825081af15c404940d38aea0202067c3c3152503366ed901713a103260048f52818f289c1508a6b00ee1ed40639253151217cc90b86c703ae1c3417a88fd0df6005a063c0770dd22a2451382a124a503060028363018e14f42fa8856814b01dc0528a9280330e7c2b88668801f0064007400d8032003201bc019006d008e00c80228077006401d40bd8032112205bc0190e4502d600c81408163006416640af80320c82056c019180502ae00c8af68153006492e40a78032230a050c0191569027e00c8a90813b006456e409b8032277204bc0191449024e00c8a748123006451c4089803229a2041c019150d020600c8a5a80ff0064525407d80322a3203dc019118d01e600c8bce80ef006454a407580322f6a039c01917d1)) (q (ReplayFast.packedGroup 6 0xa447d68e55002e116452c89cf1bb6217c50b88030e09002e435874b056200e4001899d001600444e4400b90d61d2c1588039001600466ed800f97ca005a005c199001a21ac3a5886d1006201c001800b13a2276c07080b4800700340cc82b100721c5c0028003002e0cbc008800f10d61d2c6ed800b13a227240708516801f00141588039001a00447328e9f1e4e196c148802514aa003c0034011800a0ac401c8003002e1b04006832f1436274c31c834512760d6c52880250521003601e800500360044002802700e2001e000800d000e05f41af833706761ab4358801f06220c4c1c08019002a06aa00dc19900350016158803900e20d7c0028547005d0016158803917ca005c002819900c60ac413e8bb510d61d2c2b28575005a0202002c19900c60ac401c803d00ee232c4678a7700e202940028575002e02a40148a5c805b17dc044402b804e02da014c6c100c1000e0648002804f036400140258182000a00ac01500050006000800280130024001402384ee000a010c4890005001e0038002803b00c400140139252000a008c5ff0005003e2fa8002801b1a4c001400b80c6037c04d40098002079a003c001242900161af80108007299401e807d015a152c35f8a8f000612dc285811d0dba013c40b80511da6201c07184e701fa0014743829d00850016028871700ca211442c80e080070ac45384001807a00140018199000e000403482b103d900060028009007a066400382930522000c005838b0442000417a8163061a02c400b800f0cb6287439d90d310da37fc4018055019e25a44988a1880170ac40cc800700e2002401c8175004e101479483b30099002603881a70012002c0068ccd03fe011c0018cc5003a30ac06d80330052190c0d786f70f2a1e5c76080710352315c0478499234611d42088ce7239233b424783e319ca47ec670400d805240fc006400b8052003481f8009002607fc1068067001600a400e800d1a9e30ec8e48d49004231945f9808f0f2a3b048b385b31a890086004801303fe00a41068d4f001a085c07582990d0a1a048744013801600a400e80030012190c006821706ea000400987cf12ce0a644c580d101f2008c5f987970f8200841804023808a190c174903f187635246328033014e2afc5678d450b66353a009c00b008a00a400e80030012190c006821706ea000414b801305d240fc61d803301b62fcc37b879507aa1dd404588d3193605946a683e507d235248e48d4e8027002c00e80030012190c009860f1bce0dd40008021855e008402e89c880430d7c0114013801a00241ba8001033a004c18082af1bfe41ec01140138f7a1f043bf8797002638dc616400b8052007400180090c86003410b837500020de4012802101d6067414c8cef020a00ac31e800b06be02fc01181090f0d0086001800d001200840ff903f1a0d00860018c330066183c0168d1918ba023c022800d00120dd40008021192200d468f803b07be00da01dc0330ea63b048b380378b66345201ac0031a3230cc62e808f0c1e00cc006800906f217841f3858b1c8244343b187b1055e468c8b3804b1bfe104468a896711cd00b6022800d042e00241ba800106f2000c07c91c90532347c10680211922012c68d87b107d23902014c01d00060024006837500020de4126835d06c60994135802d0052009401d40298c8600a401a803a805b190c6628c571856023c05d4029807602ec174808f1875007600180090c860de4016801d049a09b4130826504d600dc01a8029007e0ba45b291cd19e500fe02980030c86333467381ff01aa06bc05d8799011a46640598ce08053190c350808d01750076016800d00120dd40008379003a00a4020903f006a012406a800300ae0ba46a48bf30f2a1dd44698c9b009600fc6a6858900c5015e02980030c8633340ff80570146012c64591cd056e3a34660405799ce42ec31e867303722afc3cb8ce10fce16cc676868b07ce198c2f582df0d3d0106006801d005200b400483750002010462b80d5009242ec2838ccd03fe015c5e882af056e37fc49f8c8a80af000c051804b1916473415b8b810ef50106006802d0012473400e8049130a2424020804300963232020c985121233f400e8673000601041578cff0bae13b420880c48093472402d4041930a42ec484850719e6175c04c402d80060024321800d06f233140128037003a00a40168c5d239a33bc0828009017e1e140068379000600ac8ae87b10b66472468a88ff1a3100de1ba800106ba00da016c003001a00241ba8001003a012c64880fd12a600ae10681ff1a3e341c2f88506805303c410b802b00b202541af90aa804b18645b7400d801a002400180251a0a0dd400082b5002d009600483750002009415a800d002d0096014800906ea000446f837906a6000c140802d121a3484020829306ba0d8c135806f18c2012402f8cc702b20092020c041034e01041af802d1a4200241ba8001198e0ba401b4041805a3484004802906ea000446f837100ae010466382e901420d14554404180ae00241ba80011f72010202fc0b90092331c7dc8e9d00d50126023815305d202845598ab711ae2bc431c86d300e63a52016c02917ea2fdc004815306ea00041a9828103c208441328323005a41ec0ce8c610092017c14c8c3701f2023c122823b1a62) (ReplayFast.packedGroup 3 0x71007a000c002802b033215d400280030002027c01e8077012e1b7c1af80810cb2002c72c89690042030c00480068017000c01e807700c6020432c80050002027c1af886f0f8e208c2b8800b002600741dc8b1b00fd002e0018083010200f40028093017a008c14840018006035c001809700c61444000886d10061af40074001800a0004001803d00ee2e8473280810cb63954148400380e20ac401c800b13a6000c1a2800e80070ac4001800b13a618e453986b9001a1a5449d827a80170ac401c80050002000c006819900c6002c7328f270cb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28845 : (runProg 6 (evenMask 217) (s28845,get4 s28845 0) p28845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h86 h91 h96 h106 h109 h111 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z4788 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z6457,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u114 Z2704 114)⟩,⟨⟨(R u68 Z169 68),(R (R (R Z3974 u14 14) u15 15) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z4888 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2041,(R (R Z7036 u64 64) u128 128),Z2041,Z2041⟩,Z2892⟩,⟨⟨(R u1 Z395 1),Z4190,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1415 u32 32),(R Z5137 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2233 111),(R (R Z7394 u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3086⟩,⟨⟨(R u109 Z645 109),(R Z4579 u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1644 96),(R Z5493 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z7734,Z2454,Z2454⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,Z6725,Z1947,Z1947⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4004 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R (R Z4919 u15 15) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,(R (R Z7117 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z2922 57)⟩,⟨⟨Z464,Z4258,Z464,Z464⟩,⟨Z1471,Z5203,Z1471,Z1471⟩,⟨Z2267,(R (R Z7500 u64 64) u128 128),Z2267,Z2267⟩,(R Z3180 u64 64)⟩,⟨⟨(R u111 Z747 111),Z4722,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u65 Z1700 65),Z5691,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R (R Z7790 u64 64) u128 128),Z2491,Z2491⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z4840 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1970,Z6833,Z1970,Z1970⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z306 u15 15),(R (R Z4040 u14 14) u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1310,(R Z5003 u15 15),Z1310,Z1310⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z545 u91 91),(R Z4334 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1507,(R (R Z5317 u91 91) u106 106),Z1507,Z1507⟩,⟨(R u111 (R u109 Z2334 109) 111),Z7601,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4749 u14 14) u15 15) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1788,(R Z5773 u106 106),Z1788,Z1788⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z7845 u64 64) u128 128),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3877,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1157,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1157,Z1157⟩,⟨Z2010,(R (R Z6958 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4084 u15 15) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1343,(R Z5057 u86 86),Z1343,Z1343⟩,⟨Z2198,(R (R Z7271 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z583 68),(R Z4474 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1583 96),Z5408,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2431 109) 111),(R (R Z7681 u64 64) u128 128),(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,Z3373⟩,⟨⟨Z917,(R (R Z4768 u14 14) u78 78),Z917,Z917⟩,⟨(R u4 Z1833 4),Z5848,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2666,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z4794 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R (R Z6491 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2709⟩,⟨⟨(R u68 Z173 68),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1198,(R (R Z4897 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2053,Z7044,Z2053,Z2053⟩,Z2904⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),(R (R Z5155 u86 86) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,Z7428,Z2242,Z2242⟩,Z3098⟩,⟨⟨Z734,Z4596,Z734,Z734⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5544 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2472,(R (R Z7740 u64 64) u128 128),Z2472,Z2472⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z4814 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R (R Z6747 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2745 117)⟩,⟨⟨Z238,(R (R (R Z4012 u14 14) u78 78) u106 106),Z238,Z238⟩,⟨(R u121 Z1279 121),(R (R Z4937 u15 15) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,Z7123,Z2077,Z2077⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z490 u106 106),Z4288,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z5247,Z1476,Z1476⟩,⟨Z2278,(R (R Z7530 u64 64) u128 128),Z2278,Z2278⟩,(R Z3184 u64 64)⟩,⟨⟨(R u111 Z751 111),(R (R (R Z4734 u14 14) u15 15) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1734,Z5704,Z1734,Z1734⟩,⟨(R Z2506 u128 128),Z7806,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R (R Z4846 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1974,(R (R Z6868 u64 64) u128 128),Z1974,Z1974⟩,Z2806⟩,⟨⟨Z328,(R (R Z4044 u14 14) u78 78),Z328,Z328⟩,⟨Z1319,(R (R Z5018 u15 15) u106 106),Z1319,Z1319⟩,⟨Z2145,Z7217,Z2145,Z2145⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z554 4),(R Z4358 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1527 96),Z5339,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2359,(R (R Z7622 u64 64) u128 128),Z2359,Z2359⟩,Z3323⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5784 u106 106),Z1808,Z1808⟩,Z2635,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1162,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1162,Z1162⟩,⟨Z2016,(R (R Z6981 u64 64) u128 128),Z2016,Z2016⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z365 68),(R Z4117 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,(R Z5076 u86 86),Z1349,Z1349⟩,⟨(R Z2214 u47 47),(R (R Z7286 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z590 68),Z4526,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1593,(R Z5443 u91 91),Z1593,Z1593⟩,⟨(R u111 Z2436 111),Z7689,(R u111 Z2436 111),(R u111 Z2436 111)⟩,Z3382⟩,⟨⟨Z942,(R (R Z4773 u14 14) u78 78),Z942,Z942⟩,⟨(R u4 Z1838 4),Z5868,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2684,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z4798 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6581,Z1924,Z1924⟩,(R u53 Z2722 53)⟩,⟨⟨(R u1 Z180 1),(R (R Z3988 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R (R Z4901 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2058,(R (R Z7081 u64 64) u128 128),Z2058,Z2058⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z427 65),Z4220,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),(R Z5174 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,(R (R Z7452 u64 64) u128 128),Z2248,Z2248⟩,Z3102⟩,⟨⟨(R u111 Z738 111),Z4658,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5658,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7758 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R u117 Z1067 117),(R (R Z4819 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,Z6787,Z1962,Z1962⟩,(R u53 Z2755 53)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4022 u14 14) u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1291,(R (R Z4952 u15 15) u91 91),Z1291,Z1291⟩,⟨Z2081,(R (R Z7144 u64 64) u128 128),Z2081,Z2081⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z515 u15 15),Z4303,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1487,Z5256,Z1487,Z1487⟩,⟨(R Z2290 u106 106),(R (R Z7556 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4739 u14 14) u15 15) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1739,Z5737,Z1739,Z1739⟩,⟨(R u114 Z2601 114),Z7821,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z4850 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1981,Z6895,Z1981,Z1981⟩,(R u53 Z2810 53)⟩,⟨⟨Z334,(R (R Z4048 u14 14) u78 78),Z334,Z334⟩,⟨Z1330,(R Z5027 u15 15),Z1330,Z1330⟩,⟨Z2154,Z7238,Z2154,Z2154⟩,Z2999⟩,⟨⟨(R u4 Z561 4),Z4378,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5378 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u109 Z2376 109),(R (R Z7642 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3341⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5797,Z1816,Z1816⟩,Z2649,Z3601⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1167,(R (R Z4872 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2026,(R (R Z7000 u64 64) u128 128),Z2026,Z2026⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z372 68),(R Z4142 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,(R Z5083 u86 86),Z1363,Z1363⟩,⟨(R u111 Z2220 111),(R (R Z7319 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4546,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1605 u91 91),(R Z5463 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 (R u109 Z2440 109) 111),(R (R Z7704 u64 64) u128 128),(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,Z3390⟩,⟨⟨Z966,(R (R Z4779 u14 14) u78 78),Z966,Z966⟩,⟨(R u68 Z1854 68),Z6273,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u114 Z2693 114),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,(R (R Z6685 u64 64) u128 128),Z1939,Z1939⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z207 65),(R (R Z3994 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1231 u86 86),(R (R (R Z4906 u15 15) u86 86) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2066,Z7098,Z2066,Z2066⟩,(R u57 Z2916 57)⟩,⟨⟨Z436,Z4238,Z436,Z436⟩,⟨Z1450,(R Z5192 u86 86),Z1450,Z1450⟩,⟨Z2255,(R (R Z7478 u64 64) u128 128),Z2255,Z2255⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z743,Z4672,Z743,Z743⟩,⟨(R u65 Z1689 65),(R Z5668 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2484 111),(R (R Z7768 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R Z4824 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1966,Z6812,Z1966,Z1966⟩,(R u53 Z2762 53)⟩,⟨⟨Z281,(R (R Z4034 u14 14) u78 78),Z281,Z281⟩,⟨Z1302,(R Z4967 u15 15),Z1302,Z1302⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z540 u91 91),(R Z4321 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1498 u125 125),Z5267,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2294 u106 106),(R (R Z7587 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3211⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4744 u14 14) u15 15) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,(R Z5758 u106 106),Z1765,Z1765⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7833,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3873,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1146,(R (R Z4856 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2000,(R (R Z6931 u64 64) u128 128),Z2000,Z2000⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4062 u15 15) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,(R Z5051 u15 15),Z1337,Z1337⟩,⟨Z2159,Z7253,Z2159,Z2159⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z574 68),Z4406,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,Z5388,Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),Z7661,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3355⟩,⟨⟨(R Z887 u50 50),(R (R (R Z4764 u14 14) u78 78) u86 86),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1825 4),Z5815,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2661 u113 113),Z3633⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3915 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R (R Z4884 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2033,(R (R Z7021 u64 64) u128 128),Z2033,Z2033⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4174 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1398,(R Z5114 u86 86),Z1398,Z1398⟩,⟨Z2225,(R (R Z7361 u64 64) u128 128),Z2225,Z2225⟩,Z3072⟩,⟨⟨Z639,(R Z4563 u106 106),Z639,Z639⟩,⟨(R u96 Z1637 96),(R Z5476 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 Z2445 111),Z7723,(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3417⟩,⟨⟨Z970,(R (R Z4783 u14 14) u78 78),Z970,Z970⟩,⟨(R u68 Z1862 68),Z6403,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2699,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6469,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u114 Z2705 114)⟩,⟨⟨(R u68 Z170 68),(R (R (R Z3975 u14 14) u15 15) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R (R Z4894 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2044,Z7038,Z2044,Z2044⟩,Z2895⟩,⟨⟨(R u1 Z396 1),(R Z4194 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1417 u32 32),(R Z5146 u86 86),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u111 Z2234 111),(R (R Z7397 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3088⟩,⟨⟨(R Z646 u78 78),(R Z4582 u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1646 96),Z5521,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2465,Z7735,Z2465,Z2465⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨Z1948,(R (R Z6730 u64 64) u128 128),Z1948,Z1948⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4005 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),(R Z4921 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z7118,Z2072,Z2072⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z466 u14 14),Z4266,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1472,(R Z5210 u91 91),Z1472,Z1472⟩,⟨Z2268,Z7506,Z2268,Z2268⟩,(R Z3181 u64 64)⟩,⟨⟨Z748,Z4726,Z748,Z748⟩,⟨(R Z1706 u113 113),Z5692,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2493,(R (R Z7793 u64 64) u128 128),Z2493,Z2493⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z4842 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1971,Z6844,Z1971,Z1971⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨Z315,(R (R Z4041 u14 14) u78 78),Z315,Z315⟩,⟨Z1311,(R Z5005 u15 15),Z1311,Z1311⟩,⟨Z2137,Z7191,Z2137,Z2137⟩,(R u57 Z2956 57)⟩,⟨⟨Z546,(R Z4344 u91 91),Z546,Z546⟩,⟨Z1509,Z5331,Z1509,Z1509⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z7604 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4750 u14 14) u15 15) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1789,(R Z5779 u106 106),Z1789,Z1789⟩,⟨Z2613,(R (R Z7851 u64 64) u128 128),Z2613,Z2613⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3878,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1158,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1158,Z1158⟩,⟨(R u111 Z2011 111),Z6965,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z352 4),(R Z4105 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1344,(R Z5066 u86 86),Z1344,Z1344⟩,⟨Z2209,Z7273,Z2209,Z2209⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z586 68),Z4494,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1587 96),Z5414,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u111 Z2432 111),(R (R Z7684 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3375⟩,⟨⟨Z935,(R (R (R Z4769 u14 14) u78 78) u91 91),Z935,Z935⟩,⟨(R u4 Z1834 4),Z5849,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2671,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z4795 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6501,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,Z2710⟩,⟨⟨(R u68 Z174 68),(R (R Z3982 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R (R Z4898 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,(R (R Z7052 u64 64) u128 128),Z2055,Z2055⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z421 65),Z4210,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1431 96),(R Z5158 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2243,(R (R Z7433 u64 64) u128 128),Z2243,Z2243⟩,(R Z3099 u128 128)⟩,⟨⟨(R u111 Z735 111),Z4610,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5568,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z4815 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R (R Z6763 u64 64) u128 128),Z1957,Z1957⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z249 u14 14),(R (R Z4013 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),(R Z4945 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z7124,Z2078,Z2078⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4294,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,(R Z5248 u106 106),Z1479,Z1479⟩,⟨Z2285,Z7533,Z2285,Z2285⟩,Z3203⟩,⟨⟨Z752,(R (R (R Z4735 u14 14) u15 15) u78 78),Z752,Z752⟩,⟨(R Z1735 u50 50),(R Z5715 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7807 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R Z4847 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1975,(R (R Z6873 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2807 53)⟩,⟨⟨Z329,(R (R Z4045 u14 14) u78 78),Z329,Z329⟩,⟨Z1322,(R (R Z5019 u15 15) u106 106),Z1322,Z1322⟩,⟨Z2147,Z7223,Z2147,Z2147⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u4 Z555 4),(R Z4362 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),(R Z5353 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2360,Z7623,Z2360,Z2360⟩,Z3331⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R Z5785 u106 106),Z1813,Z1813⟩,Z2639,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1163,Z1163⟩,⟨(R u111 Z2018 111),(R (R Z6991 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z366 68),(R Z4122 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1353,(R (R Z5078 u86 86) u106 106),Z1353,Z1353⟩,⟨(R Z2215 u47 47),(R (R Z7289 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z592 68),Z4528,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,(R Z5450 u91 91),Z1594,Z1594⟩,⟨(R u111 Z2437 111),Z7692,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3384⟩,⟨⟨Z950,(R (R (R Z4774 u14 14) u78 78) u106 106),Z950,Z950⟩,⟨(R u68 Z1848 68),Z6077,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2689 u50 50),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R (R Z6597 u64 64) u128 128),Z1931,Z1931⟩,(R u53 Z2725 53)⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1217 96),(R (R Z4902 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2059,(R (R Z7094 u64 64) u128 128),Z2059,Z2059⟩,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z428 65),Z4226,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),(R Z5177 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2249,(R (R Z7460 u64 64) u128 128),Z2249,Z2249⟩,(R Z3103 u128 128)⟩,⟨⟨Z739,Z4662,Z739,Z739⟩,⟨Z1659,Z5659,Z1659,Z1659⟩,⟨(R Z2480 u64 64),Z7759,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4821 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R (R Z6792 u64 64) u128 128),Z1963,Z1963⟩,(R u53 Z2756 53)⟩,⟨⟨(R Z277 u86 86),(R (R Z4024 u14 14) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1294,(R (R Z4962 u15 15) u91 91),Z1294,Z1294⟩,⟨Z2082,Z7146,Z2082,Z2082⟩,(R u121 Z2944 121)⟩,⟨⟨Z517,Z4306,Z517,Z517⟩,⟨(R Z1495 u125 125),Z5257,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2291 u106 106),(R (R Z7577 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z4740 u14 14) u15 15) u78 78),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u114 Z1744 114),Z5746,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2602 114),(R (R Z7822 u64 64) u128 128),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3861,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1134,(R (R Z4852 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1984,(R (R Z6900 u64 64) u128 128),Z1984,Z1984⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z335 4),(R Z4054 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1331,(R Z5040 u15 15),Z1331,Z1331⟩,⟨Z2155,Z7244,Z2155,Z2155⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z563 4),(R Z4382 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,(R Z5379 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2377 109),Z7644,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3351⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,Z2658,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1174,(R (R Z4873 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2030,(R (R Z7008 u64 64) u128 128),Z2030,Z2030⟩,Z2859⟩,⟨⟨(R u68 Z373 68),(R Z4146 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,(R Z5084 u86 86),Z1367,Z1367⟩,⟨(R u111 Z2221 111),(R (R Z7331 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3050 u91 91)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4554 u106 106),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u96 Z1633 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7707,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3412⟩,⟨⟨(R Z967 u91 91),(R (R Z4780 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z6345 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u114 Z2694 114),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R (R Z6697 u64 64) u128 128),Z1942,Z1942⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z208 65),(R (R Z3995 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R Z4909 u15 15) u86 86),Z1235,Z1235⟩,⟨Z2067,(R (R Z7106 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2917 57)⟩,⟨⟨Z440,Z4242,Z440,Z440⟩,⟨Z1459,Z5197,Z1459,Z1459⟩,⟨Z2256,(R (R Z7482 u64 64) u128 128),Z2256,Z2256⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u111 Z744 111),Z4694,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1692 65),(R Z5671 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2485 111),Z7777,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,(R (R Z4825 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1967,(R (R Z6817 u64 64) u128 128),Z1967,Z1967⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z302 u15 15),(R (R Z4036 u14 14) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1305,(R Z4991 u15 15),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z541,(R Z4326 u91 91),Z541,Z541⟩,⟨(R Z1499 u125 125),Z5294,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z7588,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4746 u14 14) u15 15) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1770,(R Z5759 u106 106),Z1770,Z1770⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7836 u64 64) u128 128),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1151,(R (R Z4857 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z2001 u47 47),Z6934,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4064 u15 15) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,(R Z5052 u15 15),Z1338,Z1338⟩,⟨Z2160,(R (R Z7256 u64 64) u128 128),Z2160,Z2160⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z577 68),Z4414,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,Z5398,Z1571,Z1571⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z7666 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3357⟩,⟨⟨(R Z888 u50 50),(R (R (R Z4765 u14 14) u78 78) u86 86),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u4 Z1827 4),Z5816,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2662 u113 113),Z3635⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3934 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,(R (R Z4885 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2035,(R (R Z7026 u64 64) u128 128),Z2035,Z2035⟩,(R Z2883 u64 64)⟩,⟨⟨Z387,(R Z4178 u86 86),Z387,Z387⟩,⟨Z1403,(R Z5131 u86 86),Z1403,Z1403⟩,⟨(R u111 Z2228 111),(R (R Z7369 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z640 109),(R Z4570 u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1638 96),(R Z5478 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2446 111),(R (R Z7726 u64 64) u128 128),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3418⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z6413,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2700,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R Z4790 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6471,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u114 Z2706 114)⟩,⟨⟨(R u68 Z171 68),(R (R (R Z3976 u14 14) u15 15) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1189,(R (R Z4895 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2047,Z7040,Z2047,Z2047⟩,Z2898⟩,⟨⟨(R u1 Z398 1),(R Z4196 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1418,(R (R Z5150 u86 86) u106 106),Z1418,Z1418⟩,⟨Z2235,(R (R Z7410 u64 64) u128 128),Z2235,Z2235⟩,Z3092⟩,⟨⟨Z732,(R Z4586 u106 106),Z732,Z732⟩,⟨(R u96 Z1649 96),Z5528,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2467,Z7737,Z2467,Z2467⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1950,Z6733,Z1950,Z1950⟩,(R u117 Z2741 117)⟩,⟨⟨Z225,(R (R Z4008 u14 14) u78 78),Z225,Z225⟩,⟨(R u121 Z1270 121),(R Z4925 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,Z7119,Z2073,Z2073⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z487 u78 78),(R Z4273 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,(R Z5215 u91 91),Z1473,Z1473⟩,⟨Z2274,(R (R Z7511 u64 64) u128 128),Z2274,Z2274⟩,(R Z3182 u64 64)⟩,⟨⟨(R u111 Z749 111),Z4730,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨Z2495,Z7797,Z2495,Z2495⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1096,(R (R Z4844 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1972,(R (R Z6847 u64 64) u128 128),Z1972,Z1972⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z321,(R (R Z4042 u14 14) u78 78),Z321,Z321⟩,⟨Z1315,(R (R Z5012 u15 15) u106 106),Z1315,Z1315⟩,⟨Z2140,(R (R Z7201 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z548 4),(R Z4350 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7611 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3319⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4751 u14 14) u78 78) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1790,(R Z5781 u106 106),Z1790,Z1790⟩,Z2623,Z3586⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1160,Z1160⟩,⟨(R u111 Z2012 111),(R (R Z6970 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z353 4),(R Z4106 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1346,(R (R Z5073 u86 86) u91 91),Z1346,Z1346⟩,⟨(R Z2210 u47 47),(R (R Z7277 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z587 68),Z4498,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1588 96),Z5417,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2433 111),(R (R Z7687 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3376⟩,⟨⟨Z938,(R (R Z4770 u14 14) u78 78),Z938,Z938⟩,⟨(R u4 Z1836 4),Z5851,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2675,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z4796 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6565 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z2717⟩,⟨⟨Z175,(R (R Z3984 u14 14) u78 78),Z175,Z175⟩,⟨(R Z1207 u32 32),(R (R Z4899 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,(R (R Z7067 u64 64) u128 128),Z2056,Z2056⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4213 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1432 96),(R Z5163 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2245,(R (R Z7443 u64 64) u128 128),Z2245,Z2245⟩,(R Z3100 u128 128)⟩,⟨⟨Z736,Z4611,Z736,Z736⟩,⟨(R (R u96 Z1656 96) u128 128),Z5571,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7750,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,(R (R Z6778 u64 64) u128 128),Z1959,Z1959⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z250 u14 14),(R (R Z4014 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1282 u91 91),(R Z4950 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2079,(R (R Z7127 u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4298,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1481,Z5249,Z1481,Z1481⟩,⟨Z2287,(R (R Z7538 u64 64) u128 128),Z2287,Z2287⟩,Z3204⟩,⟨⟨Z758,(R (R (R (R Z4736 u14 14) u15 15) u78 78) u91 91),Z758,Z758⟩,⟨(R Z1736 u50 50),Z5718,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2598 114),(R (R Z7811 u64 64) u128 128),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R Z4848 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1976,(R (R Z6880 u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2808 53)⟩,⟨⟨Z330,(R (R Z4046 u14 14) u78 78),Z330,Z330⟩,⟨Z1326,(R Z5025 u15 15),Z1326,Z1326⟩,⟨Z2149,(R (R Z7226 u64 64) u128 128),Z2149,Z2149⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z557 4),(R Z4366 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,Z5369,Z1533,Z1533⟩,⟨Z2362,(R (R Z7626 u64 64) u128 128),Z2362,Z2362⟩,Z3335⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5787 u106 106),Z1814,Z1814⟩,Z2645,Z3594⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3883,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1164,(R (R Z4869 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u111 Z2020 111),Z6992,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z367 68),(R Z4126 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1355,(R Z5079 u86 86),Z1355,Z1355⟩,⟨(R u111 Z2216 111),(R (R Z7292 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 Z3036 121)⟩,⟨⟨Z595,Z4538,Z595,Z595⟩,⟨Z1595,(R Z5453 u91 91),Z1595,Z1595⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z7696 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3385⟩,⟨⟨Z956,(R (R Z4775 u14 14) u78 78),Z956,Z956⟩,⟨(R u68 Z1851 68),(R (R Z6097 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2690 u50 50),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,(R (R Z6669 u64 64) u128 128),Z1935,Z1935⟩,(R u53 Z2726 53)⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z4903 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2060,Z7096,Z2060,Z2060⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z430 65),Z4228,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1444 u91 91),(R Z5185 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2253,(R (R Z7467 u64 64) u128 128),Z2253,Z2253⟩,(R Z3104 u128 128)⟩,⟨⟨(R u111 Z740 111),Z4663,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u1 Z1663 1),Z5661,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2481 111),(R (R Z7762 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),(R (R Z4822 u14 14) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1964,Z6800,Z1964,Z1964⟩,(R u53 Z2757 53)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4029 u14 14) u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1299,(R (R Z4964 u15 15) u91 91),Z1299,Z1299⟩,⟨Z2083,(R (R Z7151 u64 64) u128 128),Z2083,Z2083⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩,⟨⟨(R Z518 u15 15),Z4310,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1496 u125 125),Z5261,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2292 u106 106),Z7578,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u114 Z1750 114),Z5748,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2605 114),(R (R Z7826 u64 64) u128 128),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,(R (R Z4854 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1990,Z6907,Z1990,Z1990⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z339 4),(R Z4058 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,(R Z5041 u15 15),Z1335,Z1335⟩,⟨Z2156,(R (R Z7247 u64 64) u128 128),Z2156,Z2156⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z564 4),Z4386,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,(R Z5380 u106 106),Z1564,Z1564⟩,⟨(R u109 Z2382 109),(R (R Z7651 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3352⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4761 u14 14) u78 78) u86 86),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,Z2659,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3895 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,(R (R Z4874 u14 14) u78 78),Z1176,Z1176⟩,⟨Z2031,Z7010,Z2031,Z2031⟩,Z2878⟩,⟨⟨(R u68 Z377 68),(R (R Z4150 u86 86) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5087 u86 86),Z1394,Z1394⟩,⟨(R u111 Z2222 111),(R (R Z7342 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3052⟩,⟨⟨Z637,(R Z4555 u106 106),Z637,Z637⟩,⟨(R u96 Z1634 96),(R (R Z5468 u91 91) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z7708,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,Z3413⟩,⟨⟨(R Z968 u91 91),(R (R Z4781 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z6397 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2697,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1943,Z6716,Z1943,Z1943⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z3996 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,Z7108,Z2068,Z2068⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z461 u14 14),Z4250,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1469,(R Z5198 u106 106),Z1469,Z1469⟩,⟨Z2264,(R (R Z7485 u64 64) u128 128),Z2264,Z2264⟩,Z3158⟩,⟨⟨Z745,Z4698,Z745,Z745⟩,⟨(R u65 Z1694 65),Z5673,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2487 111),(R (R Z7786 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R Z4838 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1968,Z6823,Z1968,Z1968⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R Z303 u15 15),(R (R Z4037 u14 14) u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1307,(R Z4995 u15 15),Z1307,Z1307⟩,⟨(R u121 Z2125 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z543 u91 91),(R (R Z4329 u91 91) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7589,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u96 Z792 96),(R (R (R Z4747 u14 14) u15 15) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1782,(R Z5760 u106 106),Z1782,Z1782⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7839 u64 64) u128 128),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3875,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1155,(R (R Z4858 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2007,(R (R Z6945 u64 64) u128 128),Z2007,Z2007⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z346 4),(R Z4066 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,(R Z5054 u15 15),Z1339,Z1339⟩,⟨Z2161,Z7261,Z2161,Z2161⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z580 68),Z4418,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1581 96),Z5401,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z7672 u64 64) u128 128),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3359⟩,⟨⟨(R u114 Z899 114),(R (R (R Z4766 u14 14) u78 78) u86 86),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1828 4),Z5845,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2663 u113 113),Z3637⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3963,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,(R (R Z4886 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2038,(R (R Z7030 u64 64) u128 128),Z2038,Z2038⟩,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4182 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1404,(R Z5134 u86 86),Z1404,Z1404⟩,⟨Z2230,(R (R Z7387 u64 64) u128 128),Z2230,Z2230⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z641 109),(R Z4574 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1640 96),(R Z5489 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2447 111),(R (R Z7729 u64 64) u128 128),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3420⟩,⟨⟨(R u4 Z976 4),(R (R Z4785 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z6425,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2701,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z4792 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6489 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u114 Z2707 114)⟩,⟨⟨(R u68 Z172 68),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1195,(R (R Z4896 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2052,Z7042,Z2052,Z2052⟩,Z2901⟩,⟨⟨(R u65 Z415 65),Z4198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R (R Z5153 u86 86) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,(R (R Z7422 u64 64) u128 128),Z2239,Z2239⟩,Z3094⟩,⟨⟨Z733,Z4595,Z733,Z733⟩,⟨(R u96 Z1653 96),Z5531,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2469,Z7739,Z2469,Z2469⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1951,Z6742,Z1951,Z1951⟩,(R u117 Z2744 117)⟩,⟨⟨Z228,(R (R (R Z4010 u14 14) u78 78) u106 106),Z228,Z228⟩,⟨(R u121 Z1271 121),(R Z4930 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,Z7120,Z2076,Z2076⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4274 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1474,Z5228,Z1474,Z1474⟩,⟨Z2276,(R (R Z7521 u64 64) u128 128),Z2276,Z2276⟩,Z3183⟩,⟨⟨(R u111 Z750 111),(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1723,Z5703,Z1723,Z1723⟩,⟨Z2498,Z7801,Z2498,Z2498⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R (R Z4845 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1973,(R (R Z6862 u64 64) u128 128),Z1973,Z1973⟩,(R u117 Z2787 117)⟩,⟨⟨Z327,(R (R Z4043 u14 14) u78 78),Z327,Z327⟩,⟨Z1317,(R (R Z5014 u15 15) u106 106),Z1317,Z1317⟩,⟨Z2143,(R (R Z7214 u64 64) u128 128),Z2143,Z2143⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u4 Z551 4),(R Z4354 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5336,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2348,Z7613,Z2348,Z2348⟩,Z3321⟩,⟨⟨Z811,(R (R (R Z4752 u14 14) u78 78) u86 86),Z811,Z811⟩,⟨Z1799,(R Z5783 u106 106),Z1799,Z1799⟩,Z2634,Z3589⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1161,Z1161⟩,⟨(R u111 Z2014 111),Z6976,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z361 68),(R Z4114 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1347,(R Z5074 u86 86),Z1347,Z1347⟩,⟨(R Z2212 u47 47),(R (R Z7282 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z589 68),(R Z4514 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1589 96),(R Z5424 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2434 111),Z7688,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3380⟩,⟨⟨Z940,(R (R Z4772 u14 14) u78 78),Z940,Z940⟩,⟨(R u4 Z1837 4),Z5852,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2683,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z4797 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6567 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u1 Z176 1),(R (R Z3986 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z4900 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2057,Z7071,Z2057,Z2057⟩,Z2908⟩,⟨⟨(R u65 Z424 65),(R Z4214 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1433 96),(R Z5173 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2247,Z7449,Z2247,Z2247⟩,(R Z3101 u128 128)⟩,⟨⟨Z737,Z4656,Z737,Z737⟩,⟨(R (R u96 Z1657 96) u128 128),Z5586,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7753 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,Z6781,Z1961,Z1961⟩,Z2753⟩,⟨⟨Z251,(R (R Z4016 u14 14) u78 78),Z251,Z251⟩,⟨Z1288,(R Z4951 u15 15),Z1288,Z1288⟩,⟨Z2080,(R (R Z7136 u64 64) u128 128),Z2080,Z2080⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z514 u15 15),Z4302,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1485,Z5253,Z1485,Z1485⟩,⟨(R Z2289 u106 106),Z7540,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4737 u14 14) u15 15) u78 78),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1738 u50 50),Z5736,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 Z2599 114),(R (R Z7814 u64 64) u128 128),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1130,Z1130⟩,⟨Z1977,(R (R Z6883 u64 64) u128 128),Z1977,Z1977⟩,(R u53 Z2809 53)⟩,⟨⟨Z332,(R (R Z4047 u14 14) u78 78),Z332,Z332⟩,⟨Z1328,(R Z5026 u15 15),Z1328,Z1328⟩,⟨Z2151,(R (R Z7237 u64 64) u128 128),Z2151,Z2151⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u4 Z560 4),Z4374,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1539 96),(R Z5377 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2365,(R (R Z7632 u64 64) u128 128),Z2365,Z2365⟩,Z3337⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z5788 u106 106),Z1815,Z1815⟩,Z2648,Z3596⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1165,(R (R Z4871 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u111 Z2021 111),Z6997,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z371 68),(R Z4134 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,(R Z5081 u86 86),Z1358,Z1358⟩,⟨Z2219,(R (R Z7306 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z3037 121)⟩,⟨⟨Z599,Z4542,Z599,Z599⟩,⟨Z1599,(R Z5457 u91 91),Z1599,Z1599⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7701,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3386⟩,⟨⟨(R Z964 u91 91),(R (R Z4777 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2692 u50 50),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6673,Z1937,Z1937⟩,(R u53 Z2729 53)⟩,⟨⟨(R u65 Z206 65),(R (R Z3993 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R (R Z4905 u15 15) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2062,Z7097,Z2062,Z2062⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z431 65),Z4237,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5190 u86 86),Z1447,Z1447⟩,⟨Z2254,(R (R Z7473 u64 64) u128 128),Z2254,Z2254⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u111 Z741 111),Z4668,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u1 Z1666 1),Z5662,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2482 111),(R (R Z7765 u64 64) u128 128),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R Z4823 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1965,(R (R Z6805 u64 64) u128 128),Z1965,Z1965⟩,(R u53 Z2761 53)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4032 u14 14) u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1300,(R (R Z4965 u15 15) u91 91),Z1300,Z1300⟩,⟨(R u57 Z2086 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2946⟩,⟨⟨Z526,(R Z4314 u91 91),Z526,Z526⟩,⟨(R Z1497 u125 125),Z5266,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2293,Z7584,Z2293,Z2293⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4742 u14 14) u15 15) u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1760 u106 106),Z5752,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2606 114),(R (R Z7832 u64 64) u128 128),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3868,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1137,(R (R Z4855 u14 14) u78 78),Z1137,Z1137⟩,⟨(R Z1998 u47 47),(R (R Z6916 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4061 u15 15) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R Z5049 u15 15),Z1336,Z1336⟩,⟨Z2157,Z7248,Z2157,Z2157⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z566 4),Z4402,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,Z5386,Z1566,Z1566⟩,⟨Z2388,(R (R Z7659 u64 64) u128 128),Z2388,Z2388⟩,Z3353⟩,⟨⟨Z864,(R (R (R Z4763 u14 14) u78 78) u86 86),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5801,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2660 u113 113),Z3632⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3914 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R (R Z4875 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2032,(R (R Z7015 u64 64) u128 128),Z2032,Z2032⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z4164 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1396,(R Z5112 u86 86),Z1396,Z1396⟩,⟨Z2224,(R (R Z7352 u64 64) u128 128),Z2224,Z2224⟩,Z3066⟩,⟨⟨(R u109 Z638 109),(R Z4562 u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1635 96),(R Z5474 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),(R (R Z7722 u64 64) u128 128),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,Z3415⟩,⟨⟨(R Z969 u91 91),(R (R Z4782 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z6399 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2698,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z6719,Z1945,Z1945⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z213 65),(R (R Z4002 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R Z4914 u15 15) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,Z7112,Z2070,Z2070⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z462 u14 14),(R Z4254 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1470,Z5199,Z1470,Z1470⟩,⟨Z2266,(R (R Z7488 u64 64) u128 128),Z2266,Z2266⟩,(R Z3179 u64 64)⟩,⟨⟨(R u111 Z746 111),Z4706,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u65 Z1698 65),Z5679,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2489 111),Z7787,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1088,Z1088⟩,⟨Z1969,(R (R Z6828 u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2781 117)⟩,⟨⟨Z304,(R (R Z4038 u14 14) u78 78),Z304,Z304⟩,⟨Z1308,(R Z4998 u15 15),Z1308,Z1308⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z544 u91 91),(R (R Z4330 u91 91) u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1505,Z5297,Z1505,Z1505⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z7596 u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4748 u14 14) u15 15) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1787,(R Z5770 u106 106),Z1787,Z1787⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7842 u64 64) u128 128),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3876,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1156,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1156,Z1156⟩,⟨(R u111 Z2008 111),Z6953,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z4082 u15 15) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,(R Z5055 u15 15),Z1340,Z1340⟩,⟨Z2189,(R (R Z7264 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z581 68),(R Z4473 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1582 96),Z5402,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z7677 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3372⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4767 u14 14) u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),Z5846,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2665 u113 113),Z3639⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3973 u14 14) u15 15) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,(R (R Z4887 u14 14) u78 78),Z1181,Z1181⟩,⟨Z2040,(R (R Z7033 u64 64) u128 128),Z2040,Z2040⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4186 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1409,(R Z5136 u86 86),Z1409,Z1409⟩,⟨(R u111 Z2232 111),(R (R Z7391 u64 64) u128 128),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z644 109),(R Z4578 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1643 96),(R Z5490 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2452 111),Z7733,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3422⟩,⟨⟨(R u4 Z978 4),(R (R Z4787 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z6429,Z1871,Z1871⟩,(R u114 Z2703 114),Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28845 ok28845)
