import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s29279 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539303) (lf 8191183119025716002848) (lf 90117)) (node (lf 3959808043) (lf 17046683676) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472097464516) (lf 8265105211006091182126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 8117360102938608271372) (lf 7584210991) (lf 7584210991))) (node (node (lf 1646745) (lf 12214255621) (lf 1044931877553176624) (lf 1646745)) (node (lf 16174686383) (lf 1080987063388209180) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881943) (lf 9371873831031705026614) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 7305793436785970806798) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 95663149137925) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 126456320278586) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 9372081008709192351820) (lf 16980353229) (lf 16980353229)) (node (lf 8523817057) (lf 8191183112428646236180) (lf 8523817057) (lf 8523817057))) (node (node (lf 1318945) (lf 1035940073407561804) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 819749695819005996) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1044953867785887832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 6125039693076896153626) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335429) (lf 3375481) (lf 8117540257918819696672) (lf 1335429)) (node (lf 11879686315) (lf 918833285130780700) (lf 11879686315) (lf 11879686315)) (node (lf 122609439694991) (lf 7600878312461798129716) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 972854491232206860) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217805837) (lf 15436144742) (lf 8560280143281303289912) (lf 42334217805837)) (node (lf 12148170915) (lf 11543412780) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 9372062982216054931510) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 8191029990041315360788) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044238889312262) (lf 1144009971790233646) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9150418326558640242840) (lf 131955220676686) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967038159) (lf 1080990361923141716) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 999880487445594132) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 123151745449991) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8265069181109560524844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 7231790286609372577804) (lf 16712016103) (lf 16712016103)) (node (lf 3326265) (lf 6789194537325686030362) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1155205) (lf 3408255) (lf 792724799251415078) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 1116992771199516700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 8855355988668131672116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506990739632) (lf 7969660050658608447502) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 783705509597364358) (lf 783720902222528556) (lf 999907975236288582) (lf 783705509597364358)) (node (lf 12148170901) (lf 131953073193006) (lf 12148170901) (lf 12148170901)) (node (lf 1117015867454570696) (lf 1144016568389894202) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238713) (lf 720657309608706068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825475609) (lf 100061195714565) (lf 3825475609) (lf 3825475609)) (node (lf 1482925) (lf 126458870415456) (lf 1482925) (lf 1482925)) (node (lf 6510321697) (lf 8855473106447699329120) (lf 6510321697) (lf 6510321697)) (node (lf 3277079) (lf 7010483406417541988374) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 1117015861816655968) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 9371981911925203976236) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 6493947545257412608012) (lf 892971) (lf 892971)) (node (lf 3440973) (lf 891797393983979546) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598023) (lf 131948911755269) (lf 7305739412282139934768) (lf 598023)) (node (lf 8781505959783715651750) (lf 1035941170838618140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974708232082422267924) (lf 9298276004821570879540) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 6125039686479826386958) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 1080958477495304236) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 102266795671606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122060556288154) (lf 9371873843126332932172) (lf 122060556288154) (lf 122060556288154)) (node (lf 139104597410012) (lf 747678907372978196) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12550627475) (lf 102260219002885) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 783720898799976492) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 720657310883774484) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 8117396137233185439766) (lf 3162407) (lf 3162407))) (node (node (lf 7046766629) (lf 1144052852273938437) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 7896044228741662457902) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7969714092754625363980) (lf 8389501005) (lf 8389501005)) (node (lf 3424599) (lf 6494001599448057430048) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3506539) (lf 8117423164328507850784) (lf 155655)) (node (lf 11745452195) (lf 1008900880973791260) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097415308) (lf 9371909855430677545006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735119) (lf 828739302619283468) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812045835) (lf 12483354682) (lf 855785089639366712) (lf 1812045835)) (node (lf 16174686381) (lf 1135033558256893980) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 8265105215404137693238) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 8117459183229922230286) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1008901980485435397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 139650460008506) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 9371954909019137376334) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389533793) (lf 7969849205141493235732) (lf 8389533793) (lf 8389533793))) (node (node (lf 15100813465) (lf 1135019264605519877) (lf 15100813465) (lf 15100813465)) (node (lf 945866985711370435) (lf 8855256905078282829868) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805324288199) (lf 6493893502061884063756) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424565) (lf 7305631313796454940698) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3539321) (lf 7010510435711887654948) (lf 1597575)) (node (lf 97318390243469) (lf 1035926877187244060) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 8855256909476329340980) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584161873) (lf 8560262104693537964044) (lf 7584161873) (lf 7584161873))) (node (node (lf 112709673787531) (lf 16107233392) (lf 972881979022901310) (lf 112709673787531)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 7896125300132025040954) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372063017957162926262) (lf 6789095454835348815892) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 819738705199775878) (lf 98961684070405) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104751532957843482) (lf 14362001492) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621446862) (lf 1135043453861691476) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326217) (lf 8191345242015231868948) (lf 3326217) (lf 3326217))) (node (node (lf 10773096719422698307588) (lf 131948912214023) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 1080958476085788716) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 8117234002149041668108) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 8117360110635189665818) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3309953) (lf 7010591501604692099110) (lf 122887)) (node (lf 97318524510375) (lf 927843783054671900) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 1080962874132299828) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 6124994650483552600078) (lf 958515) (lf 958515))) (node (node (lf 927837190347636870) (lf 819749699241558060) (lf 8560262136579375169606) (lf 927837190347636870)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150593986187843141784) (lf 9371909862027747311674) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933496) (lf 8560009907512451268628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805780631) (lf 1008906381015384118) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 9298240000213807661152) (lf 6510223393) (lf 6510223393)) (node (lf 3490077) (lf 8191075027137100775446) (lf 3490077) (lf 3490077))) (node (node (lf 6715398561535624495238) (lf 1144037459580928096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638143177) (lf 6862999539014284247086) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 7969687071156861091852) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440975) (lf 990876586591518746) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187975) (lf 139646432673797) (lf 8191183127821809025072) (lf 1187975)) (node (lf 8781505959233624260750) (lf 123151745450012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775720983) (lf 7600896327959819272246) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131093) (lf 7010501416418004992014) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456909) (lf 1135001672419213317) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 117659958689846) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555767885) (lf 8265105227498765598796) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204310388959) (lf 7010555462912068419604) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236557) (lf 1008908580038639674) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298414) (lf 8855220876281263800364) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906709669) (lf 855765299705135124) (lf 15906709669) (lf 15906709669)) (node (lf 3375405) (lf 8191210135125922136086) (lf 3375405) (lf 3375405))) (node (node (lf 11342766245) (lf 12080021532) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 7600977388355065577518) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 738667310071709708) (lf 16980517101) (lf 16980517101)) (node (lf 3293529) (lf 8117315077937450762272) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 7969876233336327274528) (lf 286731)) (node (lf 12550758539) (lf 1144008871808172060) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 9371954891426951331886) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 7305766414088694906892) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476770955) (lf 13825531982) (lf 7969876246530466807864) (lf 11476770955)) (node (lf 8855234388183685070992) (lf 1135043453861691420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068439) (lf 9371909859828724056118) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 8191345238716696985614) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 1080959575597105157) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639145) (lf 123158993305676) (lf 12416639145) (lf 12416639145)) (node (lf 1576329145255452758) (lf 9298276019115222040654) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1144026464598868044) (lf 2617548835) (lf 2617548835)) (node (lf 13758963909) (lf 837764094328520748) (lf 13758963909) (lf 13758963909)) (node (lf 135805189808295) (lf 8117206980551277395980) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 8191075029336124031002) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3391869) (lf 828752496758816804) (lf 1335443)) (node (lf 15906218149) (lf 837769590141796380) (lf 15906218149) (lf 15906218149)) (node (lf 1071978770998018190) (lf 7600896326860307644468) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225344864161882050265136) (lf 5534689832924518449166) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 918813498284261508) (lf 16912449541) (lf 8191345265104976052286) (lf 918813498284261508)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297449857048) (lf 927843783457488954) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121032761) (lf 8117261028144852451348) (lf 8121032761) (lf 8121032761))) (node (node (lf 1253401) (lf 1116991672560844852) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 16643981396) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 8855446079352376918102) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211535) (lf 6789095455934860443670) (lf 3211535) (lf 3211535))) (node (node (lf 12148121765) (lf 139646433132549) (lf 12148121765) (lf 12148121765)) (node (lf 7047028807) (lf 8855401020266358947884) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 6124994649384040972300) (lf 16712016073) (lf 16712016073)) (node (lf 3350935) (lf 828746999200677914) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 98959536390149) (lf 8191183122324250886182) (lf 1171591)) (node (lf 105015240155279) (lf 1135009369000722460) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076869) (lf 9298122882434240004148) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 8191029986742780477454) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 918828887084204037) (lf 999920069864292432) (lf 3288473615)) (node (lf 1499191) (lf 12080283700) (lf 1499191) (lf 1499191)) (node (lf 14967087259) (lf 9371954898024021098554) (lf 14967087259) (lf 14967087259)) (node (lf 1121530463204868280) (lf 7231862348601457147924) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12416393365) (lf 1080963975053443126) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672815) (lf 139653412798566) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 9372081023002843512934) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 747680006884605974) (lf 3244321) (lf 3244321))) (node (node (lf 8486322024707295297670) (lf 1135039055815114757) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 6863008546213539004462) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 6051252709085342334988) (lf 1958091) (lf 1958091)) (node (lf 3375445) (lf 8191345245313766752282) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1187973) (lf 11543085063) (lf 8191210149419573297200) (lf 1187973)) (node (lf 11215841098488869093392) (lf 139646433132572) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 8855274924974350483510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 747675608838094862) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 8486511192379956658252) (lf 53332555702301) (lf 53332555702301)) (node (lf 140204243271870) (lf 8117360107336654782484) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 51129237069837) (lf 1116994971095728186) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819308721) (lf 6862999537914772619308) (lf 12819308721) (lf 12819308721)) (node (lf 134156258181316) (lf 855780692867924016) (lf 134156258181316) (lf 134156258181316)) (node (lf 3506477) (lf 8191246163922941165590) (lf 3506477) (lf 3506477))) (node (node (lf 11879653541) (lf 13825064988) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 8855355985369596788782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941709) (lf 747674509326467084) (lf 1941709) (lf 1941709)) (node (lf 3318163) (lf 792721500716531744) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3473779) (lf 972865486348484640) (lf 548899)) (node (lf 11068532859376786292772) (lf 1035923578652311580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232104501263) (lf 9372062977818008420398) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 8191210129628363997196) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 14362402902) (lf 990893079265935416) (lf 13624270987)) (node (lf 3557187619) (lf 100067101294636) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 9371954895824997842998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7010438369321756573716) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966248267908) (lf 1116988374160179246) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 139651667968076) (lf 12416622745) (lf 12416622745)) (node (lf 17114603743) (lf 1035951066443415636) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 8117459186528457113620) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1144027563506122757) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9371783753541599313964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 6124985642184786214924) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211577) (lf 7010510430214329516058) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3506557) (lf 990882084149657636) (lf 106501)) (node (lf 34637904994343) (lf 963870381587218460) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 9371783757939645825076) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 6493920524759159963662) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1171471) (lf 17046741118) (lf 999906875724660804) (lf 1171471)) (node (lf 11363716797751741530132) (lf 113261375242286) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136903762043081) (lf 9371873833230728282170) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 6493974571253223391252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893719) (lf 837769595174993974) (lf 5972893719) (lf 5972893719)) (node (lf 855786745484361882) (lf 131955757547606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338081) (lf 9298194958719975735382) (lf 6510338081) (lf 6510338081)) (node (lf 3293461) (lf 8191048005539336503318) (lf 3293461) (lf 3293461))) (node (node (lf 30239724199971) (lf 1135024762163740677) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973352521) (lf 8855446056262632734764) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 8117243009348296425484) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227975) (lf 7969849208440028119066) (lf 3227975) (lf 3227975)))) (node (node (node (lf 57349) (lf 112159112134684) (lf 8191210143922015158310) (lf 57349)) (node (lf 105015105904783) (lf 1008918473160097820) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327135043605) (lf 9371954894725486215220) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007251) (lf 7010456380421731205134) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 1008900880973791237) (lf 8560280160873489334360) (lf 5435957261)) (node (lf 30239992635415) (lf 131953475846196) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967005339) (lf 9372080998813587701818) (lf 14967005339) (lf 14967005339)) (node (lf 2072701) (lf 6494001592850987663380) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 1144014369836744758) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 138555109113976) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714764448) (lf 855760901658624012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195173) (lf 8117360108436166410262) (lf 3195173) (lf 3195173))) (node (node (lf 3825541159) (lf 1144046255673950320) (lf 3825541159) (lf 3825541159)) (node (lf 1695947) (lf 9150404811357684154414) (lf 1695947) (lf 1695947)) (node (lf 1941613) (lf 7010483400919983849484) (lf 1941613) (lf 1941613)) (node (lf 3490133) (lf 6789140497428692369440) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253521) (lf 11678048302) (lf 891809488611885104) (lf 1253521)) (node (lf 97318524526737) (lf 1117010363385823260) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610110882003) (lf 8265060179407863906358) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 8560081961807954444302) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 819750798618968110) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 113262180548666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 8855473095452583051340) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849849) (lf 7231952420594004721684) (lf 8523849849) (lf 8523849849))) (node (node (lf 51129237020685) (lf 112155823800325) (lf 51129237020685) (lf 51129237020685)) (node (lf 1450145) (lf 8855247897879028072492) (lf 1450145) (lf 1450145)) (node (lf 134156257886372) (lf 855785090914435128) (lf 134156257886372) (lf 134156257886372)) (node (lf 3522863) (lf 8191327228716233981974) (lf 3522863) (lf 3522863))) (node (node (lf 15637881001) (lf 15435874332) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 8855364992568851546158) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 7010591498306157215776) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7305766425083811184672) (lf 155653)) (node (lf 11745468587) (lf 783720896249823260) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 8855401021365870575662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735143) (lf 8191147079233580695564) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646761) (lf 12214902838) (lf 8191345257408394657840) (lf 1646761)) (node (lf 132503030849681) (lf 1135030259721961500) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415303) (lf 1008906378532257846) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 882783597659455502) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 95666437783598) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218701) (lf 1008919572671791182) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523751521) (lf 8560117993903508357140) (lf 8523751521) (lf 8523751521))) (node (node (lf 1297054836503805968) (lf 1080976069681348684) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624713411) (lf 7896026213243641315372) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 5460875833932270125068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 6493974574551758274586) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3424633) (lf 8191327234213792120864) (lf 1597573)) (node (lf 11611234469) (lf 927840484519739420) (lf 11611234469) (lf 11611234469)) (node (lf 122609439662223) (lf 7896026217641687826484) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 990868890010124300) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 80999653353768227677749252) (lf 16107044869) (lf 8560289150480558047288) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 9372080996614564446262) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 5903651739295679725588) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 837768490630152197) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 136353267253326) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 1117024657037197396) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 1044916484390387732) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338083) (lf 126452763508820) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 9298086849239174463532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 7305577262904345001996) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 7010555466210603302938) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3441023) (lf 8117360117232259432486) (lf 1220741)) (node (lf 91277957880799342247591950) (lf 1135007169977434140) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 8265069185507607035956) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 8117234003248553295886) (lf 974965) (lf 974965))) (node (node (lf 927820697673220230) (lf 810742494416699397) (lf 1044943972181082182) (lf 927820697673220230)) (node (lf 12416622757) (lf 136351119769646) (lf 12416622757) (lf 12416622757)) (node (lf 1008925627905540248) (lf 8265105217603160948794) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641107641) (lf 7969714097152671875092) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5972959257) (lf 100064484294710) (lf 5972959257) (lf 5972959257)) (node (lf 2072757) (lf 131956428636256) (lf 2072757) (lf 2072757)) (node (lf 6510288977) (lf 9298194964217533874272) (lf 6510288977) (lf 6510288977)) (node (lf 3293463) (lf 720658409120333846) (lf 3293463) (lf 3293463))) (node (node (lf 100617059360931) (lf 1135030259721961477) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 9372026947921477763116) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 6789095450437302304780) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 7969885237237047148570) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335877) (lf 131950321729564) (lf 828759093828583472) (lf 335877)) (node (lf 8781442908838841073806) (lf 1080977167783411740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 9372062981116543303732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135256306499762) (lf 6493974567954688507918) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 10805715087) (lf 1080958476085460999) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 120960373571738) (lf 1008918473160163404) (lf 120960373571738) (lf 120960373571738)) (node (lf 2089087) (lf 8117315071340380995604) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 102263507550266) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 7895990184446622285868) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 747678910258659348) (lf 811075) (lf 811075)) (node (lf 3227943) (lf 8191183113528157863958) (lf 3227943) (lf 3227943))) (node (node (lf 3825606697) (lf 1144052852743716988) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 8264979110216524578862) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 8117288045344570212364) (lf 8389500973) (lf 8389500973)) (node (lf 3473751) (lf 6789149504627947126816) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286727) (lf 3285391) (lf 8191210140623480274976) (lf 286727)) (node (lf 12550791339) (lf 1035922479140667420) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 8486511175887282241582) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 7969822179145682452492) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812062219) (lf 13691314252) (lf 7969849224932702535736) (lf 1812062219)) (node (lf 132503030833297) (lf 1144040757645852700) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 8486466144289054965814) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 990869989521752078) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1008901982968873006) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 113263388508236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 9298194954321929224270) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121098337) (lf 8117423157731438084116) (lf 8121098337) (lf 8121098337))) (node (node (lf 15100813457) (lf 1135019265209892940) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 7010402336126691033100) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473717) (lf 720660608143589402) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3187075) (lf 792723699739787300) (lf 1204363)) (node (lf 11879686285) (lf 1080962874132037660) (lf 11879686285) (lf 11879686285)) (node (lf 999912930287337614) (lf 9297978767246163886132) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584161841) (lf 8191345237617185357836) (lf 7584161841) (lf 7584161841))) (node (node (lf 112711552835723) (lf 16643981317) (lf 990896377800818750) (lf 112711552835723)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 8265060181606887161914) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 7010456383720266088468) (lf 2039929) (lf 2039929))) (node (node (lf 963853893275631750) (lf 1008905279020367877) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104749883086422042) (lf 15033172052) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1144050653250650196) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8560289130689348747284) (lf 3195149) (lf 3195149))) (node (node (lf 10773132748219717271556) (lf 136348368306260) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 1144008871808499756) (lf 4899528773) (lf 4899528773)) (node (lf 16712081641) (lf 8191020978444014092300) (lf 16712081641) (lf 16712081641)) (node (lf 3522875) (lf 8191147086930162090010) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 139647037456389) (lf 828753596270444582) (lf 188423)) (node (lf 105015240155307) (lf 963872580610506780) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134419) (lf 1144013269855010868) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 6789077437138304417806) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 837764092583575557) (lf 8191345269503022563398) (lf 1187857)) (node (lf 134702591025301) (lf 102266661453876) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454455960) (lf 8486511182484352008250) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521802424) (lf 6493992585651732906004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393367) (lf 1035927978779656246) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148527) (lf 131956831289446) (lf 34638576148527) (lf 34638576148527)) (node (lf 106389051217826615441096736) (lf 9372026976508780085344) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3522845) (lf 7010501420816051503126) (lf 3522845) (lf 3522845))) (node (node (lf 8486285992611741450374) (lf 1080990363332509798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 7600869301964008489006) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 8117261023746805940236) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 1044919782925271066) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253511) (lf 139646903238684) (lf 8560118009296671146032) (lf 1253511)) (node (lf 1450033) (lf 126450682986524) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 837769591886659638) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 738668409583337486) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 1135001673023848492) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 123157516910646) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 8486466156383682871372) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204310257855) (lf 7305703368091958116372) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 51129505521691) (lf 1080966172666970117) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 9297942734051098345516) (lf 1564857) (lf 1564857)) (node (lf 16443580613) (lf 972858890016981012) (lf 16443580613) (lf 16443580613)) (node (lf 3391789) (lf 882787995705966614) (lf 3391789) (lf 3391789))) (node (node (lf 11879653543) (lf 12214255644) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 7896125293534955274286) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 8117306059743079727116) (lf 16175177933) (lf 16175177933)) (node (lf 3342681) (lf 6789194540624220913696) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 8117450185926272122912) (lf 548875)) (node (lf 6862972516324592599178) (lf 927837185984806940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232104534087) (lf 8855473078959908634670) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175194319) (lf 855760900383555596) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 1089620) (lf 8117450199120411656248) (lf 13624254603)) (node (lf 1466419) (lf 1144050653250650140) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 8486511180285328752694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))) (node (node (lf 83572884127876) (lf 1080959577006932014) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416639129) (lf 131955086458956) (lf 12416639129) (lf 12416639129)) (node (lf 1576329145255452750) (lf 9372062995410194464846) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3260675) (lf 882786896194338836) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 113255335444485) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 7896044227642150830124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365787996358) (lf 5682263784414951669772) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3424567) (lf 8560009910810986151962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7969822192339821985828) (lf 1597587)) (node (lf 15906218125) (lf 918834384642424860) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 7896044232040197341236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074417) (lf 5903624714399380570126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7527046280383705464964) (lf 16912523388) (lf 891820483728162884) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 8265069188806141919290) (lf 123709622509769) (lf 123709622509769)) (node (lf 8120901689) (lf 8191048004439824875540) (lf 8120901689) (lf 8120901689))) (node (node (lf 1677910037) (lf 1135006070465789957) (lf 1677910037) (lf 1677910037)) (node (lf 12550824091) (lf 16912449620) (lf 12550824091) (lf 12550824091)) (node (lf 6510338137) (lf 9298167937122211463254) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 7010456384819777716246) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 139646903238740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 9298122878036193493036) (lf 5436416069) (lf 5436416069)) (node (lf 16712016041) (lf 6789077436038792790028) (lf 16712016041) (lf 16712016041)) (node (lf 3547567) (lf 7969822186842263846938) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 102258473926661) (lf 8560118003799113007142) (lf 1237127)) (node (lf 131404458762415) (lf 1144016568389681180) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133264076821) (lf 9371909858729212428340) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 5903651735997144842254) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 918828890909671468) (lf 1044956066809086032) (lf 5435957263)) (node (lf 34638441930791) (lf 117659824472116) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832787611) (lf 9298239979323086733370) (lf 14832787611) (lf 14832787611)) (node (lf 1024123) (lf 7305649324896429572116) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 1116992772072472630) (lf 14563877013) (lf 14563877013)) (node (lf 1432213954964701238) (lf 136355548954736) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123709890961569) (lf 9372063014101892137072) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 8117315072439892623382) (lf 3277089) (lf 3277089))) (node (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 1679563) (lf 7600878309163263246382) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 6125039685380314759180) (lf 1958059) (lf 1958059)) (node (lf 3391829) (lf 8560280126788628873242) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1253509) (lf 11543830572) (lf 882802289357127728) (lf 1253509)) (node (lf 11216124826914795094032) (lf 1008923970718318620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 9150422830154240180278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 8117315068041846112270) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127763) (lf 1144008872412823596) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 8855446073854818779212) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204243140798) (lf 8191147083631627206676) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888187405) (lf 1135009369605242938) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308705) (lf 7600869300864496861228) (lf 12819308705) (lf 12819308705)) (node (lf 134156258181284) (lf 96763667677232) (lf 134156258181284) (lf 134156258181284)) (node (lf 3408175) (lf 990874387568263190) (lf 3408175) (lf 3408175))) (node (node (lf 12416524453) (lf 688156) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 9371864819434403758126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941677) (lf 7969741114352389636108) (lf 1941677) (lf 1941677)) (node (lf 3440993) (lf 8117360113933724549152) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 990879885126402080) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 1080959575597105180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465414) (lf 9372080992216517935150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 8117450174931155845132) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 15033475168) (lf 8117540271112959230008) (lf 11476885643)) (node (lf 3959873587) (lf 102266124582956) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 8855473083357955145782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 675621313334919188) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632912558071889926) (lf 1135002771930857477) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622837) (lf 13825114190) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162959) (lf 1080987063388209236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1144027563976278094) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 8855355984270085161004) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)) (node (lf 3227961) (lf 747682205907861530) (lf 3227961) (lf 3227961)))) (node (node (node (lf 172037) (lf 3539325) (lf 8560289139485441769508) (lf 172037)) (node (lf 26941189316623) (lf 1008906378532012060) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 7600977391653600460852) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 7010429358823966933006) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9961448974183116652550) (lf 17046683655) (lf 1044942872669454404) (lf 9961448974183116652550)) (node (lf 11363716796102272647188) (lf 11677630510) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762043033) (lf 963872580610719802) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 6789122476433113088020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797333) (lf 918834388467810358) (lf 2214797333) (lf 2214797333)) (node (lf 1532085) (lf 136353804124246) (lf 1532085) (lf 1532085)) (node (lf 6510321753) (lf 9150666042126304673878) (lf 6510321753) (lf 6510321753)) (node (lf 3162391) (lf 6125039690877872898070) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 1144031962022789206) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 9371954890327439704108) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 8191029985643268849676) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 8117423161029972967450) (lf 3260743) (lf 3260743)))) (node (node (node (lf 139271) (lf 5637373957) (lf 990883183661285414) (lf 139271)) (node (lf 105015105872015) (lf 1080976068271767580) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632900) (lf 8855473082258443518004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 693632413309550606) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 1035922481221517356) (lf 8560289168072744091736) (lf 3288604689)) (node (lf 34638307581975) (lf 136351522422836) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966939803) (lf 8486430127586663841868) (lf 14966939803) (lf 14966939803)) (node (lf 14020088513050675347548) (lf 6789149498030877360148) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 918836583665713157) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 139654620758136) (lf 17114325179) (lf 17114325179)) (node (lf 123709958095008) (lf 972854491970469900) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227941) (lf 8191147084731138834454) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 1144046255204073479) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 7527109347266800336942) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 7231844329804901122060) (lf 8389533805) (lf 8389533805)) (node (lf 3539285) (lf 738678305187987488) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384593) (lf 12080021509) (lf 8560181059691454447664) (lf 1384593)) (node (lf 132503030849709) (lf 1135024762163740700) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 8855355989767643299894) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 7010591488410552565774) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 837765192095219717) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 12482936890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 9371981929517390020684) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523849841) (lf 828743700665794580) (lf 8523849841) (lf 8523849841))) (node (node (lf 10478164982626875818004) (lf 112159246417996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416589985) (lf 9371756731943835041836) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 972878681226281016) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 8191345243114743496726) (lf 3178801) (lf 3178801))) (node (node (lf 1400875) (lf 16107044892) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 9298086850338686091310) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7231916387398939181068) (lf 7584211047) (lf 7584211047)) (node (lf 3408231) (lf 828750297735561248) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 855771895499833376) (lf 548869)) (node (lf 11611234467) (lf 819749693805658140) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 9150548926545760272430) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927759) (lf 8560081960708442816524) (lf 7449927759) (lf 7449927759))) (node (node (lf 7379454317793767374980) (lf 12214919222) (lf 8560280138883256778800) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 1144037459110920220) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 1080963973643927606) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 8191237152325639897102) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 95666572001326) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 136351925076026) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553499295948) (lf 1144027563506171982) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389599345) (lf 7305766418486741418004) (lf 8389599345) (lf 8389599345))) (node (node (lf 10625756950164750401552) (lf 1080976068271767559) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161584323) (lf 8264961094718503436332) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 6789122479731647971354) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3449251) (lf 8560262115688654241824) (lf 1138823)) (node (lf 11611234445) (lf 963869282075574300) (lf 11611234445) (lf 11611234445)) (node (lf 131405532684431) (lf 8264961099116549947444) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1044912086343876620) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 16107217008) (lf 8117450202418946539582) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 123156845821996) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 7600977394952135344186) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 6125012668180596998164) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 918833285130780677) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751532957909034) (lf 138552290541646) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587343) (lf 1135039055815114836) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 8117540251321749930004) (lf 3260681) (lf 3260681))) (node (node (lf 29140078370853) (lf 131948912214021) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 1008900880974118956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 666609716033650700) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 792718202181648410) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3473791) (lf 8191147093527231856678) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 1144014369366392860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 8855364995867386429492) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 8191020979543525720078) (lf 958563) (lf 958563))) (node (node (lf 7600842263877932630150) (lf 810742499986800684) (lf 8117540278809540624454) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 138550143057966) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867454570648) (lf 8855401027962940342330) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136904835801273) (lf 8117288049742616723476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5973155865) (lf 963870384741597238) (lf 5973155865) (lf 5973155865)) (node (lf 2072749) (lf 136354475212896) (lf 2072749) (lf 2072749)) (node (lf 53332287299617) (lf 9371981940512506298464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 7969714098252183502870) (lf 3375389) (lf 3375389))) (node (node (lf 127005875298467) (lf 1135030260326170720) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 9372062976718496792620) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 7010456379322219577356) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 8117459189826991996954) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598057) (lf 131948911755271) (lf 7969822198936891752496) (lf 598057)) (node (lf 8781505959783715651726) (lf 1135020364117164060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400518164) (lf 9372080995515052818484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 720654011073822734) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 1116987274514333740) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091751) (lf 113261912113206) (lf 105015777091751) (lf 105015777091751)) (node (lf 122059885199514) (lf 1080976068271833164) (lf 122059885199514) (lf 122059885199514)) (node (lf 8523604031) (lf 8191102047635353419796) (lf 8523604031) (lf 8523604031))) (node (node (lf 102264984453258) (lf 963872583764852794) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866543) (lf 8264925065921484406828) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 792714904921833492) (lf 811043) (lf 811043)) (node (lf 3260711) (lf 855766397941694486) (lf 3260711) (lf 3260711))) (node (node (lf 7046832169) (lf 11543085084) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 8855274920576303972398) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8191075021639542636556) (lf 7315497005) (lf 7315497005)) (node (lf 3490135) (lf 7010510433512864399392) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548871) (lf 3441009) (lf 7305793446681575456800) (lf 548871)) (node (lf 11745452171) (lf 1080958476085461020) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 8855446057362144362542) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 8117396131735627300876) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 13825064965) (lf 8117423177522647384120) (lf 9597722763)) (node (lf 16174686377) (lf 1135039055815114780) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068487) (lf 8855401025763917086774) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800631) (lf 1044913185855504398) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 1035923580733145134) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 13690896460) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 9298239990318203011150) (lf 69825498701903) (lf 69825498701903)) (node (lf 1729451534465302624) (lf 8191210134026410508308) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 123156108083344) (lf 1144026463994478597) (lf 123156108083344) (lf 123156108083344)) (node (lf 46734412161093) (lf 7527109346167288709164) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 639588118269378572) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506485) (lf 7969714100451206758426) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8117360116132747804708) (lf 1335435)) (node (lf 15906250925) (lf 1135006070465789980) (lf 15906250925) (lf 15906250925)) (node (lf 1071970524325265550) (lf 9371765743541136310324) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129454063665) (lf 8560280119092047478796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 16644087928) (lf 999903577189777470) (lf 112711552868493)) (node (lf 12550824083) (lf 138550008840236) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 8855355991966666555450) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147449) (lf 693635711844433940) (lf 8121147449) (lf 8121147449))) (node (node (lf 963870386017198214) (lf 1080962875541815348) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124557991190806554) (lf 15435874388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051153) (lf 1144052852273938516) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301))) (node (node (lf 11611185315) (lf 138546787287045) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 8265105209906579554348) (lf 5436416071) (lf 5436416071)) (node (lf 16175145161) (lf 8559955859918876213260) (lf 16175145161) (lf 16175145161)) (node (lf 3162431) (lf 8560081968405024210970) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 1105948) (lf 7969822193439333613606) (lf 319495)) (node (lf 97318524510351) (lf 1008908577555300380) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 8265105214304626065460) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 7305586271203111387150) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 837764097616855084) (lf 990910671452045392) (lf 1140973581)) (node (lf 12148056213) (lf 112162266251316) (lf 12148056213) (lf 12148056213)) (node (lf 14967087315) (lf 8855446063959214129210) (lf 14967087315) (lf 14967087315)) (node (lf 9187586568371679461560) (lf 6789140490831622602772) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563877015) (lf 1035927976698888199) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212121) (lf 9372081019704308629600) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 8191093041535610290198) (lf 3178785) (lf 3178785))) (node (node (lf 8486322021408760414342) (lf 1117019160351539302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 8855247898978539700270) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 8191048000041778364428) (lf 1941707) (lf 1941707)) (node (lf 3244369) (lf 8117540254620284813338) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 11543085061) (lf 7969849220534656024624) (lf 1384583)) (node (lf 62125695688749) (lf 131948912214044) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 7896044233139708969014) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566549) (lf 6494001589552452780046) (lf 8389566549) (lf 8389566549))) (node (node (lf 792721505079378060) (lf 1135001673158066220) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135802505322663) (lf 126456051843126) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332555767837) (lf 8855401037858544992332) (lf 53332555767837) (lf 53332555767837)) (node (lf 140203773386943) (lf 792714903646765076) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15944730714125) (lf 1080966174076698682) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 9371729710346070769708) (lf 1564849) (lf 1564849)) (node (lf 15637979301) (lf 1044916484390543380) (lf 15637979301) (lf 15637979301)) (node (lf 3440941) (lf 8191237156723686408214) (lf 3440941) (lf 3440941))) (node (node (lf 12416524455) (lf 12482723868) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 8265060175009817395246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 6494001588452941152268) (lf 16175177901) (lf 16175177901)) (node (lf 3162463) (lf 7231916398394055458848) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 891800692518862880) (lf 286739)) (node (lf 1417261) (lf 95663149137948) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 9298194936729743179822) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 7969849200743446724620) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403045515) (lf 1106004) (lf 891813886658396216) (lf 10403045515)) (node (lf 3691421747) (lf 1144052852273938460) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 8855446061760190873654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 6124994653782087483412) (lf 17114800375) (lf 17114800375))) (node (node (lf 810731505810817156) (lf 1080959575597105159) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 15101321431) (lf 9372081009808703979598) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 8117450179329202356244) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 1117005966212005966) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8264979109117012951084) (lf 1630279) (lf 1630279)) (node (lf 1108016365787996326) (lf 5903624713299868942348) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473719) (lf 6789140494130157486106) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3441021) (lf 8117423166527531106340) (lf 1597603)) (node (lf 8707655931444491223180) (lf 927841584031383580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 8264979113515059462196) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 6051198666989325418510) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 918828891447050372) (lf 16912539772) (lf 8117459212916736180292) (lf 918828891447050372)) (node (lf 64324987297813) (lf 102266258800686) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930391) (lf 8855364999165921312826) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 8559982885914686996500) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 17046683732) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 9371954913417183887446) (lf 6510338129) (lf 6510338129)) (node (lf 3260687) (lf 7969687076654419230742) (lf 3260687) (lf 3260687))) (node (node (lf 1368103) (lf 1080981565829988359) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 9371909854331165917228) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 7010438364923710062604) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 8117396139432208695322) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 855775194034716710) (lf 1368199)) (node (lf 131403519221903) (lf 927853678659469340) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 8486511179185817124916) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 6125012664882062114830) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 918828887084204039) (lf 1044957166320730192) (lf 2214731789)) (node (lf 34638441930775) (lf 123157382692916) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832722075) (lf 9372026955618059157562) (lf 14832722075) (lf 14832722075)) (node (lf 1040507) (lf 738671708118220820) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 1135007169977434117) (lf 12416458905) (lf 12416458905)) (node (lf 1432213954964668462) (lf 138554572243056) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123709958095064) (lf 9372081028500401651824) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293473) (lf 8191102048734865047574) (lf 3293473) (lf 3293473))) (node (node (lf 2751782949) (lf 1135039055815114759) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 6493974566855176880140) (lf 1663147) (lf 1663147)) (node (lf 3424597) (lf 6125057710773940551712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384581) (lf 11677319173) (lf 8117450194722365145136) (lf 1384581)) (node (lf 11216124826914660876304) (lf 1035945568885194780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511405016791359471638) (lf 9371783759039157452854) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2040053) (lf 792711605111881742) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 810743593928343557) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556749) (lf 9298167931624653324364) (lf 68725718556749) (lf 68725718556749)) (node (lf 140203706269886) (lf 8560081965106489327636) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 51129505521685) (lf 1144016568389681157) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515697) (lf 8264952087519248678956) (lf 1515697) (lf 1515697)) (node (lf 129757942939812) (lf 96765278289968) (lf 129757942939812) (lf 129757942939812)) (node (lf 3440943) (lf 999881586957221910) (lf 3440943) (lf 3440943))) (node (node (lf 15637749925) (lf 14362001436) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 927837186387722286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484301) (lf 8117315066942334484492) (lf 16980484301) (lf 16980484301)) (node (lf 3473761) (lf 8191147090228696973344) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 999887084515360800) (lf 1138821)) (node (lf 11068532859376786292748) (lf 1135002771930857500) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465358) (lf 6863008549512073887796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 891789697402585100) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 15033491552) (lf 8191327247407931654200) (lf 13624369291)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 9298239977124063477814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777027746147745798) (lf 1135002772535476270) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 117661569302606) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 1135030259721961556) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 972858889278717972) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 123151745449989) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 9298077842039919706156) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 6789068428839538032652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 7969741122048971030554) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3359103) (lf 6789194543922755797030) (lf 303109)) (node (lf 34637904994319) (lf 1035927976698888220) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 918833285667848244) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124990128) (lf 7305577264003856629774) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9961593089371192508422) (lf 17046757502) (lf 972886377069412422) (lf 9961593089371192508422)) (node (lf 12416622771) (lf 117659421818926) (lf 12416622771) (lf 12416622771)) (node (lf 136904298930377) (lf 1008908577555513402) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775325369) (lf 7010483405318030360596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410069) (lf 927841584031383557) (lf 3825410069) (lf 3825410069)) (node (lf 1532077) (lf 138552827412566) (lf 1532077) (lf 1532077)) (node (lf 6510321745) (lf 9298239994716249522262) (lf 6510321745) (lf 6510321745)) (node (lf 3211543) (lf 6493974572352735019030) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 1080987063388209157) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 8855473077860397006892) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 5903651734897633214476) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 882790194729222170) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204807) (lf 123151744991237) (lf 8191345251910836518950) (lf 204807)) (node (lf 131403384938639) (lf 1144026463994478620) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 9298239976024551850036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023635) (lf 7969687072256372719630) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1035922481355735084) (lf 8560289170271767347292) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 138550545711156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122060556353738) (lf 8855365009061525962828) (lf 122060556353738) (lf 122060556353738)) (node (lf 16980549853) (lf 7010510426915794632724) (lf 16980549853) (lf 16980549853))) (node (node (lf 32437539397651) (lf 918836587491065914) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292335) (lf 139654889193596) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062240) (lf 990869989991612430) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260709) (lf 8560081966206000955414) (lf 3260709) (lf 3260709))) (node (node (lf 3288670245) (lf 1135043454465704056) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 7600896323561772761134) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 7305631306099873546252) (lf 7584194637) (lf 7584194637)) (node (lf 3359063) (lf 7969732118148251156512) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646737) (lf 12080685108) (lf 990888681219424304) (lf 1646737)) (node (lf 11879702697) (lf 1144031961552699420) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 9371864823832450269238) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 828740402130911246) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 837765197128482862) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 9298239989218691383372) (lf 15101305037) (lf 15101305037)) (node (lf 8523849825) (lf 7969822183543728963604) (lf 8523849825) (lf 8523849825))) (node (node (lf 10478164980977407000588) (lf 1008918473160097797) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 104465954111648) (lf 6863008545114027376684) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 972881979761164350) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 8560289131788860375062) (lf 3211569) (lf 3211569))) (node (node (lf 3154485291) (lf 16643981340) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1008901980485746734) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 792710505600253964) (lf 8523751535) (lf 8523751535)) (node (lf 3424615) (lf 7969822190140798730272) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 7969849211738563002400) (lf 90119)) (node (lf 12550774955) (lf 837764092583575580) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097464460) (lf 9298122879135705120814) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 7010591487311040937996) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 12483338298) (lf 8560289146082511536176) (lf 1006739467)) (node (lf 11879686289) (lf 1080990361923141660) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 1116992771199762486) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 7969885230639977381902) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 963865986695086126) (lf 14161240211) (lf 14161240211)) (node (lf 94300641405253634983526424) (lf 138550948364346) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826911) (lf 8265105228598277226574) (lf 1826911) (lf 1826911)) (node (lf 8389599329) (lf 855765298430066708) (lf 8389599329) (lf 8389599329))) (node (node (lf 1297089471455625232) (lf 1117004866700378188) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 8486322023603420708908) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 6124958620587021942796) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391797) (lf 7010483408616565243930) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3506553) (lf 8191345248612301635616) (lf 1204359)) (node (lf 11879686309) (lf 1008905279020367900) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491791) (lf 8486322028001467220020) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194641) (lf 8117540246923703418892) (lf 7584194641) (lf 7584194641))) (node (node (lf 81000834017446539126980612) (lf 16107044871) (lf 7969885257028256448574) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 126455380754476) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 918836584202731578) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 6493947549655459119124) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 927840484519739397) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751532957909018) (lf 139651802185806) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699579599) (lf 1144046255204073556) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293449) (lf 8560262109091584475156) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 131950321729620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 1035922479140995116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 7969660049559096819724) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 7969786158045244817434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3539327) (lf 8560081975002093977638) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 918836583665713180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 1008905279020630068) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 6051207674188580175886) (lf 958547) (lf 958547))) (node (node (lf 927837190414786694) (lf 819749699107340332) (lf 8191327255104513048646) (lf 927837190414786694)) (node (lf 16443187381) (lf 139649654702126) (lf 16443187381) (lf 16443187381)) (node (lf 1117012018962432152) (lf 9298122885732774887482) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933528) (lf 8191075026037589147668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893333) (lf 1008906378532012037) (lf 10268893333) (lf 10268893333)) (node (lf 138550948823212) (lf 138553498501216) (lf 138550948823212) (lf 138550948823212)) (node (lf 6510288929) (lf 9150666047623862812768) (lf 6510288929) (lf 6510288929)) (node (lf 3440925) (lf 8117288050842128351254) (lf 3440925) (lf 3440925))) (node (node (lf 127005875364007) (lf 1144037459110920197) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 6715425586424339398702) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 693631313797922828) (lf 614443) (lf 614443)) (node (lf 3408207) (lf 972862187813601306) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79791760605869320014184452) (lf 138546786828293) (lf 8117396151526836600880) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 1144027563506122780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 7527109351664846848054) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8117288046444081840142) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 1116987274648551468) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 12214501430) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1144026463994544204) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 6789194534027151147028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18143888236565) (lf 1008908577555300357) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 8486285994806401679404) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906709701) (lf 828743701940862996) (lf 15906709701) (lf 15906709701)) (node (lf 3309863) (lf 8117423158830949711894) (lf 3309863) (lf 3309863))) (node (node (lf 7046897705) (lf 11677319196) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 9150422825756193669166) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974509) (lf 8560009903114404757516) (lf 1974509) (lf 1974509)) (node (lf 3277145) (lf 747685504442744864) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 882793493264105504) (lf 155659)) (node (lf 12550758563) (lf 1135001672419213340) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 9298167915131978907694) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 8191183108030599725068) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 13825515598) (lf 8191210153817619808312) (lf 10403029131)) (node (lf 16174686353) (lf 1144046255204073500) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 9150548930943806783542) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 8191327224318187470862) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 1035923578652311559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 117661435084876) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418639) (lf 9372026966613175435342) (lf 69825364418639) (lf 69825364418639)) (node (lf 1729451534465237088) (lf 8560145015501272629268) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 1335331) (lf 1144026464464650316) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 7600896322462261133356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 7969633027961332547596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 8117288053041151606810) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3375485) (lf 8560081973902582349860) (lf 1597579)) (node (lf 11611185293) (lf 1144013269854748700) (lf 11611185293) (lf 11611185293)) (node (lf 1071978770998050958) (lf 7527109350565335220276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7583965233) (lf 8560289126291302236172) (lf 7583965233) (lf 7583965233))) (node (node (lf 774698310208405636) (lf 16644104312) (lf 8117540274411494113342) (lf 774698310208405636)) (node (lf 6863008549520194945170) (lf 139649520484396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103972048137830297584074776) (lf 9371864826031473524794) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121032793) (lf 7969687075554907602964) (lf 8121032793) (lf 8121032793))) (node (node (lf 963870385950048390) (lf 1080962874132037639) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819325099) (lf 16107044948) (lf 12819325099) (lf 12819325099)) (node (lf 6510338141) (lf 8486511197877514797142) (lf 6510338141) (lf 6510338141)) (node (lf 3162383) (lf 6125012669280108625942) (lf 3162383) (lf 3162383))) (node (node (lf 11611218085) (lf 138547391594580) (lf 11611218085) (lf 11611218085)) (node (lf 5973286983) (lf 8486466138791496826924) (lf 5973286983) (lf 5973286983)) (node (lf 16175145129) (lf 5903633720499123699724) (lf 16175145129) (lf 16175145129)) (node (lf 3309887) (lf 7010591495007622332442) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 94560953008133) (lf 8117396146029278461990) (lf 581639)) (node (lf 97318524477583) (lf 1080966172666970140) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 8855401024664405458996) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 675618014800035854) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 837764097751072812) (lf 999917870841004112) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 113261777895476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087307) (lf 9298167921729048674362) (lf 14967087307) (lf 14967087307)) (node (lf 1121531562716496056) (lf 7010501419716539875348) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805780629) (lf 1080963973643681797) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 138553901154406) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212065) (lf 9372063008604333998182) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211553) (lf 7305658333195195957270) (lf 3211553) (lf 3211553))) (node (node (lf 8486322024707362447494) (lf 1144040758115811430) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893214411) (lf 9371756733043346669614) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 8559982881516640485388) (lf 1941675) (lf 1941675)) (node (lf 3260753) (lf 8560262112390119358490) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 11543814188) (lf 8117423173124600873008) (lf 1646727)) (node (lf 62125695672361) (lf 138546787287068) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 8264979114614571089974) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 7305658328797149446158) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1144008871808172037) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 131953610063926) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725987057741) (lf 9371909871923351961676) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204243271902) (lf 7969786154746709934100) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 51129237069845) (lf 1080966172666970119) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 6715425585324827770924) (lf 1564833) (lf 1564833)) (node (lf 15906414757) (lf 792724802137096230) (lf 15906414757) (lf 15906414757)) (node (lf 3457325) (lf 891795194960723990) (lf 3457325) (lf 3457325))) (node (node (lf 15637749927) (lf 13690830876) (lf 15637749927) (lf 15637749927)) (node (lf 100344237589254090412032012) (lf 8486421103894734667822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2072813) (lf 7010510422517748121612) (lf 2072813) (lf 2072813)) (node (lf 3277151) (lf 7305703374689027883040) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 8117459193125526880288) (lf 548883)) (node (lf 26941055082509) (lf 1008901980485435420) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534031) (lf 9298276001523035996206) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718439) (lf 8117423153333391573004) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 14362001413) (lf 972878680488017976) (lf 11476787339)) (node (lf 3959857203) (lf 98967589650476) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 9298167919530025418806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 6789077440436839301140) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966046916740) (lf 1116988374025961518) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 138552156323916) (lf 12416622761) (lf 12416622761)) (node (lf 15101321423) (lf 1080981565829988436) (lf 15101321423) (lf 15101321423)) (node (lf 3482023) (lf 891794095449096212) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1135020364117164037) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 8855274919476792344620) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108013067185733798) (lf 6051198665889813790732) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3178809) (lf 8117306067439661121562) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 891802891542118436) (lf 7158066364012550996100)) (node (lf 1433647) (lf 100061195714588) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 8855274923874838855732) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990184) (lf 6124985643284297842702) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891648401540) (lf 17046683653) (lf 8191246189211708604484) (lf 918828891648401540)) (node (lf 11363716797751741530148) (lf 112161863598126) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622509721) (lf 9298086856935755857978) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643491687329514818043960) (lf 6125039689778361270292) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 123159664394326) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 8855473100950141190230) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 8117261029244364079126) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 1117010364258517078) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 8486511174787770613804) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 7969669056758351577100) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 855768596964950042) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 112155286536197) (lf 8117423167627042734118) (lf 1630343)) (node (lf 96218744414351) (lf 112155823800348) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 8855446060660679245876) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 6493947546356924235790) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 94563637493765) (lf 8191345279398627213400) (lf 3288473613)) (node (lf 31339772698647) (lf 126455917625396) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967005387) (lf 9372062984415078187066) (lf 14967005387) (lf 14967005387)) (node (lf 1007675) (lf 8117306064141126238228) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 1135007170581987382) (lf 14563942553) (lf 14563942553)) (node (lf 12819325111) (lf 139654083887216) (lf 12819325111) (lf 12819325111)) (node (lf 1013431976714764448) (lf 9372081032898448162936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 792716003158392854) (lf 3178789) (lf 3178789))) (node (node (lf 3288670247) (lf 1144046255204073477) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 8855256906177794457646) (lf 13893198019) (lf 13893198019)) (node (lf 130857723052202) (lf 6789122472035066576908) (lf 130857723052202) (lf 130857723052202)) (node (lf 3473749) (lf 6493992592248802672672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646725) (lf 11678031918) (lf 8560172052492199690288) (lf 1646725)) (node (lf 11879702701) (lf 1080981565829988380) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038389123694614) (lf 7600977392753112088630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 8117360104038119899150) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 819750793317302277) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 112162668904506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995575837) (lf 9371954907919625748556) (lf 51132995575837) (lf 51132995575837)) (node (lf 1148553160883421374) (lf 7010591491709087449108) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 51129505521677) (lf 1144016568860000314) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515681) (lf 8486313016404165951532) (lf 1515681) (lf 1515681)) (node (lf 134155989450916) (lf 990888681689284656) (lf 134155989450916) (lf 134155989450916)) (node (lf 3457327) (lf 1044917583902015510) (lf 3457327) (lf 3457327))) (node (node (lf 15637815465) (lf 15033171996) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 8486430111093989425198) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 6789194529629104635916) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 8560081971703559094304) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1044923081460154400) (lf 1204357)) (node (lf 11068532857727317475340) (lf 837768490630152220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 113813078204559) (lf 7527091336166825705524) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 8117459182130410602508) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 15435874309) (lf 8191345261806441168952) (lf 1155085)) (node (lf 12550840499) (lf 113261241024556) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 9372026953419035902006) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 8117243013746342936596) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517546404981246148614) (lf 1144009971319816197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 123159127523406) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 1144037459110920276) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 990873288056635412) (lf 3178761) (lf 3178761))) (node (node (lf 801734203301724323) (lf 123154228576340) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7896134315035445444742) (lf 9371864818334892130348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145191) (lf 7010429357724455305228) (lf 16175145191) (lf 16175145191)) (node (lf 3309881) (lf 8117315074638915878938) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3383707) (lf 7305703377987562766374) (lf 565253)) (node (lf 34637770711055) (lf 1080963973643681820) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901283135817486237712) (lf 8265060178308352278580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124957360) (lf 666610815545278478) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 113811198713999) (lf 783720902088310828) (lf 990900775847329862) (lf 113811198713999)) (node (lf 12148170917) (lf 123156980039726) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930329) (lf 1080966172667183162) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 7305631310497920057364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972893717) (lf 927841587722567734) (lf 5972893717) (lf 5972893717)) (node (lf 2072763) (lf 139652339056726) (lf 2072763) (lf 2072763)) (node (lf 53332555735073) (lf 9372026971011221946454) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227927) (lf 6789122477532624715798) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1080987064797626464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 9298194935630231552044) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 6125012663782550487052) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 8117450182627737239578) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335879) (lf 126452763508764) (lf 7010591507102250238000) (lf 335879)) (node (lf 7010555477762724118670) (lf 1008919572671741980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 9372026952319524274228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 8117261024846317568014) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1080958476085460997) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122060556353690) (lf 9150512914241415659596) (lf 122060556353690) (lf 122060556353690)) (node (lf 16980484317) (lf 7305658332095684329492) (lf 16980484317) (lf 16980484317))) (node (node (lf 32437539397643) (lf 927843786745823290) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325175) (lf 6641611587432091074604) (lf 17114325175) (lf 17114325175)) (node (lf 123709823844512) (lf 675621314609987604) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309861) (lf 828744800177422358) (lf 3309861) (lf 3309861))) (node (node (lf 3825541157) (lf 1144050653720461432) (lf 3825541157) (lf 3825541157)) (node (lf 1663115) (lf 837765193840148526) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 720652911562194956) (lf 7584194605) (lf 7584194605)) (node (lf 3408215) (lf 8117306070738196004896) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384601) (lf 12080701492) (lf 999895880608383024) (lf 1384601)) (node (lf 11879702673) (lf 1035951066443415580) (lf 11879702673) (lf 11879702673)) (node (lf 135804653084887) (lf 9298086854736732602422) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 8117423154432903200782) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 918829990421299246) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 9372026965513663807564) (lf 16980386013) (lf 16980386013)) (node (lf 8523817073) (lf 8117396136133673811988) (lf 8523817073) (lf 8523817073))) (node (node (lf 10478164982626875768844) (lf 1008918475643289676) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 7600878308063751618604) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 990910671921840216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 6051252716781923729434) (lf 3244337) (lf 3244337))) (node (node (lf 3959791659) (lf 16912449564) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 1080959575597416494) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 7969786150348663422988) (lf 7584211023) (lf 7584211023)) (node (lf 3457383) (lf 8117396142730743578656) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p29279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c2c0522b8132030a914c05100aa098a913cb250a1e2cf2912c6750b561b1a368c6d100ae1252145c28b23ed43fe33a90ff0ae1488e34c84970cb21b2a910c60b0c063052368c699092a125c1c383a08d9f1b3c32b86d0a43f47442af521d9c2e3c2c0b99008a3a312f48e8521b82ce05cc6e55219829a052c36552178c260f3c217520fa41e00c407f81cb05f5485690a817502ee36aa90acf2902e638aa909cec11c66103c75f52119bb23af40bc90089e373c84722840f1e35483e029805505f5394e7298d8502da38ca78acf151f7e05b470d520d808e4772905c34f06962562903c8c7117e0d2c46651ed8ac2181c348920691b7236c46388bf119a15843038691037608048f65209879a45f2903c1bb0b011e8e09e91548e3b1c743d152058cb211ec36542078512081c11a52038d2a4792900c78b0edf20443b751ff9f063ae40b68dd4a3fb184c21850ef840243ba7c0cf811ba605b475b51fb8b461a5c8f151f98442175a8fbc6130c7947d63078638a3b7010c02291daa3e70abc33151d98cee47628f8c6d704020d2c19251ef8082011413d8203046947b62c091c1064947ae2e9863ca3d31ddc3d45117a22e19528ecc043008a0a748ec51cfa39e019a8f3c31506ae0bca8f2c6110de1478e3078594a3c31a6425a86c6a3bf185414086388ffb0c5434d86c88f931ff441287c8a3bb19d42d58570a3b70c6c16751d9862a0b3a8ebc6030afd1c8e40f872300cd110622091b1a362019a8eac1d922a9474e0a580848e7720ac39d51d1897e021240ac833102a19520c2c1852387470c39f4737905a1cda8e7c72b0e414736078811ca39709cc18491c98f361dfa8e3c397164947163448691194530ae14b829b18551e4e4128792902f209440b86548f0f20cc3c3472f90561cba8e1c81f0ea147063ff87a8a37f0d2c65151698d1e11c48b4857e8e5720b439551bd85024492075c15701d602128ddc5ab0c6d46e62da8636a36f1cac416873ca36b1f4422f51b3a1e61e42392c0670e4a1f9a8d8c723103e1f323adc81f0eb546be140837ca35b0a3c1468084865307fc19451ab84f646a630a8264a34f04dc0a28472a303187c8c048058d3a185c37847e1904a1f8220dc5ff086e1724402841a8f971fdc3e551a58f661eaa8d1c27704c946863ca87ff90221ffa8b3c5c922ce1ea28b2c6d7069a45928cfd10b105d45ae2b0916aa33b03940615109872e15fa278c4f10bca0284884519b82d605d47555199854a0d5c19c51978e4a019a873c5d5041e084487351958ea21e6e40f879a900b201441987c68fd31fa43cfc7f10f3d464e1b286f48e3b1c743b451918bd618da24dc6110935463e30a863c900f201c2e4518d8c221bba8c5c5ed230b0f648c251738cc20aac156917309c920c626f866106711c5638a8830a31301f4040818ca30f184c31b44c58c221bd2097c0ff025d130626080810989126e1ad86f4892b126c32e8494a30b184c2eb43db87b60f5c01b45838ac2160a8c1c69f0ddd46061b286f086cf0d9c378517f83de07a42b948038e3a200c2e447738b92090440288330ee545f636d917b8b9220bc41f8802a2f31f143fb8770a2ef0f7c8b95175813a05848b9c3dd006d45c61ea83d1006d457e8b788428f8720443e1483d8bbe10dc1e680a107e11e9633c85ef0ae51de68af883c8e2f15843d287a90e2a1c5c3b987fb100e091c2c184150b911c6e38d87788eeb1dd48b7c8250ff945b60fe826d048145ae1cb8582a2d31ffc40887e2a2cf2044403516585360c92196c20105360cb28b1c14d025145862228470a10f18bc3149086a2bf20fc417477790221dda8aec6d504020d3c12386e70eee2044422515b8192031c0158079025545660e4861b0399455e02a81c90c3644a28aac30900ce1e74392c80b0e49454e154866302060bd2057c041045602ba8a8c44709bd453e06a8182a29b03f407d8662a29704a4353812aa293185405b80af0bd6024c10685d6a28f0a7417a411180860a741548110a1c71a9487151458cbe1984249447988f211fc33151438a8618bc220448d8b1a0f0c24651418b1e175a806d00d075a0eac807500da02a0ecc806513f8332084a89ec2070bad3f560eb81dd1fa9123602a848ca27703e4088513983c60c1289bc0f902a2044289ac2030bee44ce1e985d6891b073401a83a2891312342448662a263015c1e18084a03f18ac317901ea25f08bc895512d86620592895c041015d1d664168758a24f0154893512983d201540c981cca24f07340108084a24b01540f581ce8f6f20ac3db51238d2a448630f83610de1447e18e831f0109447633686d50d16111488dd11b0db620bc38e87a310260c942e28654a23716f42e091198caa0c9488bc817104a1e9a88ac0f7022d43ee28b90faa2271db43e090f10b8e0fca888c07909851c663e285c90e322022887c445094211c2876c44721da1394886c3dd0741442e41f87a2a21310d41e683f0a1cb439427250f18bca43c2883c10d08bd441639f881f0e65440e3538662a2030f4c27150ff878a1b1a87ec4470a4243ee1ec84dca1f3111c29090f787b2139287ac84121e720cc3d250f18142087a877c297064943b61ec844709c943ae14d832aa1d320fc41e50e789c64396226844f006d438e30d81c70b31438635086f6a1bf14241e683970835) (ReplayFast.packedGroup 6 0x4bee0f09196a5f319b4958518186ca082c8c0865f06714bde3369258a5eb0a941b192ed25dd34ee10583389a47348c68b84ab1a75348e25484a11a454b6e34d92daa5e703fc09552f1996a10d465652ef8d420d8c37852ed8ba60ce2975c2a50cc54b6e33b92daa5d30684973c38b0af14b9603c8112a5c70434547464d8c9a1b9a1b3c6a10c3e0d9a970c3150ce61b2a96fc683102d4b7615381ca8b83170419552db861e1b2a96cc5c10db54b5e1018264a5ab19f433152d38406175a5cdc5e117354b46620843518894b3e38a86daa59b0ccc33152cb8efe1e6c18547d38fa62102964c4b5256d4b1e3518662a50319d494052c58cde4962961c59b23d94b061a486f2a57f1a5437952778cea49da95ec66f0cda312295dc60b18254ae634b92aca56f1a6495652b58cde1b6a959c69525594ac62f086daa5330a6c94c52af8946116a956c67706361b2a955c6910d2634da954cb57254f1bf45a152a5828e04a2951c1b10ae52e6e2f18b9aa5431a448d0c1bb23da468416e529f8ac21a4440b4d538dfa1c1c6a94d479a8e1c1c37c8d4a9a8f354c37e8d46a53b199c3368d22a5371c9c4175299852a30da193c29b064d4a5e0a6812ca52b1e3c32a529383da073a948c07b00fe0632947c59b0ae50cde19b85d6a393472413a42318462175a946c14902514a2e0d891b18be615e214fc29f0cc510fe8d8843ea513025c0645287812244aa8f3c3d323cd4a1627e855aa5031a5c9404385870a0e4a941c69d0c2e1bba3e6c5a10d911ece3d987cca503168493ac5930b2e172c30d917f24ea072293fc6730d2e16842f782870ae60d141a1831d24fb065c0d9527b821a118c36d92798fb220e293bc6970b421b1c364849f063a11c41ca85930b2e172c8ac9275832615ca939c381073d492e281924aa4e3185c34e83c10792164a937c4bd0b4e1b1a936c7b5071d49ae0f781c8a4d317bc33c86e090431f7441050ff8b6243fa1c8c5f1072215c2928c5ef24a1499e04a80c0a4cb19cc14383c90d9545f61e6917ca4c7052c094526183f216e2104c26504ce08240e6525f8f061c8292ec2af005a059292dc0950191436e390878304e5428e35986af2145427686d909ca4b3178c36d52579f661ac47e75255823e494e39d8712a4a319e42b8524f8d3212ec926c6750d95492e2fa86e0a493025406152478b9a1b82922c3cf0851490e30f92418d2a1bba13fc27f04fa021291cc49f0d9d48de30f9182a45b0d8490dc61f0de9483e2fa85010dc120ae21a882aa40f1a7c89052058c3a460a86dc6b121b5479e27e84dca3af187428f86eea2fb1b4c100917ca2ab078c8aa42878ce61b22142c287050a02128e6c0ff025145b6390878304e945a628a844709b945760fb85b8a2b71a548a4c61d0ddd450e07280c688571744215512d87020e8a46dd20711b51c5e3068716a237013c91c441b879a106a884c6d3223543be0289236a1db0aa490750eb8ac245a286fc041229121263479108907f182c8ae48338772450a416c05721d920ae30290de904b158491648238cba481240fc1752435207636b90ee9037012c8e648198ac2475a103c5ed040d204615291e686531b5c194480f8c0245b2405c05322b50cb61a5832c8ff3023c896410f8076043a2bfc5610afd06a601e81a8835700f40d541a7807a069a1c7c03f071d029e01c80a6814700e405140a58072029208fc04b023d0476025811c8243012c090411b8096046a05dc049017502f602480bc837f01340df41bd809a06f23fbc6d721d50e6602783988b0315842c0476b90661daa3e9c8330fa51c9e41f87268fbb20fc3fc47cf907e1f7200dc80b00351d9640587648ebb202c3ae478190161e0239ac80b0e691eee40587ce8f73202c3dd4763903e1d8a39fc81f0e7d1ece40f87b88f1f1ecc3c7474b8f661d2a3f2c7f70fc91f663fb87d88f8b1fdc3e247498fee1d22403c811100d1fc6408880e8fd720944114789904a1e223eac8250fa91ec63d887ea8f7b1ec43de47af8fe21eba3c1c7f10f051d9e3f887668ebf1fc43af48138fe221223dac82d0f691c4641587108fdb20ac3f647ad90561eb23b0c82b0ec1195640e86549013206c32a472990321952393c8130ca9172640485c880cf1ca403347218e4e019a38fc72100cd1c4e38f806680371c4c00d47ab8f561ecc91fc8470dcd0c9636b8324864f1b5c193432b8dae0caa36dc6d30db51b9e36a86e6a21b015c886522b80a248aa145c5ed0515458e0299162a3b719dc8ed519d80a2467291ec5eb23ed46ae10191aaa327187c8c9514b80a6452a8abc1e922ad456602a9158815f03a4057412f80a604ba89bc043226d12360f7848ca277010c89d523b811e44ba0e4c0550391072e02a81ca839b01540e641d180aa07421d1c05707450e9e02b83a68743015c1d0439f80ae0e7a1d2c0570749073e02a81ce816b010405a40b1808202c208bc043022d044e0218112818b014406240c980a2032288ac043222904ae029812a825b014c09640c780a2031a060c0510181030e02880c28167010405940b7808202da08ac043022904a602981288233010c08c41b3808a06ca1c9c047072547762f391dca3df17b48f747118e22006a91cc3ad088148de0608097246b02642eb523387460e1c33152319b5e3a4c0b68f2ca45f11242258036a45b)) (q (ReplayFast.packedGroup 6 0x124e24a86991046124a871c61f0bad099e98f80f32209097e13385d304bd091630082449a9f328460c90e31a9d514ea29945b1655517e27084e3088e14a2a2dd45328b613e45a34d498dfe3522a2ec44f09b9516ea2989f6a8b31c1454054578be2101aa1fc2a506ae50faa29d45309d613b44ff545581c64922a29cb3309e627caa28c4470a461372a27c281235151361869146a897053c08982e701fa138aa24c02f006611340b284e2a88f196c17a544581ce510e047912aa88338640bc8f0ca87f0c5417a50c7a18e29a427a8a58a18f13ec27c8ce29d1f3a3c867840f218d1f9e8cb87e7095d50f61c987ef070610a2a1dc08300fe130a9e1c30727861e5a9f9c39f27e60e8a998c1072661006600c81a8a83f0dfca0f5439832206f2a11c03f0766465a8e7c549030d02260b6808901b2473ca1154378aa6055c2655105a20a046a9aec0310392072c154935ca86b161c0e586150b7150ce015912aa86305643628320a85f0f0c1d153afa75e06caa16c3fb016150ae0ac86c50792131a9e2d3c5030550a607380b0a84f19d49a8542581ce44aa96ac29d25a91fbe1c083bf072514b61e284c28a27034c208852d017a1fbc289542381b20f94052542181120292a0fc3ad073150765a48b470df22d120c2c135030a0472a0dc13703ce046c18494198f3e1d0aa0bcb43282b2d4c3838b548e6303341f284110e61504e2f38638a8234d4409542e985d20bbc331540f87820e7aa06cb5328171be45aa5409811a0384058540781ee04aaa02c1f5226122f645e88b90109500e30e86f4a7bb03e49ee5401803a009404253ffa29a044a21ec3ad081a10f29fec07900fa132a9fdc8150ff6160a9fcc3fb07254fde34c869707454fd61c0912d073e4fce30c8594a7e3024404985d68fd312049f644b189621fa418553a783d24e9a9f7c07b010602cc0178392a7db0534979520581c244aa37bc61d0ded149e2939204883f179c8c34255883e10942eb424d849a09542eb53eb80fe02042c685b8a21b0f0c2c6910ca7d30534240812aa7cf01349f2c7210f3e0c129f1c48b020604aa8b1c0ff22c54f860ef82d506094f7e1d283a700fa00bc06253dd82a6044a9edc423073d444603e9110a7b314a41ec84e2a7af072c01680c0a7ab07e40f98572800b1ee48cb800507314ea606d93a885970b2c9da53d3940227b41a789e6a7a304cc078811a802b00540d353cf81c2023406053cd828e03dc08953bfa77e044a9e5c74102394f260a78118a78f03e408b472f8e5e02ea9e2c74d27871cec08d443f881a10fa9e0d10b0f094efe01580b0a77b04d408e53bb81b645b29dcc0b1005604529dbc1f504694ed60a88118a7531c8c9d453b3901a18c2951c50f163d1c9633e92a2895b1c9425653b18b96173c13253af8be615c29d6c3c1098d4eae1ec842ea7531d440c3532f83da07328a5d14b265e04a29d3c19303654e96074912aa7470a9435282f4a74316649358592a73f15e40fa8570a7131a549c4539d81c6499a9cdc3d309fa13828b9c66122e54e662ea820f042243921bdc63f06f61b3a9cbc12909294e5630785a30c6d4e4e3089388a7231a6c17a538f8d9e12f425f8641a35a18fe32085cb0c7d21262b08848a71b0524095538b8cc2133426c90e706714e261ad86f0a70f1a7c37947dd8fba20ba9c2c519257d4e0e1ad86f2a7030d6c95f517389ca0f7c8b9537f888e124a9bec69b25d54dee28a9150a6f3072c179537787b210a29bac51523cd028e06b827101461cac3be53738b3e183c31b53718c22460a9b7c51f25054b8634d92e0a6db147c8ad536b8a321bba9b4c5a10d990b262f385ab0ae60b24367536785fa127c3655365872e43aa9b1c29d0cc54d860ff8324a6bf07fc501535d8d4a198a9adc19303914d662f88400a54717cc9515357a6aa0534095916308f60ba491753558202040c917c6bf0d72198a091c0310056048c91753538566069a9a8c1030202198a9a7c08d01c244ac058932901820f3c31092d2a69b186c13041c3806200b407181490182070c09444098b961744202440388121734201473987fe0fe42eb410f821e0c143cf8738a69700e406c8712a6930f242bc933b8bce4cea218c67d0af110ae2158430a68f013c0258f708eaf185c37b41bf837e1d5a9a2c5b9268701fc2645341823600540de533f8b96174420352d38bee4b4a99ec15709914cee36285b8a6730a7403353378d421bca99ac6a50c36071c2ca42f983be00f40258137232d0bc617c865f05e14cce3ff8728837f1d840df5331820a198a173c0f902250b8e17382e30cc54cbe17586628fdf1cd43f7532d811e02c2398c087017a02943958730a6570e041c95329811a038406147bd87b64c22033c69b05e5005e8cb80670e821ef408f801707314c9e2238496a64b445c40e532385364422990c0d1019e3fc298fc08b01794c7606e80d31cc5312e6258c630ce234aa625c6690cd6312a917d22f092d49ee337927aa25b0efc896531b8322069a98cc571072244b2881c2a522054c5e0a98118a62b055c261807d03190a66050817e83470a640d182baa62712840869311888a117a987c0e7016d4c360a4812ca617038c0634737821e1cdc39e53098c32175a983c579034243c2982c60b0dcd4c0e3c482b8a6030a5497fc10d05714bf62228295253d) (ReplayFast.packedGroup 6 0x24c27155679932559c64a5569a98e18f2ab3c52326e155962f486e08653467c194517b8ac218148bd5563857e198a863c4470a46139267ad0c719ea13dc5415561a8a217448c1555f8426175a37bc5250ded55760ad90f88f7f1efc1f954898c1e52223b9c5610c0e06ec3b954898b3e52242b8555b817e097aaacc1bb0b05553636b90f32a994a8e9518b36a26b185489a54938c2a524aaabc3c50995555632c849c8893125c24a84490741485e90b923caaa719e42bc55518d3e553e29186f2a29314948a451838a46460aaa6d5351029552e2cf863a879f17ac1e7528f834219e4947473781e204cc39b5253a4a60472aa4c1b505260bda38cc6170b250fb638c83ecaa8f19e4aa2c5ef0af111e623c84c0aa87011c0228578aa830e5c2584453888a114aa9fc193046954f62f584fd08970f4c203412789ea13e452e4109824e112c08453358b3e4cd296fc56125bd54ee9f880b4aa3b442ca9a42a38546198a3f3c29b0cda54721dec3bd0fcd0a8e15082a2aa7319b43699537888a424aa9ac5c50ca20c92a99c3d909c15476222951caa6312d4366c699264d19de34d8677061e1b32a97c675294d54b632c84e2aa5705b46f1552989b24baaa93c10d126d5496310842eaa470ed43f355218d2e164aa8fc3cd100d45f62f0860d22f954763499108aa37015402b8598aa3306f43b28740a6471a1c99155178106072aa8ac1bb101d544e0c982f6aa23064c0e5550f8bf616743418580aa1b1a7c9bf550b8be615d239bc7370235542601d803f08c5541e3c285610d1e1c9a849c561212554168a68116aa070f6428b84e0a3e700cc01a91f2aa031f643c654ff886e0fb2a7ed33102c953ee3ff8848a9f31a0c2bf401b80361d02a7bc7d9101153d62b08605100d53ce2238662a9e314549bf54ef8c0a200aa76c2a9006d4abe22292aea9d7442c3e841138056044aa74c6210851539e1c58462a5a7059c7da50938d1e205a3bac2410eea1602392c6170d3a1652229c4a308bd11461e283928707114c22890928363080c1c185f704064a2c0d892d2870717cc94583830e49539628c939aa9c700bc01981648e4b4a2c39283c707250f3e1e78406a26717ac89950918fde15d2834c41120d13e8e05085e5043937e67748fa302da37e277cc5e5100d114e849845308ae4242228cef908a23bf2a70c2d71fc1537e5ac84a31679537632e84e4a9b72d3c57981bb15890ff67788fa902da38021fbc3f707fa175aa6cc5610e4d535e7d88e0902d23feaa6acfb51ffe05a470654d3a7e202c21c1c3830bad531e07480b6a98b172c2e88400a43b5314a638175243953462d094cf8d2e1652a66d4a7295a0e4aa65c6750b424a04a64c5730aee0efc1c085f107254876a63816f1f05484690e921102ea05dc6cf54c79d4e05ac75c54c59fe63bc40b38fa8a9873bfc7da816d1c1953060a98114a97f07b40e554bd84c2097c3109248a9770534095534d838e4d3204ec09d011e101a849d09b1dfe1154849539f8fde15c41e1939e906320c42ea84e0a5c74b8c62f54b989464192a5bc6610666138aa5ac02f018552ce2dc8572a9630e4c9cfd39f0b7215c2a57c4c7029a056417854ada94e020c1e394aca2ff45fc0e554ad836615caa55c5df043952a62f982270ae615e41e3915c8fcb4e648b9833888ef1a4c2b083970962202416d87e508ed529e2bc939f0365529604780b4a9470a24a50c5ed0c79527e100829b03761e5616e82410eee1e52a4ec14b025548de28e9236a2ef09ac31f42a38cc20a8c8bb84e4866f0f6419b549b87be00daa4cc44d07ba1372a4bc6130a2e10baa4ac6950de1524e10185ed0bad51ee1e1839ea6eb111c9ba53fb8b96195c3785361852e4d829f0c1f728f512c62b093fa875f05142584003875e000a9e1c1372785043e09e810ea467015c919441b8bba106a0c2c0f303094d2609a93e08a27022c28942c98cee0b22091c07302454d160fc9348a6330f249a250a38be24c6284ed0a32139523e14d948ea91b185ca46543583de50d29fac3bf27e951261ee9448a6a7077c9a9533b87924cea937c69724dd4a1628b92849aa71c246a95407878a131a419c0df1065051e0a39406a86307e4a1853f9878a4fe298dc1d526354ce618793389093181442453738bce4dca990c4f925ed4c7606993209737037c98e48258bb62e6a40dc68910492066099881a90231a2440c477b8d362042196c6d706591cbe06882730e5e1dea2cbc0e10b2d48160469204a6b707a49ad5491829e0b9a3abc69d0ead4a2e33e928aa4e70efc93951578326455aa47c1ff069a0c92a46c69d27414b4e96983f70469522e34a918c872316b41c854898fde164aa43c5ab290b19d43fe54838d4a1662a40c3c9099551fe0f881b2a8fb20543c882dc85970544165547ba35a16e2165c2cb27fd165e04693290c42030200bc62124cd001635185968007013c2358017000a000c3a0811ea8f319d42b9420d841a097491a54778b9a10baa3ac0e9288551ce0729266a8e3055c0c6546f80520e4aa36c7810ea551ae0a993ff0cfa4c5a04dc09d0136175aa34c613079e17ac2eb5467a7820ae2a32d0e502c200da8d9c29b05c246cc19254638d3e479290bc5eb079e485ca30c24d28b7039487743ed879a0fb298fc6732495441695a82952535208e32c865d0d95))) (q (q (ReplayFast.packedGroup 6 0x351215cc2b91995114e334845285730ae419f8b471afa302c3ab82b909361b4c19d86870e0a55449734c0b85720cf419d8d7d0a464c0441a91b50da61a1c33486db23c616f45ba8a09175a0a5460553018cd21e2456a8d3513ed4b9e62b8a81052a13e453f51a38c3e468a8f1d2c52642289a8dac4f913ed30366068c0ea12301e41484d7d85720cfcace4d49aa1e34ba69ac2ff260132266a38d491a9930fe0aa818c94771bfc5a148278df22d1a3fbc59f0c1e179c9d091e326b64242341d303106911de265849885730ae43df8477187e32644028c930d062bfcaa88c89088a128c51d86790bde49a41a2920f0686139c5c28c79104e309215cc47715fe1fdc1a1955124d2139c402829b0d0e1b5c33489f715aa0bfc08682b90f1a1f646978561236a2cda53fcd411a624b9c62b47f788ee17bc33c8687187e2bfc54287f71a6a11142519269068a0d0c90784e71776316467b882783fe043441347f7987e11dc5428a7f1a9619e457f829b0cd249a41a28343241e139c5dd8c5919ee07fc17f810d05721e2c3c287c3221620f46be87f6a4eb15c43f79274a5cf04342b091b4a58f158494a4d7daaba342261fca7f0f7e30fc37f8c9498ab111c9634c4d8cb2137261fca7f15fe11dc334829b0dfe0d141a18bb918ae2a04a4782ff021a519a53fcc3f26e611dc1a1862515fe1b5c3df8d0714fe31e46128c932ace28ec27b82970ac21a0c6448c0b821a46d253fc66908ee2bfc61f937306861b5c343829b15aa0bfc9348c4309ce29fc6088c0b142e518c2b0810d236a300253fc29b0696207453f87a6987f1efc23b85e906862bfc61f8c251476043433c926909ce310c9738bd4987f1a0423b834526e60d0c57f866905360d3461f8c550d56130436b8669189a2dd422284a303fe35f261fcaff069a0a6c3408477068a4dcc3348c3f18ab0bfc6218a7f0f4e4d8440e8b6494ff1e243c982b905ba043453f81bb142d310e2f4918e987f19e468383450bd20d0c36b8c55187e2dd451385610c0607fca4787a90ede3be48788c43034243e42b985790b5a538c1c9559f83761e9c3c982dcab27210c373558f80620592665c7bf15d511de665847715fd30363828c0c88ef1efc57595932b1e2d1c33486d7053611dc3828b4288ef131440285070a4a2d0459b8b1f088a181423b55938f7e567cac7834d1a9a34d46a38445069a0d2c608829b0dae19a4ad08d45212620d4ac955a18bce167c8ef5593950a13e499086db1776178489a8cf6ab1f2d1caa887bf2b260d345a44ccfab1e333aac8d591199d42be22384e5215e4542665c7bf199656745758b472aa227dc27c87e7166d567eac98c96ab331a1cacc559d968e566e37c8b48ab3306ec8f686b105b94b66879871525b20c92acbc59d065a47048f650af87a61412853c4f90fcd428e3d3832c99971aac6678a4d09f2565c665959919a255442608cc3088a128c38290af199a14148f284c50cae141c2928cb30c0a0e5c87590a70b36428aaccc6f9199d565e66788052b21565612f81ef0411552e2f3954a9a8f1aac3828d469af30dd46bc55938df23262ac8c6f919a1563e3828cccab171b5c0ff8ef9879a3be2ac4d54d108155f68b1849caaf707bc0e7550f8376543aaa7c7d908bd54762739268a95b053c0c654a78d4e0d7caa747bf8f7e0d14abe53d5811e50a28bfc29705751efe9ea87bf0dfe529cabe85ef0cf21efc31286ab295a54748bf9268aa3b55f419f8cd0a95b17bc33c9103241e562a9ead4a70f7e1bfcabe85ef0cf21b5c19187bf0c4a19a4355957b2b12562c93484e722fe2eec62c8cf71a6a07fc0868297088a128c342845f104e46d43e883492a3945fe1af86a12242201437984cd0cc60aa415394ad22fe01fc9ea812b05e156366bf91b4ab171a9c2238663054e53341ee94e3218e2d22ac4cd072af955eeabe85ef0cf21efc31286ab150a0d7c3509149241e55444028a5f14b213045398a7f273e10dc1cb84a32179529e1a1957c9ad70cfc57f47bfaaf61efc5a14d078cf2483a3dfd57d067e2bfcabe8343068a0cfcac484e70a021b74abe85e90d021b5435589f70f7e130468384a315aa043414b91b51ad6045c01980312999209e050866908be1f5c3ed87d90ede1d2c41390f11f4605fc0d0826b030215cc1be859b05fa1ada683d57d0bd2313408692e7231e30023dfc9f72afa17a436a86a7088e522433182a9054e529ca66838b005e059487c8b11154a2d0458f80a10bca07fc1e68d070f7d5626934957ca31f0a048c7557bab12352c1af957aab1355d45a455878d0a46d2973c2970cd20d3c40e87a70faa1e2415c82bb0d6606849738464ab0b43c4974845aa207111c8815583813605928dac669088a128c39391b4aaff0a7418682f2aafb2d1c37c957d2afd560630683cd100555fe37c87052af62d226becd7d22310ca619492f6aaf71a84abd557d86be2d22abdcb4923ca2d0aabcc28104bd52ce08694b2a9df1984a7683dd09c952ce41a87d508bd526ea4c949b09b9341e2b094ee8b07180c2c14ce999d2341c5d6883d1a6134be3348c551a5e0434229545187a651429a6c20304ee4d32a56c1b3295a52caabbc0e3018555d6350835f23c955b6ab68c3eaae72b5408689f6a9db0a9ca765571aaa2460c198956f8ba2431aab6cc57086e310aab5c0b5294a) (ReplayFast.packedGroup 6 0x1efc16390a326ea13e43f38b3ea31b0b1c6838b5c88e311c438387bf013a4632238c47115ba11c48c691c7057212ac3559451241e14042608657224227a42768d7f0dae2ac4a878ad2a38f11c456e85038a0649a28c6c471058e2b7a33dc1bb1a5e0d2c358947c88e319ec15c870b09561c1c8c6834326460d0c334868705361b5c1688b3d16aa11142f592c1102a1f7c9b88349100a13145a785070a4a471c23853718dae352488c8ac4a58315849608b4ea647148c9b88b54a58319f42cf951ea31b19ec15c8707058e0d0c5ae467b8cf6463404ec09d09f219a428c91e7088619749609322813b1c144fd83d329ca13f430885eb013a101ca2cc63d29464e928c6c67b0e0a0b1c9ba90a309f22cfc3f3834b16ae352456350a3858e2802544c34b158d19eeab9867b0886552a33dd5730a3219a433d9573250648b48f3865d231a516250ec29b0dae29ec22294e50a32056c941922d1512428c50e55738cf655be1638b5caacf0d2c3f354598d0e0a6c36b9458aabb158488c554b8a32479aa9ad1f1180553269ad94c8aa3f1a7430b87190ae216542b9927326b60d8437b550f86964462925c519245919ee33d924aaa1b013c0258474a9d70d2c56054dd969e565c56254b98bde550aa28c50128a152ae2cf857487db0f341f647f78b361fda5e7c34b179d451634f8663093a4514a44c14d26a204a2a33cb4f0b3a2d52a2ccb55169e2b142ce8d2ea3e30a6c8f853a18a3a4dc29cfc2010649081610281c8a677184c21652df8bba2e72923c6091df148862f0951ea42f17b48fb50af87b2145c2724d7ba5d243c26bcc4e909da296a6acc43b187535060fc933a9a67080c30a827b04c10dc61ca8810858f1be416383711665346610a83469a07167442441bf832206fc0d54c518bd247da1b8c701058e0d0c1b8866b24d213fc6234371868a1bfc38082c718a2193c68c8701058e1b5c2f48787174a29a40ff948f0f5219e49078ce306e217e43098ef91a05314637f8701058e314468cc7871a3531461a18701058e0d34343829b0dae1e1c6238ba505fe523c3d3881725be31446658d1898a30db46bc42c7858e1c0415c4b6b8c2646423fbc5e923bd0b1e37c82c70f0f13fc93443f389be138432c9246858f0b1c6bd438d8c12143c37342c78f0e1a1c33482c707e60d041c6834d0e3e2daa3c3c6870cd20b1c1f98341071a0d341bc8281051e0b445b583d90a2e184c94294970aba10a4a3980c107821394017802d0cba1fdc1d143f3858e19a41a6868705360fcc68585ed23ee2dac3c3954d088a31441808a7a9a170c8c1a34b6b90821a1c91386e70c122c921f9c32305120d1a1c6c34d053643ccaa6948f088a2eca163c9ff058e35ec1a68d4315ba0c043c28d3315890c06334829b242d0b1e6bd937506820b1c1b78379261e1c7c4ff8d43162e2ab41c6834d0536523c05087a90f4e35643ff958b0f26342a163c341058e4dd413589ff162e2ab40ff90af291d0b1e6bd8b6b06824dd428a837d058e0af418b8c5507e627fc58b8d4324420c025b5c6e306460b446a183688e3f179c8fb43f3a3ee18fc99d855c871b182c6a04301869a0a6c1808b6b040245943d487a70ffe1e4cacc8ccb177d0c0627b82b10c4a19a41a68687053607fca4780a10bca1ea43d391a50f861dbc3bb87ff0f261fac42390f11f461b9c01e81dd1a160f34ac583f307e215941c680df082206ac31f855d0eb2166c24f877d0d6e09cc1808247009a1c7a685cbfb2b32179c33e8d0b0d465222980c20304c54b9e03d80790641428e84990a2a15f1c747d14d7b8dfe2d526a4c5eb231d350e2f3918e9a8318245fd4d358bda463a697c561266647b2674c7ff23d9333e27c84f514b5303613793a894ff07f41368fa28f7f1efc15c8aea942f55bc8c148278402028413683250e3a52aa1b8d48f03fe1ea43b78fa304d618f215cc371067e0dc42f786790d0e0ae41a487bf0d56209c1b0834324d2483c1a2836d06d6139c51d8a17157e303466786d70536080419287a90f4e1f0c3ff87d519d2352453f4ce98d3a4524674957308a5333e35584c1186a2e546668cc305fe09b4a5c4c0d86e217bc413834305720d841b586ab0f7e19e49078a3b142e49a4273836d069218449808aff2a961584a9a94eb1a5d285e35584c10d0e0ae41a48669149a285c5138a730dae0a6c40e82ff088a128c3d38d7b102d28ee34f8523088e460c9b892830ba24e7c863957d2a19209e4138cd10536209c542837105720d243348343068a31645dd82ff021a519c9b0437185720dc41ad882716910dc615c834914760d841b88ccf25ce30345a382b9069213e438287e71a61303614d8523215e4a0c0ad8c0d065a1ea43d387ff0f2656646a087051a8530063348d3486e30ae451d8361069218448c189f718022bfc36b8b37214e0dc2600cc01181d4c0e100919ea6030ae41a48abf15fe1b5c88c8b36980313e45f187e718014b9ea2c8a829477209cacd8d4c904f209c19f8a3a9a67442c40e4a3b9476209c2f486e305721efc8c78368989b3134370437185720d2435584c11a66128c1b89118a42f0bfc97f511984020a6c3438669088a44628f1c445102d46d630992169b0314941ec94dd22910dc62b08d430c1e552c2cf83711b021ac46bd519f864a35f68cf86da9997183caa54c0b8ac2)) (q (ReplayFast.packedGroup 6 0x178496755018a122ce2952d501164103de07b92a488ef04a423b558d95e20d4456153bb83c64eea8e5c1e3239556160a592f2a3d3181c8f445c18b824ad2abec34d0fcd55ce28e86f2aadf4b9c1be51e38d2619c48f1556986c246baab3c2970cde467a8b5c68f22d5464688591f0854719f422385230d3e0a8a328c6890dcd193e34891908c8b4d842dfd0f507190fd632786450c96194488443ef87ea16fc1f7555d900a072a120c60123da06ec3158240aa9f483c1e985012a5947a61a591f1037647a4120553583f20c82a98c2ab041e0ce2a8fd3f1015d543e70381691ff154062839402a2d718148b554e583de0bc2a6ec671021a0aeaa64c4fb0bc24ad2a4bc67d008a010c167547d8d3a185c38c94c90b2951661af9336a8a30d7ca26476b8ed60872a0fcafd013a2ba29f3c09d15e5327664e809d19a54e960ee82710efe1d6c391800b034d02461e985eb294618f4202809127494e861a4919e832b0654109535f8bd64d361e984fd08014d062e985eb01225162991c09d19a94c461af8804998f142c6635307869e2b1296cccbd058e320a65bc613085131fe65b82c718fd12ae25587bea5830cec57c528fa2be1b9a91bc3d9292d471e37f8d24a22f0cec5834be789424c425eccbd9069a2f9a326c6d50c120f3440387a9108a1934192475d8eba1e723d9c6d50536445c8b2443da83e1ecc21e51bb8df62d4a8c1c709168945f627d917ca2770a441be51198c2a44ca889c3d309c9441631a85d6a18b18449b550a3890213026bfcac504da2ab26bed0e9071935e61448d5b8b5618fa67ec6110b8d33e630e842899d710a4667c3c10745171e2f391ba87e31f5c3e1876f07ea0fc41c585c7260d310e18a869b0d95305614a86711029301e0d087a497f70f4c863476383d6066412481c88e7f1cfc3b1934097e3089c9d34ad3825a04a434c93508dc319cc3704a89845651d251dc14f227520a66eb81791d75205e017802d29991fde05085e522251faeaa7878c8cf71a8ca8245838bd618f2238c7a5274e16520dfc1d5037d0e3e1db838e824701ac091438d8d160e32193c35d26990c06344858285731454a9841b18cde4412093c03d27cd027633482b90e0e1c143df81270a324a0c0d8830109f2492c04e85e10db620d4417910b23e20c9c26283490fce2af2193c29b2a6a54e4609409d8cd2027415c87050e0e1efc09381b1060213e4925851925060a6c19384c506924b643f387910ff633acacc8bea864f33b4ab38bf08603049c15c87070f7e146418084c506922a2427a87e7036227d2180c1b1024e0ae438387bf0a324a0c38286690d0e0a6c36b8a77150e111491685610cf6286a0d8c12705721c1c3df8705013a19a49d095512306333c1a485d1218e056c0d885e11afa0c9a0d8c1272aa20d2415c87070f7e48dc9d0851925061c1404e8cf925822fc2093c2b9058e02740938669036211c42f086db105e442c8f88ac683631fac2f382b921460b1c04e81270cd218541408ccb23ee11c42f086db106e20d43c4830116a22c9c56f85610c0a06c4ac58aae8fd70ae416383a78e0a2d5a15cc81726e61fdc51d85250646205c3f5809d10521414a248ad3057213b425586ab0c22460c26085e7231e0e9c8628b6d06961fac3fb88170c22460c04e85e7231e28ec2928ad310520ae427685050d561304255832328920e9c8628b6d1afe1b5c88c8b3c96db301c60a839717f520a63fb88170fd61b5c28c9283098a0d245b688290fee205c30891830fd62cf25b6c8170bce463c3f58ac495a71fac4ff48178fd61fdc04e86ab102e28ec28c852505721414260870b095635e48668cfd086a343251dc7eb0fee4a0c9168ac506964b045a74829aaba2d3a40bc7eb0fee1a7c8c191210ba2185c863815b29ba2d523f5c7f7013a1aac62682b9095620a430885e923060d0c26092690cf20d1427395690fd62db440b82ff021a4d7c58780a11c164ed46d3481783fe12ac334868705361b5c51d80a115a6356c222881696db2a5c9af8aa28fd720a42f483430fee313415c84ab0cd21a1c14d89e905fe1fac3d391f11886279a51dc09d159920a63fb8c4d05721c2c04e86ab05a235e441486790bde0d0c51d8ad926be2ce2414c7f7189a471a3fbc2c726462d7415c84ab0cd20b1c343829b28a217a41a190a309da11c43fb80a115be0bfc086935f0fd62cfc3a387c102fa13c40ad90f9164d1fde16385e906860d14334868705362dec17f83010fd61e3c3d3882923e21adc3fb8b6c8fd71e243f582b7251e1adaa28c2b90e164dc61638b56a6bf0434180950108a54c8e3c3956ea42b48548138ec702f23792238c09d08e14b0634391f123221ea43588ce8a3230a6cacf91f0989b146427f91910dc2313432b85d126d5464628c85cb0b9a4dac32e84dc902f205c404876d0fb256128b3c20122ce47c2544c09d13dd28763178fa28a0713d43f34471858e2c6204eca8908e21c1c04e87be88e3341c54485030c2211c417f86690d0e27fc18091830f1e2cf441484a30d6e166c8c845038a060ae43858b5505721c2c54484710d0e0a6c36b84ab0d5627eca288501021a13b4260958d1671140e54484710cd2140c9ba8a1d06021e1488591f124962b128e3c2b90e1627ea8c6c20126bd1c6634e871895130b1c8c6870516ae3524544918d0e0e) (ReplayFast.packedGroup 6 0x1c403a8077100a1bd489381c504d108364ab893505fe27720e2c071003a1494061410f8c3e4bba059c9591366277c04e8976814f178cad040a3a762463a04cc70513b10186353867d053a53ca02fc31506f9017633c94b880b70a74186949680b30a5cad340199132143c448400d8dfe22ba004c019071d001e04c85f10132179c7ba80071efa571c02c4007801a00246dd800701320124728804d1eaa07bc2b385691eda3d341f288d5042e3d6c072829080b300340048dbb11c626140508864801b17cc04c4009813217cc02492051ca1001e0248e51000e36ec070805a800f001c10a805905a20124728804d1eaa093c7ad8099001a002402e806100be085c7a693a705620b0c166856f1ec63a847b69139021e1e64050926c80b7001c10a80491ca2023489540078132012472880071b7603840468233014602ca003c0491ca201347aa824f1eb608dc003805b00be09c43be872b014e4d1c7ba81c507c20f949958f6c838b0efc7ba83e51ed9028e0268f55009239441278f5b013217dc2f58f750c5e238a02cc25d041a08540268f55038a44a47a680491ca2093c7ad823700b2016c02e8061014609547a440a3841a02641198dbb042a01347aa80491ca2093c7ad8237000e017c051816902e63ce475093dd1ef215147ba425d841a08540248e51009a3d541278f5b046e016c02e805f04ba3d24adb818684bb083410a804d1eaa07148948f4d009239441278f5b046e016402d805d00c209561a08377274a3d8c15993c91d4108360268f55038a44a47a680491ca2093c7ad8871042e48146dd41c58132179c9a3804d1eaa16347be80491ca2093c7ad862b114d02660248e51009a3d549a3820d01ca026412b825d017e175c8868f7d0c76571c45340998092394410680e11b7603947ad807b009a3d549a380990392073c9ad81990b1e16347a682351efa18ec10b95c711c502660248e51041a01ec03e804d1eaa4d1c04c80491ca20834072804d1eaa071403d93470ba606640e5858d1efa18ecae3891506ae0d7c944896f13b60e7441f868b13690716106807b009a3d549a381c5033210942c881ca838b0124728820d00f601f40268f55268e026612a81c50396450404c80c8884b0124728820d01ca3d6c7b480e11b7601ec0268f55268e174c2ea819921c2072c2c68f7d0c76571c48a89db069e51344b7913d11c64e9c10b8f4c841b0124728804d1eaa4d1c1069517084a43ba1cdc0830736072aa8bc0c5005e00b404b80992282545c1d0420d809239440268f55268e095c10682550185571e3148f74ab8b08ec13853c58c5a0eec86d5159a2b24b5c0e451c3826a4f120c1d1c30305570e35091d6ab8351dc5344d2f8d2234ba1b8c41f0c26166c1b88428ab7f0d7cab95113a226141285bd5bf2172103c85b55bf8832104485955bd86fe0e62a8cd519023556ee1d69196ab730ec48cb418582d20612a10c169284156dea3682709a3b346c3828d1cab6b150c5a255b382920632ad8c6af16a51cbe043872e88c7111423155af82924bcaad6c0e7031956ae11e872eab531efc5fe47658f7e2caa089c11322551d7609b82d72b520c243b2879c860f037c3178272834f0c1c3ae81a6ab53076416b81bcab4f525c49b55a585fe2d4aad1c29b2b4307fc8cf549f8d22181c1a5949ea647327c5a993231a4d347e68f8a71152a13ac5424d1fab42347c27c8d4cab4313cc2768d2cab3f0b149da4bcf979e30e2acdd401225547be8f788f0ab2f07bc0e551af86ba46baa93c68f0b01548607f87f8a6370c1c3ae931aaa370d741be5501aa022d12971d52710d5471e9718d269393277c4f1870713912a4e5498c63021a34aa866d1c70a92151c86651c7a042150c80d51bb8b9e174c31c4d5795261c1454a4d558df246ea6a9d1c71a5132266a38c89168a1c0c5a94c898e0232226a3cd532a02351c3858d549aa72d146a98d56aa031efc68f54778f7e2d120e2c035038a0e82a02c5cb28ed267e3df899e8d071a0c36d47c990561f2442450cb8d2a4daa2dac5b50b6e0212748d0d11d22103c86547578d3e111c3ab52a980de01ac26147f58fea152a8b9c6170d3a546a6f8c06b00de131a600c5a32a411f36022940485cb37c47098e0905ca07b40e441619606058419f8b548eaf014c02b849c82c305843ab8b0325524dd45ab850713f62c4c3e68aef22e619f456c8b2f299220d43c48c010cea2d4a8b9d501114a22a4223910322e6198aa80c6992b2d440e19994f28f9b058458191030eae2d5c33a959682c31d5c5ab81611672142c5a141618eae2c0c5ab87cd16720cec59789fb09f21114336868b02c21b4c08b8ad9021a540427e84d316261784a6488350faa114c22f8b5308d219d49be8aef025e566aa80c9fb15b22cbc0868161022e13e419895008f9b229445485070fca0d5c3e652bd9672143c59047cd96ae2bbc19d8b390a0e4af49cd86d30a1e22a44528b2f162627ec56c8b210fca1114a648295215e0dac41a90930cb2197437c8b4b0f9a2d4aacdcd5f036156668f68b00ab2f1be45a9554b84ee08d2a80c6e51e15534635382a70cc54a9633a92a4a8fb53442f985a126b651e2952c5a128f91d5e581835b2aa24a94a80850716722d0c5978c4d16aa27ec3ab8b4b0cda13e490d93370de62b04577865d0376552c8b58b130ff6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c4a48953038a01cc4a1894b2a722512011c023021e223a062c045008e01d403b82690be616e42ba402380e201dc059810f1136017404c80410046011403a80c5123a244c21b82e5052222fc38487051216245c03981c5073e241c48683971c3a40dc10b907885cb02cc06280991226017448e8269056b1c1448b40c5915a21bc15a80710166026403a88ad052201dc087889b003a0314011804703fa4a0c1d088e305ca0fac3e3907f083241e21f5c041008a363473582171ce90b962f283cd10fa02cc02e843707c6274c4e586d30cde45ec36d42b5856a226c0598437086a14644df42b58a0e01c4059809900ea22b4148860d10fa011c20e82e510de07f43e38d751ae63be441b9073008a40ac43e80431dda0ad402e83eb07d21b6c45947c7816609b445242e58132010c0208021008a36946f48dfd056608f411d82e4883b01c4059809900ea22b4148860d079a043c00e80c510fa01740218041008a011c7418d8d1cd638fc4788e75083a0fac10b82b50f8e4b3c47548ad91720174459870504d222b2478c041008e3a0c1f48d8c9137081c05989d9021e266c44d88370fe201744f185db013224843008045008e1c144ef8977131e10dc134867511e215dc136859b0c6125de103805d13c602cc4ec87050f66277a44dc20710fa02cc4ec89b3040e01744f185db0cde265436d410f9136043a4acc7091215240e73d823b2091235630e8984917302cc452489b8166229439588b926da1c2444d4877813221da45cc72b11721c2438291d7168922e60598045008e01d403b86570d3a16e42bb48938e120e0e3838b52841b0acc7eb40738d2a475c03b8023038a0e84039801f2b7e147425a9396838b0264010802300ee4c44449948c8167011c8ee887d00ba081c059833d038a08344f189df12b223c44358c4b1366178c14a82ff021a13e4341420d90fa02cc19e81c500ba0d6c9c99463100a195c343898311720e0c10688650a090e0e02e89ab0e0e26ba106c07700e6131c03a832100ba010c02386710706083436985e309d61b6c41a870712a626dc97e89cc91730174475870711c91a1e28c849a838b081caba89b301660cf4103957511e221ac4ef805d13c60d5c152887d25c613e499088350faa114c4dd81c51172273a0e2c6a705a2269c0fe805d040e55d44f1866f0132008403a857b0ac2181c0e582f30bce0dd446a81c4816721f41038099004201d4059957512ee179c45c95431366072c4e782072aea0b444d386070ac2196c32b820100ba278c337868705e60dd44e488d580ba081c4f186d3008e47dc9af899b131e178427a92088d0f080402e820713c61b4c023834906da20743d481c523ee4d7c4cd9221131d0716103805d139102ce43e8207016607144a989590bce550c32b90c50e0e2522059c29511aa0bfc343805d040e179caa180b31206195c86282550e0e267a46ac099122e25c48f891c111a9240e04c8045008e258c48185e7117215d41a589a30b3646824d3c20701322484aba88f8932b017410389e309f221aa087c207021d261e4c385430a8e3b024c3cf1d0a923b0a4c2c6a106be1bc24c1c99f138125ce0b981671b8124de10091e8926b25b45a98951013a269a498c043008247fa496c099040207fc45f4915837645aa471d0b71d063a142068e8091a717a431e4893a50614741cf48638c26145c9bb420780ba081c459458f82d23a9a1f3c3e720e5081e37d82070b1e269a42cc0991205163e37c8207008e47744d543718c1e3002103c86310b2220c36c80471126016c37c858f1262081c9af8986840f026448b860b0daa13d42f088b9139a15842f3820711ca07f497b88370ffe491c40389950796145c1b842078132245c02080450512081c11a897103f60d3cab348b98bce22e2449c6f912a5218e42c895100b624b4431882f22160264489885912a2224c4b68d5501320084022804700ea1dec0e586750b4215da449c34f1039218e336886309ea4ac2431c8871aa9216642c8d5501322164489860b06a21a34431882f21d2442c373816105364e7a431c85910c64c8444948598df2234c1a8866d0db2011c47189150536080442c858f26be261c27a85e1233d2166100866d241a17649cf919f234a13d441d8858922b011c8ee897091c71be446986d90082011402382070676220c2c7893111ca4d7c4c384f5258a20dc3ff88d5808a011c2f385751172166c8f689cc91a7026402391dd122d22e602280472955216690685eb11724c8442c48b98bd617b4469489384d2238202fc28106ba017a443c9830f6719d443240998f66026445247b38f66220e02391dc81331cac37d809890e319f418d86c890cb011402385f10af109a6022804704d120fe1a695a28f67026439586f911591df634687b28e570174459463b8d661ac486c4591809649522c7c58f0df21c044e2458f968a1bf44ee456f8bce15e2212cec31bc205b47c640998132448c087438f9d8a54ac7c742698cea46c2087c07700ea01cc03888bc8133043c13480b301320ac4186838e813309a44ef805d13c610948f78098884b043c02e8d18877f179c04c439d82823bf21c7c937053a569a02cc29300b10d9634f932684d3043c44988ad110e0d9c04e888284bb0e5c8b0425592ae02744b941c580ba255a087c8b9021e0d94105861f00e6) (ReplayFast.packedGroup 6 0x22068a694c090974afc1af83490d2a448c95986cb05fa0dcc2ac84e710962204224887a909700ec47b88f50cde0a543414449852a4a821c8c69526da112210dc89f0ac2086c4a18390889312d4432851d0892486456943919146179c308863684371b4c01c803d1096275c2d585e71af225148ef839111de266448f898d0bc607f4ac0876922ee086a43ac8ab10ea24fc44643918cea16ac31f8391119a12fc48e493f927e25162d5841e90eb1bec4558875128716ac45148758df6228c45586750ffa227c4a185e723be21d4440888f86a2223a4a1c897096a1a64912893f8df6228a49dc69929e124e628a8558926b00f401d917e926310ec1f7492d8576480410f49218faa1e24a8486530575247618f86ce922f184ca514913826e0b5443e9419227116d609c813f1d3d007600e85b48547007415147e5803a1f92320c01d0c81243600e94ec92170074a4d4907803a53ba47fc01d28c923f600e93e091f300749cc48f1803a4e2a475c01d271d1ef600e87bc84ff007413f4285803a0a12472c01d243d238600e91d091b7007487348cd803a46b21edc01d07b5231e00e9174917f00748b848b9803a43921f3c01d226100de00e8036810b007404243e387c60f9c83e83e520e90f9e1f483e687c738046fe83e31bf522ce32f86ca915b16ac364488f8376223a452c1d703c6412a44dcbd906a20d3c639488fa2d6457c1c648878c3e185c0e5488386ce557243ec137023502462e980908e3b013c38e40bd82ae02f20f0c0f3238500260f08008907f178c41f43eb852e0faa43bc7bf1a391d760ec875c90df35546a9486b8f7e4b622bac4ed0ae9219634f95be8cd319a4957464f8696193a3d9c6710f65217e1d595bc86cb148c1b248598d3e55ca42ac6a128a11cae1b0872a82130aa4084429f8cfa0a7a003c04b000d1d5e29187568f8f05440a986ce83631b4c0d8412783ba049a3dcc6d5248d1ece14b92fe8ecb19c497f40038272000a39ac4f924f51cb62ee94fe8e57080c8d140eb803a0f240fb80ea8e430b345f8471d81ba56ea009c13301e211bc00993ca8b4b4baca7e458f8eca2d122bbc2fb05e6040ca4e45758ce24c4a255c6ff168912a64548703113911962e585cd085911760eb925f2b8910c61f29012883b11ac74743bf9ee2103c7ba4399954e2a7c1cb8aa285c749142158597267d0b3e30a85c6856b109c21085d684d319f4167425589024a5a122c24509562d142508b3a848b2cac59484a91661052e0a593e305c604a4096849126a108768a1842728b508662f59394840f16948fa41c5803a447a05ed1890991004e39a87b9017a004c1cc41b9827a0acc18241ab83ba08e4a1c410f8072036439040c580fa01ec2dc40b385e24b7417a40a581aa508204cc03b0072365203bc1d905ae0c24a0c812080eb08f411d905680e739dc73982391cfd01c62ef81fd04da086202dcb4915d60d3457f4059807a4bea023c43b086e32ca022c4650c8e1172021c5e70b5651e2020c01d00a6474a011c2d527a100868558e1707ca429200fd1ed238247c200ec073004619f404c807100820084022804700ea007447e805b086221942bb928b0bce072449c895d119a0a444b6826d003e25c42d08855160202840dd8dec803f01cc00e80470046011421885e712da1c14395401d8046011c9458023008a011c218872b003a179c470801f0e0a239200fc02300b6231c14d8045008e19f42bb859b00e61cac36980990b42236a00ec01d003e1cac011867d008a011c03a807700b6010c31287050e122d142bb85b926de0712021c0730bce24d200fc72b040e0efc4ef401d821e008c33e820723b20c6c00e805910d6482c43285e7131e209c4ec401d8b961a54378834900461cac062810f00e619f400f801d0636476c364829302ca0db41b7939f0f5246943b787771076010c12a870909de02cc36d40438046476408782010562010c02082691106221c407826d036e06e4122821d043206ac06680870eb61cb4052893112e6163a134c0230cfa219449d4255821e008c8ed8293273e1ea43ff859b0d2a476412a85610c0e47b4ac5894923ae24fa12ac10f110616844e5882710bd043e39580230cfa081c04c8045008e248402d843110ca4a2c47c85cb0bb2179c47f892d0536244c382891710b2525433684f5274103160118045008e176421840b3808a011c011867d0aee166c21885e70e561924333939f16a61ea48ec85a10ffe25448f689ca80e70cec011405d83fa3e8c38e91f08047226c011805d008a011c2bb93fb0ae9017644d8023100a02cc010804700ea01dc2dc80c5292a172ca974023913601741af835b004601cc4ee8255135d01ce44d802306b622e4039870512e101ce45c8073004609a41a4889b021e21f417287090e0a2d140e289cc80e7008c45c809900ba0ad448e40239172026402e80730046256448e402380e622e4011805d083a262c384897e883b01cc43e8269052a226c1ad83491172017402080470806139c459887d0bb60fac384896887d719bc981407384d2226c1ad83491172043c0e2807310ee008c1f587b313010fae02e88b303761a44300887d052a043c369866f05ca257c4b18965088a5502172c81d126e1ea43158ce884d3226c1ad835f069222e4087887d00ba02644ab88f912720a5c40e87090e0a)) (q (ReplayFast.packedGroup 6 0x31e23f8c8f70fe2203c588490985621864238480f91b21c0c9b087a70f121f5452d8ce5052e19cc276810d0f6653742ba82fd034233b434c85ef12391fc646c8b11067e1c0c65646459622236447b8673121207fc9b087a90ede1ddc3228cdd0fe23384891869517d209b44078071036a06843d285a119b647a463b92e1062a0d7c17886f322a64fa23f8c8d90e063372322c8f711b2242433987f10c8a1434381864319da2d2c93f8c548fe323643f88b129237236458947f1a6c21e9c3c487d5052e19cc3f88699123617bc93484e714ba339c08687b329ba0bf40d0891d8d9615e424f838b00891fc621c85ff0bbe4d843d487f10ffe19cc48e87fd0b3618c4136891f22460d7c5f5880510922fba48fc59b19de21242d08cfa923b4d843d387e10f521dbc1a2891b18fa33bc349891f19f624745f980710b42301a48fc509072e443c673491d8562186c238c6970b4211c248dc4390bfe448c55b85df26c21ea43f8876f04da01c431881a10b361e92484c33f15ed23ee19f8b8c91ef0d1454e47a383be1e8a47ad2a30a1a142c58e48ef91de151c2a490a891df401c2a1900491d300cc01a82ae88bb0eac22e48df8c121b9c1c686430d1a322a46cc5ab0bd219cc2b88673241e0d0c1a287a50c7e0dd4a3f86cf006a114246bc36d240523466338295185d232e63a82951871230e14a8b7c916f2f240dd8c1c91630cfc57048ad8c264eaa1bdc18b03120dec00e84bd0c810dee0c58189003a0dea43dc0c9018e00b403d81c890eb19f418786c890db0d6c42c4869853a0c3c13448678e16317a430c6072ab121765428a8f0876297242dc1c903da07bc364446583ea07e41344283850602fc232863c90af0d2c1f54279817e09e498048538c0617f495d439b979e0d341a88bc8840b080c10241e181aa05a40f041c38292070c042839b018d1cfe01c80d7232d106e2b0839708351cce33a8662817717cca3c401183ca4f12007c1d70e7e1ccc05d800f00225462428c1530a59213e358941a90970d3c98247c584160d64132477b8d2e16843b8c6750d911db69ad80428ed31bf46944749867e0d0c61b4651868628aa321c6030ca117663e887850ce204343d9936708bd16ee0f495108b17183c2f485d689e3162c89443d181421f0c3b78d7b07dd0886110833f04250e262f3863c85770f441c4421f816a02dc01592e483f700e401e803f00763b5c6cb83fb1da105fe44f821b09e2190c19e833b03f6270c433893311d20aec10f817f12a9087e01f8039007a00ec18a869b054a1dec1ab93a705ea445476b8d971da20fec282417f91d205fc4e8803d0e062784891835b2712246c30e80710376265c3b6916f22d655444dc417f807200f401d8cfd0b56521c2f389e1238a477c4aa8603123607f41a8821f0ed21dc487487490dce14e40bf42bb8bb216ec2ef85e513a226242d58cfd290e2dac8ef89e1238a25544d68997123619c443a850d06a2564a0fdc1fb0bb6178c46c88df19fa1bf447741fb83f61f1415d892b0cde4ad441a887513391f164278851258a19bc41a887510b50aee15d874b10764ad436d866d12510aee43d803b007205f40ad803d0cde4ad441a878910ea0aec14a86fd13621a5497a835b23ca253a0fdc709007200f401d892b11b2217433792c5106e20d441c876f0f121d2410f8071057605f40fd89090526056c1ac83388c87227c2788643068222c43e289230cde212c95a883510ea2582425c5db1af225aa3e2c89f09e2190c1a088b110962174428866f0f8a1e2441a86db0bb61bf442988609097227c2788643068222c401c803b10f61f143c687890e921f6441a817f256a176c4258d791379212e01f803b0dfa151c022884b13491fde2ba867111ed190e2788347116221b432181ff03fa259c47d91230dfa25d2321c5e3063619f401c803d043e1db43b4876f22de442c41b86db25ee190c32488570fee0c941a4886922461a5437886c90bf2166c2c081b5267222b438489090696251a456c9110696253a434c869138e1c244eb48698dfa1bec4de485790ae26c437e899c90af1a54456485399fa21a23fbc9670e1225aa3e2c66f12691f0670f8df50afa38b2278c34506860cfc48087c124d21b7c01e899d12f2216c46b896103fe43c43b887c511ea13c44d288b713251f061a2803d007e1f044ad88531246232c33888750fed1f061a28039007a00fc01d88c30ce20a5c43a82bb0eda1e343ec80450f82215c42785e503fe087a3e0c7c10e8e00e401f803b02fe247c46c891d11a1247e01d80390e8e05fc01e803f0fee151c4be48c3807200f401f803b124a2144461892b0fee07fc3ea90f1008a1dc43a487c502fe24762a283ee920319cc90748f7888a53da47ac039007e24c245bc5ab230d22ae34c84b52449225e34a86ca911b023c0b24875807a00ec490484b99fa26c2230c6750d8d0e4630183970a1e43aa10dc787116222ac43a821b072222dc44f936d22461a5433a87fd0d8e1b2424f84bd096a0c6c94983a51102225c01d8461132624044a0839703763b7a230c68f0da6158401f803b0cda111423087d70fa21ffc393884b127a0a54493484b80760e5c42486291e2d0e4610d88b70b6219d444f936d07220e9428c869526da19d42cd85db109623d444b8397111923d6a35803d007e00ec769856d1e21) (ReplayFast.packedGroup 6 0x49a4014833f116213fc46848b192b6567c1b5831505fa0cfc4b282951161256e934833f11b2294c527870309fe293242ec33f11b221745298a4712c6293a42ec8d9067e0d0c014831512b60bf44b5885d18e2331494c8cad0eca4c7c3c68969199925ae66488cb195e1d9498f878d19a225a63ec857490bb00a419f885d19524c7c468c70319852176acf836b062a0bf41a1833f12ca234498f870310b9259634584450daa043433887650f0a1f3c39385611ad22c04372927692b730e46178c37263e256a4b1d31f12c31c0c526495fa0123c2c0b38fba92bb066c0e64947a94a03b2329c3430ca630f2474d23311d20e8a415ce651fce08ec7f847cb8a923c82306c343067e194c61745c98ac218340ff86d70bca0f34ac585c90f521f2c9b091f11056308a4a1c68d0d121a2c645493994c2284c3278a34924f2ebc3278b6292032d7c5bb8b6f0c9e2dc2461c2971185217614b89608feb0d0c3298a208fe705b40b48ebc8e5b039404245a58b4a3ff42a18ffa8b4b15242a390968a97152c6d280dd1b29152e06c80d51d810fb63288a2f0e06289a157c2af1c5636ac0b78dcc855f0abc7e881791d650abe0b681711e510a665348ba5188e346c5fe8297104d00a601486990ce60a6449c8b2a853323640148b2f053255443818b34853300a41a28aa111b20cfc01482af07da0a6457d834906862b445978b35052e448c4138aba85331a64339836b0d9612d4014833f11b20d144a18299128e32f214cc6990ce60dac36584b500520d0c46c829918920fbe3818c46853300a446c829907da07fc157834926c21ea43b790f103420a5c34c867306d61b2c25a926507c200a41a1833f11b2346c41385ef0af22ff4a79839306ba23a21f6c02913e50abe480802916190a663818b2e83c31864216419d833a084c01582ae80530d0c4808029159a249c274802912021cb434c8343067e23641a286730bde43fca82844729e6247497094a729a2127ca66952f005e0f741c585a5016a43e42728507053228ac622843503c10a6621d895d03c302841f78dc71b4a1f0c0b387f480531cb40f081ff0dae249c480869906860cfc46c83450ce617bc93490ff101e139c22394f3123a4b8418a87fd294e534424f84bb0b665334a978029005e0e2c2d2890721f2120414c8b4b0ac2152c52d8a63151e179449e860907d9152e0ff810d008a2c4c5ab896316410a660ff86d70bbe152c08680450fa21f6c885874b26c20d24059827f06fa060414c87031631152e295870314ba21745458a670ac217ec1f641e1924e240434c8343067e23641a2867303c2293c2f790ff29e62474a53895e83c3249c08684ed124e14ac480869906860cfc46c83450ce617bc87f9505088e53cc48e82d125c2534424f8889299a54bc01794e3071602d448390f9008a141c24089290faa3a6c7568da50fe607842a5492792021cb434c8343067e23641a2867312ca25a46558a4d186a3334050810d0bde43fca82844729e62474a6894cd005e538c05a90f9124e36924b4c6990ce624e24b2c6990ce6259449cc4b50d960ddc27f893892cf1ea43b783d1943a0f424b2c34315aa27dca8e85ef1202203c39681ff021a111c480872d0d320d0c19f83450ce62c445a090ff0e66158448e92e1294e534424f8b49299a54bca71838b21f2011458f89638f721f5a4b0c29518dd257e3818a5292a301540f78084929704343388673050e1b1c17e849f0fd61d9247bc2951a5d1cb6339920f11ee49a427385ef0d3243fc4a58343067e23641a2867309fe111ca79891d25c2529ca68849f2a5e53341c5802f0b4a43e4396895114211cb608680450fae1f0c3968aaf0e062aa2396cbb90e5a2e8248ec8e9299a0e4c48e494b8686252a4aec703145d256e3818c3492b31c0c56a4957888a53dc23149558e062e124a9c7031411254650487031419253e3818ba492970d1454b49498e062dd24a3c703197d250e5d287031751250630085ff0bf62fda49fc5490a8e433a49ec43b086a298a49aca8114b210dc52f493393ee1c0c4fd493180fa020c148492b86a22b02494c92725e23332493c047195610e46524925924a18bc3158fca924b3e943148fac924718ac83f492199260d346a2491f8e0632f248dc33f19a924265648351156123ee47d8cd119320d2c60848fb91f62f8c1a88c6e91f70d3c1a68bd48fe30d3c1a58af48ca719144208653068a43cc9b08a9c8ca7191442187d50fe2194c3248295067e319c970849f24d2139c6539107148d1fc61a288fb0c8a210c3c487d50ce61fc4970833f093e17bc93484e7194e248c52347f1901e1fc419f8b008fe30cfc322884512361ddc6558c672a2a1c0c3f8480f8d2e19cc2f7877b0b420c5493a42dd8d1a0b723f8c33f195e448c5ed46458c8a1fc41a289088fe31fc4322891f052e203a48fc33f123e32ba407c7f10c8a203c48f8cfa901f23dc40787f10c8a247c9b087a70f121f5433985ef24d2249c2738cef14ba1a644908c7d124a4b82493ca5d0aea339a490d3610f4e1e4c3c487d50ce617bc93490ff09ce297449086cb124b127c6738923821a537497480449243264434882fd06d60dd40e2864f05ba2fcc0da955a923f1a548a4491d832e15e2407c7f1067e191447b88d9068a33cc6558cf7224618745f69495121209b41af8cf1126e))) (q (q (ReplayFast.packedGroup 6 0x29dc97087fd088a1a2c2f792690ef6127c2cd84e7150e1584849872910121e9c3ff87d926c2206c22d8349036a0e2c03382a72a5d0fb613781bf067e236448d8c710ef64b8424f88d9067e00a4662868b197e11143a48671149e043436a8b010ac20fb414986730ffa166c970849f0d3606fc93484e708be1f5c3ff881b036a0bdc9ab806687db19c439387d124d2139c22f426f837e00a41a1833f11b219cc94c826f1236293c65f8749198a1b54346810d0ce211143bd8b010ac21c9c3c287d129ba06842f792690af2139ca73426f868623640df8029068a09bc62f8b79189e0d34a4791a5108e0fb43bd8c5a87db190c285926909fe315a137c33f0686236494c81bf00520d143398b2f04de29dc69f841b021a0d343d391a50faa1e2442394dd034217bc934877b0af2139c69b838b0c86011429984ff1a6109be46c826f16ad0b7e27f83f284df0d1446c81bf165e1114338877b169615843be81ff155106fe014834311b20d1433982fd062a0dac93486df0eca09bc16f83ef0536118c1f68c5f16f2313c328834d0d1a07fca4787a90f4e46943b78793108e13fc90782dd18ae310428590f11096190c0df44638eca0d1446c834300520bf418a926904de0dac16f83ef1a2e2ea4693948f069a469442384ff0ed6346c5a5850b0c850fb633883ed151e283453b81ff088a1df42b08471150d0fb63d987850f1a442c3ec841b09fe0fb220dcbb1291e34fa1f6d10b0ce20a6c22286930aea0fb4a478d4a87df28fc6428c8d18521ecc3c687d90aea13fc64a42dfa246201457792ab05be2a1c6908c1318b61ecc9e091f085bf0a6c36b85610c9e286c5ff8c03179a1ecc2228671252909be3b286d724d21b7c273836b062a0bf40148343068a19cc1f7826f05be19c414b841b22461a544028463140a2e0c5c387b3088a541a231c927088a1a4c2318a0b16ce46442ec4463852e19c436b85610c9e1c9c2ec8a028837106c5c584ff12a9106e20d8bb509fe1c0c5d6441b852e19c4222869307da1e143d98a1109fe254a1f6c6d722161c9c2e2856122ca11c45e042df84de49a41b5831505fa0d0c19f834505be2dec27f894885bf448c402890084df0fbc3b286d724d2139cacf837706ea0dac18a82fd00520d0c33986ab03fe0b7c13791230d2a525437988050c3a141c0bf83ed08c6308c6138c210836483c60f4463956220143278ad687db201436b84e70ce21ecc14b810d0f0a1e3488587d907da47c455e84450d2615d4231845f0e4e0ed425285611aca35844878c0c87db2ba42ba84ff15d509be16f876507de49a4273959f06ee0dd418a82fd00520d0c1f686530f661e343c787d904de32442ba84ff193109be14b86d715d2043433884450aea118c34595090caa117c2b08d651ac20ed4252826f0c564ea46b685a11299194e61684ff0e0630921f6d2690dbe0c540148343068a11c41f6876505360b7c1f786d724d20bf4014834315be1ecc3c6878f0fb213fc59f8671088a1a4c2ba8c0b0ca90fb63b282df07de49a417e83430e06523c3d387890f6613fc56a42df8eca0fbc93486df062a00a41a188d9068a194c4f5847105be13fc1f642df85fa19cc50086710536139c2fe834d0e061a34a4787a7234a1f543c48793108e0adc16f86e7034215e41c5882714ea1114234845a904f0a6c36b929f088a13fc53946538eca07fc1f786d706ea0dac18a82fd00520d0c33991230d2a525437988050c3a141c49c8653147228f420d920f1465194e32989e6901f158434784a1088a1f7e1cb88150fbe4582329c29b0dae09b41a5864f23e235c45148a7523c61e9a1f7c76506d60c5417e834507de203c3298a71146e448c4028a150c9e29aa407cb811756448c4028b610c9e2e9a37bc34b104d194e1a18ad10ce6483c93484ff0eca0fbc273836b052e203c3299361104e1ea43e1883d166a448c34a86f717e9203e18a876507de2b9c1a58b3522462aea1f7c76524d20c541f7834d09fe1c0c64143efa4d20fbc38184ff14d10fbe407876524d21b7c27383430ce613fc907865307de07fc4b39360901f49a41a284ff129d1e2e7558f8702e637123b5c343068a00a418a92690dbe11c633984708ecb49a436f837506d600a41a1833f11b20d14339876517221dac3c58cc088e3168423892810ae21864939478b997e13fc48f476b862a31ac65d8cbf22461a54a4a880517be4a4c30e8b01037609b465890ff072e23a481f4765a4d2139cacf837706ea0dac18a82fd00520d0c19f88d9068a203c8918695292a201494985f90c3a2c043b586710eca292c5038a31149e279c52484450d1e09b414a81bb072e35bc25847658ce22c04086876518e2331494c8be5255632d40dd844510b91d960868b010eca31b45c98be1037609b476c4765821a19c458084450d1e1d943c5826d16fa230c5c781bb10bb0e5c6b184b08f172c047748ed9047e06ec71c8c6927be0e5c7754765888a2f445ee82950eca252c3c5859b29f51dae50f8b71186630dc5e48c31116e177c0fe826d22d63f8476c87fb02e61daa407d26906860cfc46c880f187230dc38184ff1869203e42e83e1062a0bf40148343067e2364338895b11961b544588c71198a4a64407868d088a1d949638b009197256c934831505fa00a41a1833f1992232c3b2878d0fb215d427f8cd09163) (ReplayFast.packedGroup 6 0x3fc43148ff68ecb3bd43148eec8eb33bcc71c84191dd51d2606a80cf1b111cde16a87368e531c148c1472792861b9a329c13b0ca509c696582708e23034473246f7875a4322370c0ed010919ce0248e4c8cab034406b8d848ca704fc0998f44828704d40a18e9c8ca3013cadc4649847208f471b46458c5e3892306c0f3122515d63128d470aea12aa302c62f1e4517ce45f93588bb317cc2b8c6750ae114b60ab852c81130ecc04441e58bb218140f281d720a518162ec903d03b641aa2ecc1d903ce078c82345c99fd207647ff45c5a25617c49f845758a561c0c6a34565849e046e0f581c8802b077c16a93490f2e1e6439d8759002a046a011c13305aa008c182d4190609158ea3b8d1a89db27f40508aaa894b2d4c21d843919bd11ce3518498801f08ec00744718832004a231cf891f163cb47518f851f0e3dfc02783ad05aa1e8a22ec5390f95116e6e98d951b5e375c6e8813305ae0764159931a88b3106478b40779d763adc09b807688af362471c816d1cad110e6fb8ee702da3e8220dcf311d2e05b46d943f39e2e3c4c22e8ee087e33ef47cd845d1f810fa622b83e902f2295a1f6c2c7151d0f4630293648733279c1a589ea86ab187c378432b8a3e500a15bc67d0d4a4d8a137c203037f17cc2eb41a580362d120d1c67d2ac5067609f8143028a3aea0afc0e327b6108ca5a415da6a24e32038c1570985011ead28aee805301fc848401b8ce60d1446c833f068600a40df801b22461a54365828724ca127c98b859b008e1b5c0ae834906de0d7c0af85ef24d21dec27388e9241e31348a4891d2222031c3318443099a0e1492085790bf206840d181a5231a1fd40ce826f0ce20a5c19287a90f4e1dbc15b8a87141601c450c42b78dae158494f958b140909be5148a250f92289a0d2c1a504de0adc5e38c2116de307c61285c9184d0ade14b82b684df0a6c13782b7821a1faca6e426f85362b645588a970dee2b320d2c6490ce211640d28f1b242614e456a41a38dae238c0ce81a308b6192433881a596e630ec6108c450dee2f2a0d1c7d70ede068c5778b7f18ee29fc5e941a38fb61e3c14d94dd159d06765118a61142628d433888f682bf49a400d815d06be448c1a1833f068a057c92086950ce61b7c26684cf032f198c0ce85d682bf06fc00d869502ba0d7c02382870b36448c30b8abb15ce47c43d487ff23da2cb20aec1bf00361a5493286730d96448c01488d9068a525437985cb0dc2153488884c300fe055c89d4047867e2bec19f8343159619c40df867300361a54365849f24ca0a1c8918029067e23641a292690ef616cc2738b01008e4c7c88884c30522055c1be834906be27b40868afd088a117c3eb877716062a6c57095151569011e19f81bf0ef62c0400d8695050e16cc2cd83430ce61b2c98b9265224600a446c834502ba444426191490522055c1be83490c1a011c5268a490f92292a023c10d008e2c0a0aecc4d0035011e8889149016e011c1d28da51e2e02841cc401b867e0d14339826f07da0fcc3388197021a006c0ae81a302be2e6465785df014213dc2f7926909fe33445f3843b07e1057e3c3815e8347006c19f8b09263e057e00d826f0e0635aa0aec33f003600a457e401b8f0e00a400d8b3f0036065c1f983ed037e19cc0ae877b1a8a1a3c20d415d856e07fc1f6844500360fcc14b86d7032e043433881bf00520d0c27684a117ce1f443ed910b0f9e1e3c9b0832b0f6653740d1815f02ba00f40d283550e4e54342b085630e221e5c1e8869716a10f4633986ab0d964994a8284c30262053418482d51abd0d561a481bf005223641a286730d5619fc34986cb24ca4444261807f0262055c184837d0f2e0a443d6823706a90ade1f6844500360fcc14b86d7032e043433881bf068a2eec2768be70fa20f4434782b687a31c9c2b082b78ef62f0200dc26f068a1c0c5528197056e0fb41f981bf068619cc1e882d125c21a6c24f93172a3a006a1e8c1bf0ef619cc13783ed07e6065c15b846303fe1a2c22282970ce2324c490948f2a9a1ea4420876f241e19142f784f707a1118e345841b888a0a5c36b810d0ce21584393878529ba17bc93481a109ce15e41c58956856f00a459b870304dd065e1f98345067e0d0c01481bf04de0fb43c3841b052e1b5c33886730bde49a43bd84e708c6284453e8a85151607fc22284a10ac217ec3479093102a195439387a70ff61e3c3e8832508b60d241c5857924a254bc0d093a7032e166c15b80670b020b4c52244638f0e2364499441b92c2294a1f9c78704de0d0c4ac8ade87df40d484682b31e150fb61378b350e061e1c595426f91b22cbc13788d906862b62137c3ed0dae09bc0df802911b20d1433982970ce20fbca8e83f317122f0c5d8869b0d1611143bd85d929b22ef21f9c8d907de19c41f682970dae09bc0df802907e6327c646868b088a49a43bd8c9b09fe158464a896910110fce1f6867311b20fbca8e810d04de06fc0148343068a4b8434d87fd093e4c5c1f9801b16ad0fce1e49269241e13fc67684c3222234c40508157016e36942a48d94803707fc0868671052e1b5c222868b0bb2117c88587cf0e4e1f6c9b0832b2a1a158c2b28d670f1e057c0ae86e529ba11cc8d3803d0036046a1f7c67107da0a5c36b826f037e00a41a188d9068a19cc51f8a8f141a)) (q (ReplayFast.packedGroup 6 0x130489191112876189403a822b052101d698a837d0dda0814888807507a61714133c5f7044a175a113d02f0c5240aa102c4c10d2a44449548075040a07141e2840906d61bc2102c4c128761d94891911100ea189410282910bee0874292897512f2139c9399315019e18942609123222250ec14882150d2a51ac00d86ab12fe0db41138341067a20144e881fb039e268c40f88e90c4e099c2a48b4715fe215c56a426788c6116c91888cb0fe5081698a84c128761d9400d91230d2a1aac888807506fa51ac376835f0a4a0f4c4ba80c7099a25fc4d184570d7e08144ef823192da47fa102c13306fa0d7c1ad853f042a0d042fb823123e6175ca07820504ce207c31789d71056267c11d8ee092eb17c422544578ed624944df816712e9099e29f89bd08ae099c4b6840f1fdd27863178f82936727b44f589e713ca27e48c689b293bf207c1368aa50e122ab240fcabf0e122b12172c9e913da27ac4f382e513f11df640f838f02d605dc6c9465581b61952388c77d0e212776736840f207d2766114950a9303260440249d79c9e39f416b8e7093870c541af89d08ecb1a549f492970062040418a835f0ec909461289142935f4874317891d923a270a3e7c9af20f91eb631787ce8c8b1eb4315864493a718ac7bb49d186ce230a3b2c88305e501d603a851909811326264815906f918163b2862b0c09273e4fe870513fd2736058823327e101d603a89c58d2a51aa4cbc67d058a1b22499c9c51265247648e89971d8101d628c807493970a141a349c78456531a03acd8100e9271631789c480eb01d44e0c01b0a0901d634a89c71382006c4879111287618948908291045625fc03a89c29383271c00d89c1139625fc48ec91d1385272e80d8ec11f1605bc4bf49c9a0363b046ef83e9201d27064e08934938f1a5403883c906de0ddc36486f10cb21744271408983b202224e2c629210924ce83e862b21a50fce81c89331e3d01d648e80751d81099e099826712da110ca70923087e30fc41f949758eca18b4302438f92ea0e3a4e1cfc91e3e059c80d491d82ea05ac756482b914a3fec415891d04e1099e4b684571e7a099c7c143e387c629624e0c62f243926fe492876b137a059c3158f22933316a40424075903e265a039c07500e6266483743f1923604ec0b383f11cb526f67d28eed02ce3fc24ddcf1f1c4605b47e4476ba03e1daa15fc2bf24f9220614f8880937343bc06085cd005e33aa4dbce1302e63c1a4d9c26d23d126c610b8fda935f3dcc84c905b1d1626b609b899493572c9458d8b1d0fce2be24d3c3d528ad269647489a395d61c24579499ba45613924aed12912ba09a24a6c94d133605dc0ba8d9a93030d7c4c04973a96e0d1a396c72d13463ad24b6c96d12e605a46cd49a382e6373a4cfc16702e6371a4a9c9531c85266e70081731de1266611f9042932f05bc7c5490f8f96243c21b8b1e932b0b5c0074673809619ca4c5c0831315264e1508268932301f403c84c6931f07944138722931b0f242dc898b80fe131a009d0b31ed6238c85c8e8321760ec400949899df605cc70449839bfa05cc7764981a4e21c64392839f006a0722443c193110d25fe4fb897d8e1227fa4bcc3d3080925de11691f892eb207c75881691b5125c60ac832092b705344ad496d92e63a9a4b5cdc302e63aa24b4c08326850e661cc89ec8e5b059c0b48dac83ef07dc39649679b7205cc74f49659bbe05e480d407580ea01ca4b1cda502ee3c7a4b0c17302ea387a4a6cff3129a3ae2298c53113ed256e09592970d424d423c6c9f90b3a27f2099c78d026524f69989582926b189449a893d087229524accec91bce05b47c943a587820e92118c2230461255e0b68dde92ab17dc203495382e605d46c8494f81da50024a6c1791ba9240e481905e9297187c1044387870e47ca1f9c3f31c7d25262528b44927f0edc1d890b29273066c0e849338566426248ec91d1d81083675c820d1fd5249e80e8e6508324052490ceed20c60acc815491f8bb6177c96f491d9ff60acc7ed491b809e01340248e6e916f49441e488b68f4700ec01f80391b4114fe3d1853e8ce7013c339491383c60774766413382663a4c09b8eba921f1f2c58849018c4a55b421c8d5891ef0e8c67c47a381b61e8a29fc7a301be035c6ef45318a7e435429890d28a7f14dc29f90dc87af10ac1e083d691d323648448f6505ae415246cc8d91ebe0b4c7a848d985aa0b6c82548d185aa0b6c82748cb85aa0b6c7f148c38d4202ca45fc3ab21851fd602587f4916f16e40fa954487af1874217842b07ae0e8a413c04b104d22c606d80dd21011df606d877c90eb0b4c79d47118e221df23c6c13b0f1921760ee81e31fb11c4606f8710908f4ebc01a819327e51f5e3eb83b3077641da413c04f009a3d3a3fac04d009239223f5c05503d602123edc539127d0e760ce839c8fa31ca43e84133827a04ec0998f3e8e5b014439647d7a1020edc83947d196b21c2c5a340cd819a036473a47cf8c523d723d6ce050c5237f23d1c7a301aa03746fe47a39baa03647f847498e92398c0668dd4819f033c3d687a28f9710ec21c8b0a8f5b03640698d848f47377c0668e64819f035406e80cf1b191946840865120f11e6634d88748f1f3b043148ec88f1b050409a8e968f0b014407080848efb4c745cd8e748ed7) (ReplayFast.packedGroup 6 0x1a3c1cb84450cda1b4c14d81bb096105fe03a92bf06be0d6c00d92830d5605fc10d84bd097e14ac8ad8013265201dc38880bd09ce0e9433992410ba2172c1a4924308ae1b1435f813313564e6c272838509ba238c0db81870c5e1d4426c8951016e08541f844d98f3601ec0e78579114a08bc391834707560ac41859094836f26f43ac81671f56104472b417f80ea456c009932900ee1c4405e84e72482172c94183a5257e0d2492186ab2876006c1ad835f222614144bf89a3039e19641fd84570d8a04cc2bc817f045e26ac1a384dd0562207c4ef89bd087227740db870c817b01d400992410ba24afc1ad84e1011e51740b2407786f21c744e9801300ea02f42a98077011e511419e816507a6517203bc62513a601d4941898d017a154c499922d0caa0e9400993cf0dc6249403b84d913f227d44f8878d072e430a38ec07513a6004c073932d016202f4049855309c101de302893302de2492009c71d002601dc398c4fd09811c7603a8077002613042ad81570ec9004e03a801307af516494b401380ea4a0c03b922d002618741eb89911371195630e83d701c626e2009c0770026189403a8513a45a262c4c88291250618941b686f30cae52a2009c075250601dc31284c1131a004c3fc83e9989a273a009c075245a01dc4c880c709821894941898d131637c41d281570aa60214322860512660f14066817907d2144c00945dd92e20df2289c6290c5e421c23887311cf11366314862f210e144c73c408981121bca066c0d7019911c683b862f2175022637a865f25d901de34a8075248201dc044840906361774134866123ce01d4941915b24864afc1a483a500ee1a54920867d0caa022426c84090e92006c18d833b06da0d042ee82692222031c99f84e70cc2444c0ad847112e625fa238c53f135611c438e843915fe2cac1948b468e930c3c2ee88688e3b18bc2a48b95170a2d9449b8bb688e318bc7f783ad08e119560a69410811301d495f836d00ee19f403a928322b64afc921869500360c6c19d835f06de0d04364895b0792022492d933129c60594228802d004a074432a852b097e156c27380ed010a074c4d980770cfa01d44ad928322b60e9415892bf06921aac339852d026626ac47184dd030e1d443a9879b28460c2c4c446558a0a1f3a044c69500ee19f418d86c9079201d492092bf12b60d041b7835f0676006c2e8928322b60e9492186ab0caa086c2728661070a09a48ab8827011226ca386c1870ea21d4c3cd871d06164182044c13312ae0224317896c8cab14144bc407780ea01dc1b692be80ef01d4920807708124afc1b5835b003649042e985cb0d2a0d1c11a85dd8ada1dc2296c6550e911446a13812a89b317442e584d90a5a101226cc553267d01de03a92bf06da274c4c180752486456c95f925b00ee139c1af835b00364fb494183a506921a542ee801b29c60b9426984510a7e137426c86bf245e4cc44e1834689bb4034493862f08e101de03a92bf13064fb4941915b074a490c1af835b13a649042e885d30b961a54371949908a2496c00d83490d561374227865902ca00b4012885b13c21b141a3823503ea1f3c29588e1019604cc172921500ee061c3a687550fda204c288870d132a259c23789611e31265627d84f9161901de4a6813300ee26540bc85dd202e106473349959bae36146d789951ba501de7498ebf08de01da3e7c53f126a27243e78541136d27861b586c888e33fd47f78e631d7211c479e49d788323a2a2eecb0b15722b3c57c8b250bba0faa4d5c9ab15c902264eb808913c1275e3178eb8811318bc7f08feb1baa02247f6496b92d605a40b38d9c9307260c4bc855300ea4a0c95f834924860d6c1af836d05ca255c317823093a701d44cfc36f257d260e4e0897892af255c756899f1f15255e4ab899f02d236924abc9571d8125e603a92410ba213824b9c9df13063fc2150d3b7010901d615093dd00e920ae4c8932c8ff313643b547c993a63d5a26cc64502e61812150c5190982146415043e395ba1c2456a42a18d2a20ac35f80750c4a0f24261933100e20a843fc8978854301d4268897500ea1a5441586bf0c4a0f24261807112f20d6c1af84d9245e448c00d86ed13ae00a4292859b12e60a84a71885b08a2503c2cc893513920f8c38485410f9241f485f826d16d90f8e4ef894d07c525ce00d862500ea1a5441586bf079201c4261897906b60d7c26c922f13ae136c4b947c9977e2e745d187c91765275e99889c292f3448c34a86bf26621b143f4897906fa1364014922f13a30cf44e1c34124b924d649a862f1299034e06c80df01a636224bcc80529ca2742415c97906b620ac34a8075111a19d49984979a2224aa441593150d2a01d437884d112f253141e281c5137f2a241be49a5913a260638488b4905701d4268897500ea134498a801b10560db43b58645126605dc4bf482b8d2a50ec8918525130201d43f489c3039e006c4d286c31055269626c86c92662198c18d89a524b926de67a8b2a934b136c26894b68667023c199816492f34444996494b936e4012415c90f13491d96a0384028c4f2b6c3828adc8b8b27f44f989eb013a27b2231c80506ce252a03ac51900e9116e38289fc84cf099c9f8912a840b06640e440758982006c98a80752856056418d811906ea115c4bf4075840a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4202cc43b104d002626e80a50012055ca4080a909a2016215fc2bf1f4902a600480a502ae520400d80a8857f37f40b68eec83cf3edc709816d1e0d02a626e81e70a09029626e80a5015200241e48625290201fc0a685b90d460afc28284d103470e140d142bf89ba02a400483c9014a1894a40807f0b72134428092830ae90a1e1a28504844f2d143df8ce2814b02a450b80a48347111c36e86df068a068c2bc41db83ea08bc15f418387be241a054c0a913821372032c3a100c902a62f880090b661afc25d8699079213740ed83fb0af208bcacd80a90306089a0edc0090b661afc25d86990792076c113c01b03cf2fec29841a3a9e6068c93e41db830602544a74183a662440c0b2411d865e0da2052c58f011b1c2c3818b5a801300249fe8183011a11ec2409471014a4cb40ed80b0814b002404693cd0902047432a408d8012060c04680a527fa02dc1a287d0811b4ff4046932d0162111c0edc09309c9047608e876a830b1c2c3818a928307137400485010fa104ee0b68924814b1374322800927fa51c429f84d1014904763fc85392b810236322818308ce4ff4a38876b0a7e02949ee86050ff2047203bd46716b10196223849c80b3006c1b792bf0a61002600486990cea0ddc36440098ed6137434c81850012120432a848508f612ec25c8467011a01dc4e086550a720f841fd8059210222c483d806508e101661f086550a7218a483c907306fe01649a7871080b3181409d8059030d01de29c81850c0a04ec01d80db0c5618bc0c390c30e9a1d443db81db08e20feca0485050cea1ccc14386df057a01da0edc04f10be0eac20c87231d1a074c3c2408d8caa14e43fc89f680cb103421e400980121daa02cc3b724da1d3a004c4dd0d3206143028183026a012c046846710321d0c39e87410e761d7c3da89230f5a023c02c80cb01ba22c4a21932d247650b40044059830a181401d874d00b2473c84040598c52016403287d70f92194202cc6290e2601640ed81e7044e410483182c3045e4e9a3d6c18308ce1a640c2860510321cec3a687ac9247060c23384dd0d32061430288190e761d3409a808d01b6061c29c84d10ca91f261fd87ee8f5b04d432287f9229d02363b58699030a1374233818308ae181440c87430e7a1d7c3da87ad0196036c06e88b10a7e1c44a049205011a50b4897800987c208548398009044d1eb60c18467023906164cb931683071eb43e4411d81e204ec08e40a58ed6119c4928169014a1f2409a80f3023b060c08e40a58f5a04d40c280f3023a10ec052490d81e64ef2286cae50a1a2bd226ec4dd24d21f4243bc8771689238e223910089bb137400d87edaaa214c23accddf13623fc226ed56106de006c34c844721fa51ac26e86bf11c61fb44ba89350eb113761b7801b12661dac302817509b9238e4d784dc917f243417a45778cc215da1cec13b0739061606a81848507185414141b983be06e212bc09704ad0cce08283329137053cad641438276050a443c4b5127521ae32e946a85471d5c151485d83d2221a415c2032a95004606f8010834f077c0d346838cde1a0a413cd09086e33da40fc33106f91fb63319331066512ae25595008f9f4b9ca2145738bea175a03bc6630ae601dc9f7927c8f1b3c643c68fc4814b46dc052478d82da387a1c2c3850fde12723bec3c5287901de928946f00ed1dc632b95548ecb2d1443595008eb302ec26e47559b0a05e4719475385aa0b4c7a94749847637ba398d5032456138238ec3c90d72131a386ca010dfe27f2370c2f112a21ff232ad08712464352316c995162e13dc59945318a621c243818b5c8a632d1c289c6fb1691136626c893289bb137438487031529137654286fb1505136630281790c8910c620684111c790fe642e8fd703be3faa12bc257227d0fc644d83f119ae0d2c65043f1913630620dbc961036d0e961d28fc884c3172c2e7826087c70f8c1f8816b02ee37321f8cf9102e23792150c0ed05410fa60a081351ec10f8e7158fd102d2409a1ebc33d250e0ce21d2cfa90c5a3f4a1c7d3a727ea211a172c4311bc506de6d181771e3106be1c7877d035e36f40bc8ea2835f05c40b78d94817702ec4b28ec08177258c0b981751c4501de05d81af045e1b8203ace431b2205b472f401380ea004c31280770a25004e03b801302a601d417381b7273613020dbc0771322004c0a993bf00ee004c260862500ea4a0c4c68645036e1dac9ee892502d20fa20dbc077002601d4260855302ff5244a35865d09bd02f64eb90be80ef2714009c01300ea0f5a009c2e500ee05fc31280752506263400980bd07fe0fe40db83fb01d2262c4ec8290866b0f248ae42e58026271c05e41b7a436092c871407780ee01d42ad84c102ff01d495f836d017b05fc05e8731017a004c4158077017a130431280752506263422b83e882ff02f403b8075250618942ad93190ed6181449981750f1a14c205ec07522b6004c34a932925060e9433992bf0692490c03b80bd09ce1c440bf808f036e1dac302803b0276006c1ad835f29c605949fc80312662074433e86c303ca0b944d588e3066a14ac0c387510ea6263ca11893f117d0cd61f1810d16661c2459541b78d7e4cc4446833509a648ba0bfc07524864a0c8ad8941257e006c1ad835f02fe27e44fa89f313e2279c4ff89ed13d6) (ReplayFast.packedGroup 6 0x976347825c90cf1c0443345418a7615046f081791d852086792902102e6389a35bd3c7022e113c88046858d0a212441086b693b3276437e870118c12766632870718c526260da8988902f205c05a49d7814204342518da693a7510485849cf9e02383c0bc909e92f325e477949cd939a273c0bb816b1b81273e7d481691c0127367c18ff302e2375240ad4d5102a05dc0b58dc2902b20547c240d381a627340ba816b1d5127369698efe81a73e147ff816f1d75033606680d31c1120a64148eff1ffe05cc7064829905205d40bb8d9c902b05c46eb4809806a0e8a170c1bb06a2180c2b082950d16202440a84b10f2211bc1704735888a1cd241cc2fd0ef520263058351052a4a7cac945bd907219bc95a85bd1011101e2f5840693930a544e2c5e10d05270e0ff820116d126e627b89b91f45216e2b0885a937b29fc4dcd179107926ce14e82688b5350bc21541c1838216a4a6749b18696429a4d7c6d7052e19c499249ad98fe34424d5cd7d105d26566898d05013a320242dc297132911d627d885a85b311141cb868f106e20d43ff87e12a7221248b582d90b3648e423a49a38da619b427c929b0f15265e68686ff1a21114e93c8452932b0434ac3498f9a1e1c14689498dab522d1242ec85d04d1262630c94ce924716ac02189230d9d16063018581088a4cca40dd333103525ae34b867526d119164b586448e73026caaf43f7816e44ac39c83f70bd6024c2004925836e405a42dc3f522f9132622e84c88fe7406c7e481691c450cd61a78335103909c60f182708f17176c33686da8d7b1af41be476b8f161fcc6ec81671b3d191675d8dd702da3e12155c10d0c09066e0cd885a845303a4114959a841f24943b581690c89067e10782ab033d260e8ca81868be315d40b985f080e31174038497f81a226b24bcce0302f2420a31bc5cd0ba218da4bad0ad0c5e41c24b9c33f19110f061e084c292db197c36443ff8cb21974364426784ce273405b426787fe099a09dc605027619124b3c5c11bf125960a186531d85258e1e193eb12a1258647884e292b73ffc76282b31fbd248e0f981b28f9702cc0e742538f96094a3a4c74915851f6e4ad87db1245256e3ed90230a6a40624a9c5af0b5a0212452c1dd03c622949d390308117022cad540178852005c215494f8d364b524a0c69b0d96196c17b493f878e254249dc139027e051474b44ef884e5182274c4ef09d124d61409472924f1b0435d86629247150c299901c921f150c7a1487d85aa21f2484c5491f8d241e27c8b2a916323d45a4489f968a540437f856290bf304437c8c0e8beb1a6ca1f457d9ba615f46f3444b8bea112a413c9e714020d444f544358fda2d5a02cc05908691fb6577834d1605071e0e382f08faf0edc5ab47c9958e1fc458447c19c1636dc16b8df2873724241cd8c2c8f6f2ca4a0f8b3a8f6b00e43e0889e8afb15f46ee47ad862a1b3a3c7c20b06b2513a277c4eb09de2c323c2c313062202123b4d307160d1d163a28b588ea301646a5474f8e9e4332297c52f0ea11d7e0ff864c8ea31d44299853920411d3e29e85410a76406207cc0f92b0514be297874e89d32c5c2748b328ea3435c2a390268e9f14ec2a090228e9b1c044fe474b96b62c2457a809d16691d2655d8ab3013a2ad23a2cb07058e2bca39ecc1b237e3362216c613085a48f21f6c3ed16a51cbe4b38f4687db293c1f68a3e8e274844386823f0ca11c364a98e66887b1c0421e46519bea3b8c0b98fe88c973c2c7dd816d1c2d0eaeac886f9075510ee6688c591932351421d8c1087570eac6a6443d8e0e10f2324cd4b199a0b1c64a45318a623b1c6f2816d1f2110d667f84351a1d17062e085f18be208e411e8d868be31d246c545c18aea05b42e08239047a39522e0ce5904763e622bac6491dba08ec71d45318a623acc0b48daa8a6305cc0b38dcc89bb137438087071a5913763b48d2a89571844a5044818c2a565431c447b875a0ecc85a44338c2610ca06dc0db1fe6035c6f140db81b60354700447182a6555a22ec3c90c7d10f666c8c651836328c6a8843b85fe193a1d5c2c7192d09f62f5827c80cb0eac03284bb097210f421d442da8c210b221ec89d119910ee1d580091685102637e88bc87570eac032836d2aa10eae00d83ab00ca12ec25c8409119a1bf445a44098756019425d84b9051e0a3445e43ab803600241d543b796060d3c56043ab96aa1bf45ab43858b9a174431e427d881218f2032c27d00ca006c282956080cb09f4ab885270d3212e42918bfb2aa24a0ca71835f22c601921bfc23d0e5d0cd687a884a865f00b4ac7427d84fa18fc2d5827d801209f495380090653006c5aa427d80122d5a0bdc29702f61d143a5910b10761702129cb13086a2c82125c6090bca07fc9b0864d234a192c91f41a389d60ca2004c1a30496002431283450036094c93486df0a4218841ec824d2755068e12581a308fe09f40048625068a006c890825284fb092c934824b034611fca35800906f2006c28084d1138e243c4ab870c8347092c934824b06864c5c004801b06da4e1c1bc832f03460dfc25541a380121894125801b068a094c13e83c929020cd40a686a303450dfe0c2845d0f1d0cbe12586dd241d016602c882708723382129c9310052132a125c00906da1fb2054c24b04a6175a052c5fd0bf6)) (q (ReplayFast.packedGroup 6 0x78c0d784cf06fa14a42238467144214fc4ab863f021217a436e858b231e0da417494d10266565c1da818f084a4ff40638a1d0a92163a0c7c543095904261a3827d0a09002e2948447070a138c00583470bd202ae28086dd102d002e2948447070a138c273863f26521c44312837d01fa08541a285ed045e14148c783fb015a02ac0fd8369021208341fc82750efe1d6c468800b087604cc391845d08fa132c80682bb00d600dc0c781a9283a27642a484dd021a3b5221dc711033a1c8c1ce941d0876261a468c053024a254a106c20d283920ae2f686151a6628d441546f78e921d2c03984f30e8919ee471956a87f30fe40f1891303ba059c7ca400b809601240058e311c8e4d4c725464987760ee437b456395662b84564833515e903f69e393c901f904465ac86fd16b503f64688a6b068a045c019803101fa04441ec84e30dba1b7ca66411191a229ac08c911502220d1498b8117006200cc040839300fe06cc53980fb01fa0df4294856306ba1d942d2874f0dba19ec10786488ac714a41b48a4d0d4a315417b86dd14061d3c2b14a738bd2554a535c8d1022e141407e84e3070a3222504cffd200e21f47a248d191a21adc2808c88940714a4239858d041d23469e3923d11a2445488093c9022e0464280837d006203ec03f8347199629aa4b2c213149a51a4294489b87b24c22088ca091912280c44d8233044a0df4539918f12ca280c088860f29410446501918b022129ce5018ccb023201fc5394a09868a280a4b2c07b00fe4ee2088c52911a244541b486a702224c5c24c411186d244545048a4d0222020403c896494e744541e98117023200cc01880fb010229ac29083a3269e4cea535c529226a2932534c0090025299e3e08ffc94bf0d144ac422b8456280a103d453040d15f635892571c5205a481244ed89da15f45a6405d95fe2a94588805d15d529662a186b309da377a4b4c2450849220e4b48970811b10d4046805a85f7220c17d4a578d621acc7e7816d1c5113b62768b1494ab2b045a5864f160529361b481cb14971a9c17b4a47948e2b0c5a68af1160a170449b4a478d6629242e08a4694933bbc7d3816d1bfd291e55982ff156128f6385858e8a771acc5a2854312ad0fbe09d83ee82ef2a6c5578a99058e2aaa0b8c16b0d6614ec5a2416b82d637240bb8f8c82d705ac0b88de087ef4a1c1fb4a3981ce30fa31dc63b12662d4a4acc7d1282d181644f81850c0a0fbe5a989590d660fba145c345191102c6145923d016104b6095812d006204049bc4a37846626841e994d2946b09bc9d34a3380e61d22488c91121b5096612c82b494632c6458a8af7058e2b8a517c7490e960d441a78ae0944b2d4c5778b57058e2c0a4bfc04715b1243ea36827291f73c340b9900a8b6b14b490885b51299217e3a7889e903325fc42f8b448e7b255c8c78a248e5f1cf447d41d5930e10ec1ce81d5232e1d0440c890f1e8916d639785b505b619420c2c18516a61c048e34a2986221a9c8d590ed144f183ca51473d87e21c04383873c944b150c47d4a079dee381c0b68fae8d5f41ac357906492b33bf43578f02917f18fc31e83c30c1e0e82433c6a7117d14ce2998530884b281c212464996a6219c32449098a92151c71081691211219e433870105fe327a396c72d12b1288e5a993231aaa278a468c6590cba541229cc4b5244509f6510827c887b463c29c43ef8d623c9a103c8d1087a27641f883ee8393081c0e44a218b9e47aa4bfca2112fe305a510c7010e0e306a1d5c3ab168925fe37e8c18924324841598e691e9625fc81449219d3238ec4bf8edc8a7318f431f860f2af509f631f85ed04fa15b411a420d93b224842a4820c8a6714e42998424840f081c0e84a1f82d2389a50ed23112fe394a21dc5490a8e059c7e343ab875610ea50cc1992a7d28562c695969407046408b80792865234650188fb07dd1d4e46887531ec10dfe0f1837e82eb05dc0ba8d828be317c473041ed83da4562410c8211f69284e8d59287235128467a38db902d23cda506ce971db60b6c77b49df93be3c02505c2d31ea902ce35380b282a30544a9a403d9bfa3e940b48ff0800300ec01e80011d963b3cad58e34892f125424b86a30741050e0eb81e3209904e60a1813883ab3f547f081d51fad0ed61da8f809343089411985d6933b195c32c849692cb02c401783a090433cdc72f8fa912fe3e7a0b7d4c3104205c40b78d9c9043370c0bc8ea88b6b20842da872f0e1a003c328467b823201fc040867b0b711ad63df8d1a895b2d143df899d134212b222ccf8702de3af205ec4590179194e7338fe91e8e3ffc4bf8ff288b310342088e88886310c422c8e3e8273194c4b281391d250ef635a83bc914b229482081d920c5258e4b1858d0189281e5038da702d23aba503c17302ce37221dac3b51b3205a475243b582e6059c6df439d873a40641da900e873b0ee41d99010833b0e740ce8a06941300d401883a1010204524cac9951971281e7fe813d02823b0a502c4111d0d266625d84b90109169e2d3899894072d1462c8c25058e30d23e0c7c102d23ee47ce82db1e6921d643a8f3e8ea31614311405980b21d424f1cc9d1a4927865f28bff013a2f5a4efd00102e6383a256c3b90959048e08c8117262e048a257c3b9095d2406ab6852b12024b424eec16d1e49) (ReplayFast.packedGroup 6 0x2ac93440c7958a2b1c37c8ac281630a2c005800f00b2023c2668313062218fca5083450c2614a4a4080b1015a1412058c6a70c7e0f9c24c805312a5023e112823480b3003c44680ff020a0cbc268800b011e148c058805925ce220ca21874f068a21da02cc35f00b102c6aba92e70956510a047c1fb001e2234047832f09a2002c1b580c7068a02c4073932903da46ac99486f70ec9039e04780b10a524ca4514400f80164ed4007405986221a8417d400f80b2003c291800b025a0ddc11889570c5e13040738424825b002c1bb84d100b2003c291894d017618bc5a984c10e9e1ad202cc00b276a002c007957525ce30fc291888312d230fcaba85250a461344197958524920dac402932f0b1e15042da400f80160ddc02c800f00164ed40d78c890a02227c0c28957130e1304290825280b3002c1bb800b276a0164007800b035e08c426784cd06d60d1c3b586df0dba052c29f8957144218fc8c78c510b1614a4096873d28621092096c46703f20c4ca6894810396109409c83b503ae063a07ec4c912d1016600593b50bda003c00581af0462133ca49836b068a20643b58239076a286466594be801f002c1bb800b09a2136c0639137129a0dac908832f068a32244158819047208f448b925b0be2289ca5f400b80b2002c00780fd284a4c3c0498109868e022e280952d241d002e00580592312022c291933d2522003c08488050b724f2409d8b5301ce495c1f7816d14ae382a084c36f00b103f60458a5e819b052409640cba266141202cc37d00161bb406580cd099e03f4280805881fb002c37680cb019a0a1c1a380b50dbe4fc2073cb531a461ad2066c0cb099e022c007800b0a460df437580cd01ce0d1c36e950481cf0d1428285f7080a54142c7856b041e5052066c9570c8a081c26084248197003c045800b0a4a148c1be83490dda0d8437580cd019617341e98a5f2a75032e27180cb1342130432c8059123a1d3c907894912521efc14c8226819b06bc40a93170e9e2d14359816b1f9a026650f9020809314b411886450bae078c0ce84250d662d142a380991ca60124066823b076a07bc10240cda1b6129c60240cb89c61964a82408b801601ce3088388801f002c29194e30a4a022c8c4839f28aa56bc99e8a3b25220cbc26884db06de118c40288c303a2003c2dc8073288a56b410a83450262032ca298932819707943398b5315de23a432480cb12fe1aba065c0df122245b401d857480e70dbc26c8b5315de278435a88e90a7a01ca007d29106de118c197880503a2184400794531465022e19784db0016022c047837d0dda0d844d08347016a084c2b9408b811613440058525019a112c06540cd89b613441a389550116002c29280cb86fa0d7c9e3894d105202ec31780471201022e19784db001618441be8361001e12ac1a3400f8bd20d1439c400b8116003c00580fd06de032c1a280cd2a9e4c3a066d269099e133428086df0dba0ccc8c49291113e18140c285b90af6039c04682d10d4a0334331815d2b660bac290848f01c6097c3eb870b0e0612945e28d4f04da3bb2066c0cd01c60bc40e3858721dd039e0a183f8819b03342c289630b12097c1788196819b11cc0f085288197003c644408b89a206a4007c00b01fa06b400780e72b664d3ca38929106de28841c28a130116099c2e586130c1e14a4059843d01960d14280930e81970d1c11780cb10321cbc48186b302222d12065c72f211641b41d5892113b1022ea2f808b247a4c3a045d18b28bd003e08483450bd206b4312800b23124a4407e836f18a2234c1c2918f0a52183ca2f930b088e1b74a1b800f029256cc247849126a2452c065847705a203340458443040e0afa045c1430b8207744c685431cfa3ec4452808a83bb1acc0a291ca8287281c10381e6819b246c524822307f217040a1808b04e63abc7e18dc91f8e3ecc3c1813d075a043a007d18f016610f43b2843b1276291c2a18443019a106c8258e7d11d2003a043c2451492088c1fc808703c60774819443b9492163c11183f9047a2b0c3808ac6810f56ac04580871b910fe67dc8e1502da3c22111ce5d1b1e05b472042078d6656d2084c1ad068e04241038223046b462c1c2945e840f17b45108234835b002c0d69445068a06b400580fd111a009c07395b327aa511404784d129c60dbc91d80b1226a081c2944333a7fa51c20d6c1ad0577134406341ad89b6002ca4984d10bda4e748c4836f068a5284510863f046a06b4a1a945300e62062103c8671996081a005c00b09a20ccc15d41b7924a06dc75f81791bb9002e07e83f900161484260896887f30ccc005852107f20d1c26080ab10bd0fe614583338016184c46994a1068d01664d083468017002c2688059057749a4644420d8e0e2d7202cc00b09a203f402c8829129a14a405d80c70c7e14fc510862503c6538c1be8215068a17b411a8275231e22fc2b6877f24b60da43d1879b01da0b4446881330ce60c248b6959d0a7a11ea02cc059001607ee26881a98516031e934834680b3002c1be888d00625484199808f09b614a451080590bd20d142c5918f2886529403d896480b318fc1a38ccb0bda463c1b495971495002e07e800b018e06bc6448501113e255c02c87011291031e2948447018e0d1433d80ab8dbe02aa063cc89001703f400582310c8a))) (q (q (ReplayFast.packedGroup 6 0x19426140b786364ed2058c0ff111902ae14e914701960bc204bc6a725aa122c8a34093a7621202005c00b02860de4000834300e62562045c65f04d1018e04586b30155017621080498c26518431e400b800219f405882c10686017426686630016012403186e907a605042eb406380020d0c00580490676322400085eb00c6039a02ec001068625640008343009202c404b800b01260b1402e837d016e04b2049c09328d2322202ec00b000202c4160804906760d0c02e80010cfa133433186eb191217ac073911901f10176084836d0016025c02494690bd6024c376863c8017002c0008343067602c416282c1012e053c1b689c7000219f49e68479011a201442a895904d60a048928111010e169402e41678c664412096d3cd000202344028855025a46f44ac414f812e000405882c1058a0d0c33e837d011a1bac33184cd09ae163c271886b0e9d05062f5895880bb017455f40fd8e8a2d72058c143016203f405b810980020d0c4ac40fd828602c4000834312b2271c039406380c2018a07cc06106d1032e352951104d102c6000834312b2000405880490686050c30880ca816306bc04bc00109b601241a18959011a18442f385d6809300041a180490016174c2e7953b01fa002c02485d30b9e54ec000834326823222024c00106760d0c33e814300920b1416093cd10aa025c07c810904d61d8c40284790222021c0558a670162151c57f8b41293e25641408abe825b20540438110821300040248097058a0df207cc5d30b9e03e204bc143000201249e6885505820b142e985cf06760d0c33e86eb06da0d8449e946b0cc6133440a817112b2173c0a7812d012e0422096ca11102a0444329882105ae026e0b48df48093050c2e9800106760d0c005809b09a201243b5816706ea1914378865d0d42050409683b482cf00041a18a2112b1054657794eb16050126000833b00160d0c0a1809b06be0dac1b683610092025c0ca8993042501264ac84d10baa174c2e780010c4a46ec0a882a3009105462688001054613020a7c5cf0332072204dc5d30b9e06bc04d832f0426463c4ac414183d61d8c1248199056e072a077c14101dd050e0008343011904e671389dd1f99002e1a0800180160cfc000408fa0323f1c0b38f1c80170004005833d011a0d6c04792f5016603f64ac80b78c2217aca8f863c81674c3c05b94c72add024e4718528811f0004005808f067a5112047c001067e25640058001011e0cc419e87cf137d023e19e9575294a51d42f58a21070a18fc07386a709a254a42b584008117401c7dc81691c29021e04382d505a636c479781691e75021e05982d71bde3f940b48f988017022c0478625001600049c9835b0cbe1a7c8c0833d2a620ce42e78211021203f48c4929106f20ddc99e81b30126021a07ec001011e002c8c0835b2726197c19c85cf2aea1a7434f833f0c2203f409c837502a218e209cd11500160004a9881d102224c5c09c824514cd04e698b800b222a09143e08f4505aa401a07ec001011e002c8c0835b272655d434e953103a21a7c19f83b50ed603f41ba8645025b0b4c088caf115d61c1c5794109819208748fb40ef826e05147a240e7a30a14a2059cf411b6a05a479940b191963cfa057c6fd15e502aea878fae8127053c08a82ad14420ce202cc2f12746072a005c4d1012601641bb8379252246240008331067e02ac40285b90666514c31d90672136002c85040ab812625cc000409380b20de4039808f80020cfc046d41d02221c04106405980b2022e000833f12b1016600093c706620cfc26880bb01160a04a3980590a4613043a7858e81170df431f8073283a1d3c0ac948080b34844000833f067a1e3c0208819047e08f44a68375283a276429e85490ca24e9c4ad40418e1a05d43aa400f9ff20b5c7f2400b8c5656c2000c00b222a00041ba836d06f208ac020800f068e046408b9317010201fc03c8033006200ac07781b300b20a440458393011e093c8ce82f11b021d9404688ee811f033c2c785a5121229641ce8f451fba282417c87408117140435b40598b1e00ac018807f050208842f4844f006602041bc83750e9e169448484cf0a021b742eb8a590b164d7430986330afa0e84276400f801e0002005c00b06f20002005c001001e0d1c0058a89015e271c049808a801700041ba80410c8a016429184c10015016602c8001001e0d1c02081af0dbe133c44f8185011e09344ab89870a921304004847d24261484590408f926200a4265898680b30004020836d0ed60dd4322828100b2148c40295750982449421283b50d660b4c5a28c870942323a02cc00105020db4020876b06ea1914283805907360fc435682ff0ac50166000804105020a341b683750c8a255c10384250982428c9b980b28083000415d800f8512297a005c53b08490006007800b14724ed4007800b00b202ac9738001008202da031c7650e961bf43a2404187a60422000c00b01560004007852526521cac05892e700b20bf41b588050082498422b8a5515dd01063088a3680030d14644800f04660d14117800b06d602ac05892e700b21894047863f294210f40fc94310b2e184c02081390e2214a43fa8467000214141fd81d50ec900060318000816302040418320815702c4055800e816302c4aba8a5e8163003c05880ab868e) (ReplayFast.packedGroup 6 0xa450089ff0df247744fe422791be190c53042058426089c01484e70aba141c28b84cf00c6528ca49860f067a0d040e181958daa065411a86f9160a2b0c19a8ada8387070c5ad4063899a139c0318d4300ff141c119807f0df22c1c5928aad162e1d143b4820504962b72119cb35164e2d7458c8b09158e19b48be856126e62d4203fcb5b160a2b0c1a7807e840b0adc37c8b07164a2ab458b8b4f03fe17942b0864c81672cd45938b5d16322c24563866d08e901fe5ad8b59160a2aac58a8b230bc20fd43af406389a2139c19d806300fe02cc6a180c28167139c0e1820506ea28848cc80b30df208ca102c37d298e1094359864483872cd459f8b5d16322b7c086845325f1030e5ad8b5915b62aac58a8ac316461b542f094c903fa0f3441b94f526e62d3203fc34906b20d5c12281c3166a2b7c086824880c7046403c81170056030c3c7803100fe4ed410f93cd0216093402c82530492018c37c820484a72d6cac68244849b046403c81170056030c3c7810b06920d5c12281c304932d7458c8adf0116272457a41c3a6e61be40e1424596b62d6456d8aab16762c8c4d592c4847f223c5a6423b853a0bda113d1dd005108460e18b5c836731ec1638cac831f32149b88cbe8053063c01481b3016f02dc36741b3844e06cc10842278366089c1068b5328162d5a113c029044d08d65ac8b3d15ba2ccc583885b169d08ce5568b59167a2b7459989d7162d08b61ec9524844f157426881ec836700a42ae8519044e06cc0ee8a8e836706cc113c6cf0636089a0f6c45703da271c39642278d9e0c54113422b886a088a113c4d105fa139c1138aef15b22d545978b13052a04344e2422786ea115a0f6c62908ae271c4ab40298052063a0ccc50f107a2c3a0c7c55d0a3201ee0f68d5516aa1bfc5ac402980f6157428c802903a103ee1a081c08053157426785170a3213342688507279a0ae429584e7005203ec33e81990d961a5c96d82b1279a0b341a0821f031e0df413581ad086a08945938b3516122c6455781ff1371089637d8b07069a2bca0d6c1ad1c263edc0b49004831f0d241b4836d046e00f2077ccc5172e2c0465a818f197d00f629f86ab035a535c01e80ef03c609c418589830eb1066635d82ca81f74ed407d8198835b088c0d481ad164d088e59c8aef16aa2cbc8538b0283330d1c0cc827712ee1684311419986fa0d241b485a10cea09bc8d885f90342066459f8b3516ba071e58490a715e906660cc8727108621043c48715038e2c1c56e8af316660a6ca6e40fb822e03ec110c69b0e6500a62ae85170a324f3415c833b005106b621b8d01030b10dc6738cef18fa2e7c0c28cfa805308842688119022e4ed407d80290a0e139c1be833d06920d640d681990b42250c42981c30dce1de40e34029867a0db469d802884434f342fa421d83de257203dc07b042714542ae408b95be2d6c17f8af480f701ec0458211841a03e607c8b53151e1be454640f981f2355a106c5190ab9081e582834d15e108165798351158907ee551850f153d0656340868b1675023e1ec90f7085e501422685d30329022e03d855d0a32145c26881ed0116023a0f6cb5b074e2d72047cd5510de537c047408b8352503203dc07b011615720f3c6fb13f5060e0c184e483cb23ec70c41e189a64b32045c52b0a32145428b808a83bb06744fd408b811607420e0c1c1152a29f452e81dd14a507060ea8727108243cc38a81c114a2283ca478a4283bb29c42818a4483b7077437d8a6d149e29dc0ed8a2a83bb29bc5288a6514f628b414b84450d160e340ebc6712b11067637d89fe8117133426887a30d5610944ab83b9011606740cb864503ae0ac496d92ad04d213c41da804d03b20ebc185879d0f3e465c08780dd0a9611546ed41d789a213344ab808b0c8a133c3d186ab03ae0df43b581dd068e08b44bb8277043a188c3a880cf0b0e246c1da82d323a9077619e95310672173ca9741a98df606a40cc41d789a2255c273834906da14fc118862f03c6075c1a3821522da26a44ea896f136a24bc4ed81db852e44720ebc33d15522cbc5898ad9114e4ea4050810d1b29022e27382fd062a0c6c1b58375124e1dac11882930c5e10d419e8aa916aa2cbc56c85e3011507562fe860914c5065e32d88b280f7065c03d855c81170434341407b8a2e14542e590cb0b9e1734a0489c71342099c05a807b005a168433a856903aa0d1c956831b0115075626684e726fa073413181d1035a07260e186fb15822bbc5a58b21111e2ce20e1cb25167a2b14579888f169d065e2ae85190a2a145c0cb41c18df6296c97c8a6c836707244ff4197899e065c266850709ce271c0d981c1038507464ff89fb03931bec50041c386fa0d242fc81c30c360d740e48b3f16322cd45ae8b090a062bd20e4c727108243cc38a81990cea15e41178347038e445c579948f1559071e37d92f9165d070e3bd862283831b0449381db0af106ce19e833b016a00b4a9741ad958e2c645ab8b27137a2aba0d4c4371649066658986fb162d065e4d0953a832b226c2d4418f85b24bda0c2c2d9264105d64b0883082e304144e84015826a0052096c0e3025905ae27c878a829f19742bb41438c3607020a0c3150dc104b602a81c2822313a44db41098cf222da07ccd550dfe2a42073c55328e1019625a80648197)) (q (ReplayFast.packedGroup 6 0x3ec59a4171a8b2280207dd45901f6111459f40fb862a03bca2c84e70cda05ac41b88350ede1f5422f810d158e2c6456f8a7f06822aba047c6fb0166097c25f84b50a9a023c1ab85f525e61f92047c293165e0a4c12f84bd097e02cc34d84b50a9a127c27e946b167214444fd8b13088a19b427380fb011e134c4a78ad8811f516418a80ef0fae1a6c5608b0315b211d414e8799129e0d044348b2105ee023c22781930ad216ec12b87bc81df09fca8d40e18ef62d42059c25f096a03bc00980b30df62cd2059c25f0a9a02cc19d84bd097e038427e80ef096a004c37d817114fa33bc6048c53299220dc3b78a7f067a2ed20b8c0131402111419d849f09ce050e58c8adf01f719b4a5994c881df0a4c12f854d01664e0419184bf097a12d427e816101c22bbc07d80ef165d03ee4958b5681df139c5ab8b3916261b4c577866d01de111434685e101f6170c30581b106762f3207dc44515de1a3437388430fc249da077c44515822d2c170833b15b103861ac827f0fca1af41be86c303c102ce149825f0a9a02cc9418697097e12f425a84e701c203ec0cc8349104e09fc0a1861b02e20df447092d70d8a02fc2c9821f073d038612f854d01664a0c36c80ef038e0d240e084bf097a09fc0a1861b06fa061447086c525ae038410741c781de097c25a854d01664a0c37d8b3f038e2cd2077c29304be15340599283096a1b6411540b38526097c25a854d0db2139c05992bf00260d2411181cc81670a4c12f84bf097a03bc13f84b509ce02cc41381dc839b2bbc5278a770fce29b2059c29304be12fc25e80ef04fe12d436c822b0166070637d87c8816713f436c829304be153425a80ef097e12f413f822b043e333c4e5831b016610ac0fb947307fe43da059c6d90df602ca0ccc6fb03ad03ee51f80fb151d03be27e80ee82e31b640c2834903b903ee5278a772afa29b2077c29304be12d42a6821f08a2333c0778341096a153427380fb0d2a44840098aef02e2286c01e8a2b10ae293a0b8c0fb00264afc1a482b681f7066407d824d06d205c20ccc34902e30df436285d881f74c5c36c84e70cea17648d886b901f608bc0b8823112ae18bc111417183b6075a07dc17109a6198a077c29304be153436c821f08a212d427388250cea06141a480fb06c24db486580130b962bbc2b885790d8a068407789c305360c948cf87a90cda1dbc5368ba921e2339207dc6d904be061425a854d043e333c1b4824d01f506161be831b068d03ee36c834706920a4c12f854d0db2087c22884b509ce0c6c0c2857107fe173427294a50332195415b80fa8333139c0ee820f15de4af40b081cd214e34fa0c2c31b06920a4c12f84b5252e1b6427386b928d608740cc81c106360d2436c84e7030a0ada0ccc31b0692209436c84e703ba066436d866d039a061637d8184839b4af4693419989ce0d240ee831b0db220dc3e18223039a06140cc81fa856f1b6411141dd8db207740eb420f841e4f743fc42a38cb60bca14cc44507210a4e12f84bf097a23346ad428b853a21a4143c5bb05ed09ce2f3841f0b3e47dc2d688fc831f063c5a94271803655d42e2426f95ee2b8c04e8b1484cf006c555425f89fe00a2125c01b13f908d622d89fa844f2b0c5a68b2316622c545ac8af125f21f7448a408986b60222112cb0716b24f9c599421fa9c609ba109c6f9162a2c8c5988b05158619b41a78474841b078c8e48308840b23e48cc41ed8676070a0ebca7d14e229143f38a5283a316ac36741cd963a2b9496087e71635072607f91cd24c6493a0d6c699249906a637c8b04832b1be458a4173854a0d5c3c286a706fa0bcc17a81250fd504660548a0081f30bfc22440b782a2088a014c4fd005101fe0b98e1080c7208c39940338c4a01ea014c20d0426139c014803300c601fc500838b0aba145c07c8d4327a602a453d8a9114de299433487d3071901fe27380290066018c500855d0a2e157428387ef049207741b88d791a864f4c11388410e2a27cc4ff92f713c9018e031807f006627fc054c6f913f901fe0198a0080c700a4031855d09a204646bc823504bd018e01981d0807b176c2f08a5a806708342ae802909ce141c01e807f006602a428a8d350716528c3078341032a018a054c03d005201fc6bc803380f6145428b838b049200cc11a80630152089437d8b33167a2c945798add160e1a2c222838d0536075a054c7ed044500ce1a0803280ff0cf401e406396322d7459f8b3515be178439a403d805200f403180a909ce350c266851700fd02a608c824a80c702a401e85150a2e018a054c03d09a2099a01ec4d1005206a403d84e70a2a145c267824b049214ac9e68033043e02dc158831b25720f1c2b68567072616cc01a81cd030a072401e8225086900f611b81ad015200f20c2cb5716ba2bd45938b3f166a2c240c288d90fcd06a601484d100f60e2c102833b0a2a145c138827303da0f1c1c9802f016a06a44ab4273965e2d5456c8b39104a1cd2138cb5716ba2cfc56f8b35123e1cd2137c02f006a0f7445c424b846a0d1a08cc2c90067045c08c80330495099e6bc833b04bf356c491836d2a61094e4f18b52849b0f64a74424b81020e4a008c237002108d618d82350d9d092618a869b249908d6956831b0cbe15b41344205816e0f1c1c980330676045a014c20d040a) (ReplayFast.packedGroup 6 0xdb433388790b0611d444540278c22175a012c025067e22d2012c2eb116a0b6401380250686059402a9575111221e443f88af00d601a4036806f117a021c08ac7010455021e34083350a0e0b7a02ac34506860b6402a88c1058e233c46488e7118a45cc17f864f11b90156442884d068601a4012821522562224036806b0642009c0b2811500aa014417a808706f20be44b381c285f30d2c43c4087909a015402980870c890bd61b6807306d10b1e47988ed1192006c16342eb803622d216cc0510502015415f42cb8df222ba163c8cf058e239a13dc20304f61854914423b8d3608ea113c137044d0b26035806900da01bc45e86fb11690b0e00d88ae8583281485e423b80aa014c11d42bf8c2a022215ec05500a255e215dc05700a2014c7b784111c990ade20e90c084770c3c11d42a180ae01543079482841355d4308917300a201b4140836104110a4e34888608523111c34c8732817b02f47484271932e3452131cd7f16a9095e3389536848b146427084df0ba219749b5404987b2012491b40b78a9e02da119c6210f89075ea448487252d06960eb81a50466092c0b889f68467092c119889d04ae2bfc152824516921a841b1858f11e21cca12bc1d7168e144c4fb8b4703ae2cac0b588350f12163c11985230026095c5a0826315aa1ecc17e896a84c7075c119852300264acc2c742578466149458f81d70a46004c59b89f702d620dc3ff88350b1e092ca9c8849052e166c33b8ad48497075c12581a596921bec37f81a5168d092e125822b168d092e57581d70e52095c1258afe84af075c2ed89f706762b5412b87fb0e2a241c95a425786b620145a093890c3a2c7c8918abf046624542918b368497075c3949123157e2bac4fb91f1234a20ec0b58b2a8467075c1158b4704962bfc12b8abf0402098c575834b23e21ea43bb87ff0df62d24120823284c708ac5a381d70df651645a4425784562d1c0eb851322461f42125c22b168e075c1258b4906b64afc3828b44849708ac122cb470df6075a119d2831681075e05c8b49168627dc1198aff03ae2afc891800b245908ce308938909360cec0004231850201ca0ebcb4301722d24aba8aeb046e08c42cd823304d60db440281d6846702e45a48b430c22504a118cb4301722d24aba8aeb23e21ea43ff91ed168220141b68cca81732d0c05c8d790b1d02e62c7801b16860b3c5a38abf0c162a940fe85e313ee08c436a8b2b264220dc3bb87ff290e2bac1a8876d23f62d042b081bb0602201c1238395082a0f2c05c8433163d08c62838aa513ee006c5a39487059e2bac55f868d06a2182c37388410e2a08c20ccc1990a5108c69908b2a845f21a4a3592ac8457006c2c740ff81fe4a32114c3b92695089e0ec82d70b21088e238806510a1048623481208197032c265421d878628542c688088427538c051940e841f0efc72842058316062404241fb89ea4be20eec69103b907de014855e81d316ac07441f1862a014c02a894081d303a41bd863f0c6e13f420385eb28f201ac036806f045103a631f863709fa101c2af84bf097a03a40368229008503a631f84fd0abe18dc20385eb01d223840f8947883db14740d841e19646027458d41dd8c0e06ec3ba41db969a027459641d7957e24dc5a041cd8a3e156a0e3c4b50025070e48c809d1209070690c94108363097c2ab4199a8d217ac1e99395236a10b404885212259064e33a86990b424a0423e86c682e71b5c8b3414790aa1a841af89852afe0a74186814710b905c600d834300025162064d289246a03220a1c14313f6092c00d870b0f0e57020a1c33f04e102c601780b104be046625984b7119902c612f802f096e12cc2a6811902861b6438f84fd070a111c272925b02e20e1422384e500c2288431f86a7043e02c41a34171867a251c0b940b18bda0a8445f80b10939050e8d78281231e4cd431f8d4104bd046612f802f096e12cc46683850c82153427e844709ca350c08c881f067650c208cc369043e0df4228943105860af433e8c552689030e19d931681132884131402f805e0224a2c80b78a9a097a044c08f0112050a051d3ab08561864667408984be023c4c8854d005e139c27e80890676081405b878f115a046419e86d903da1be4061408982e2264404480b7115a028c08c86d9042608ca044c0891316046436c81930bda0a2469a834123ee084c0e14193868e0a741868269235e02ac1b6838509ca197417b819326e6072a0c2d44307ad05c60a692f30256131c018802b079218dc45c40a385020d7405140b7a4ce24d48d7942b0c7d02260a9946b05ce21ac38e863709c900be047825f0a9a00bc05b89911316050c044833b245a0cf44b88291103d050e36c807a816f00bc12f808f1aaa153436c874b0b8a004c91680b681670cec1ac943106f900be12f854d0166126c0178b35005e097c2a680b3093613f424f84e714022cfc222833b028500be37c808f09fa2cc458a808f04be262c05981710cda1784ac6854d0936264436c84e70db6061401780c1115a0cf419d8244830b20bc874958d16760e34591886326e6333a0b8c28106760d642ee40b389fa097c2a6808f09ce087c059854d0e9603ee30886f506da01ca059c6f91a861edc36c9373199e218c113408f8526097c059854d28b212f425f84b5011e2d5c24f84fd02e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4c11c862b0d62472a011ceb1035e372c1bb816f027a0de41fe81e300ea00ec071804b01e2008c1598f97109e4f447e9874103ea1cfc1d4805280473ac40d7837702de0de41fe81e306de008c32540759d62372c01d81af026205240aa8f3702de012c0788075023e1d04040837905060ff2040c1af02ae04e41dc8fc880eb06bc0ab813902923cdc040846708d211ac7e8815f0f1900ee085809f035e05b4174864b00763cdc16a837702dd00ee085809f02da01d409f813905d2192c0d780e305a20524094818d261a00ac1bc846710b255dc1fe851b01ae0abc01d86e5117504fe174864b035e0b4409f8f3704aa075c98682af0cfa0ddc9c380650dca022c0b7413f85d2192c09f82d502dd0ba61b781ae827f0ddc0d74075813e042c03a810b02da04fa16fc9511fa504fe04f81af06f20ddc1b783fd02de192c1bf862f1f9100ee09f852b0216027c0d7816d00760de41bb836f031606241fe816f0c96078c35983bd05a6548c7e98f9f127e3c5216dc2e901ed0b0627185d107b25254294428383c61cfa04bc30f012d06f63bd85a106360b020a5c44726fe052c24c40cb82ae1544065406f80da097c037410f837a1d9c087408980362c5200ec01d017e0a0c246808883e312d40d8416382c607c216cc29709460b2e22285610d1e1f7a164c657288d0b1e4af919b08b109e63108278858700bc2af42c18cea1a5c3fe926f0ef64784a659281063a1fbc42342bd84fe18fc2af828f051a01b211ac2810c7d0816223851502570e1427240e98e122d72031d48501d217d4031806526aa04aa031c3150d360a9403141e78e9e06920cec28f003903a62fa869b0cea4862054c7db0349011627c810d0089017e00c8a0100be27ec0f3819c80bf006450080a913f21a2402f89e703ce27fc07488370ffe0af4102823510c227aa15ec01900be08d44134205872a079c4ff80e9105e0064500805f13ce182c10289e50bc607f436a80a913f2158440183cb21d2190c2838413196e27c211ac1e713fe006450086f9290e27f2054c60f003228040f389ff0df2171c4fe405f803228040f389ff04f6079c4ff8019140202a4140820513ca079c4ff80e9105e442c00c8a0104fe017c4f5948f13da0d641be863f0d8a07da102c1e713fe006450086f90df627f46bc89fa83cf00645008787034a006c3a640e9803228040f380e913de07ec4f940e98032280437c86fd13fa03a40d24019840a27ec0a189ff057a006411a89f5250627e4347820513f617ec4f98445028627fc33686d3245a51644f389eb03760b0469784b10b3a0e5c4fe936d13e10b06a2c89eb052a0a6c4f4833b13d90af615e851903490af610289fb028625f211ad20713ce08d429389f10d3e050c4ff820513f6176c36982bd2702516494186ef13da27ac1cc89f90ba2080434881bb0e2e0cb40ad90c6857b050c4ff820513f6147400c4235828627fc11a8205840a0694aba8cfd0d0e1712102ccfd028627fc38389fc801b003410240b1801a02c2139c00d04e503be00680ee8233003408c421f801a087a047c00d011d00be006802e830700340c142bb801a169a15bc00d13310a86006895282eb00340ba4285801a17ca13fc00d06f503ae00680ea803b003400e423b801a1f92107c00d0c810826006890a83e3003447f41c5801a23c20e1c00d11d5021e006827e810b0034142406f801a2392036c00d11c101ae00688da80d300344664057801a0f6a02ac00d118d00de006803680a700340424051801a0712007c8e9001e14dc01280511eaa3d8c1698f6880a3014477290590e6e4142028c2d705b6423a007c0511196003a028c8751e8100960f289df05aa282a00cc709034900360288057003210ac4488055010e003462681a4801b015400680690a120094009805280d3003444c405580d601a4036806f00aa22f2043c025059200340e180871131070e0288057003210ac4484087804a00340099173010e069400c805700a222d4450823b072e02f40e190c1086e13f444541c380ae014415d84690581021e4c0802480a7006402b805100a610e415b820e8033213404380190036002a00cc01911522694043c06b00d201b403780550a3222f202ac01911521bec0e188b4801b0064035806900ae014c036806f010e22a43ab88bd001a125402a81c38dfe0b0a006c06b00da01a40378757117a00644548087096a0032043c06b00d201b40378757117a006425440558a3a0b22012c8a90033015c02881c30412009400c85510aa647f405e88908033021c0f882090a560154035806900da01bc00c88bc84f71bf40d24025810e213401284fb09f20824074897a8413082401286fd0412189405c420980aa01ac034806d00de22f20e1c05500d601a4036806f117a070c104801884970cf41b44019804a015c442824b0df222bc1b880e9115622844458945004a17842b0889900a2224400c888f10f209ec3c782bd10e622241a4875e8477213427c88948413009402a806b00d201b403784088387021c0e180530be9070e150805500d601a402b805100da01bc45e88a11112021c344823b10fe017c0f8887900ca0cd400c850723f9021e02a802500d601a4036806f059622f202accfd010e0154005884c810f146402ac49b109a015c02891fd098a0d24a458611004a224445788890412) (ReplayFast.packedGroup 6 0xdb404d80c506f20a3c146806f0332003c01293170151009600d8289051e0de4a43828d06ea01bc062809b033246d41408219039e003c11d812f28ea017c0d28211004a23d42868b3515be04340254025804a039202dc65b12d9003e04d828d05120dd4048833b018a0de4147948700de06648da82810432073c04c801b0b560da433e82b107fe1b3c36492970cbe444c134815b2476003c02f88b100b60792007c369001e036a048c375018a0de4147828d00de024442881d0812317ac147828907a6024420281670f8e044a079c65b0335015602a816281d7251413940e990d6220206ec6610305036636985bc81ab1b54170409b86f20a3c146806f1382026606a8099029a026c034409981d6184c06c837506f20374074836d051e0a34a43806f0502006c04c876d01e502661b6828f051a0de41ba806f018a0a04933945b0c6a0262079c111007f00fc02f8713156503ae07480d906da0a3c14680d506f2521c1ba806f018a0a0400d85292932503c1b8912501d5037607480d906da0a3c14680d506f2521c1ba806f018a0a0410c80dd224a05341e7821900360664075c05f034a0844908921509e61d4c28640e986da0de41478375051226fc4e383f70c660ffc88040e58dfa2bd206ec5eb00d20f14a6291b881b72b845598af315322b9c0d287f10345036606a837502a606741ff863727ba138a06ac3790e9e0a3c146806f0349032612f855e818b0a341478699056e4892060c5eb0801026e1e291dc80bb013c02e409987fe0b0426f4075960a006c583405d81d22d5a027c7010dfa1c0c1948b52809b000402f400585761b3c2428004809728340258edd05ae3a62025c2d505a63a5201fc75300e900ee07585548073195c151402380f6101c3164015897a16c43674009a69e000e027800900464f3479b8dcb1f1e00ec15882cd058a3e5c7da803f000601344e68217002a3eec12d887b05a23f240ef80d5026a012c01c93e507723f3402e946a809b093c8a14003807e0024011803b058a3ed41668f9703be0ac47c793cd1e6e372c7e4804d00063f34a35805d1f5203940f5824f01824f5c01686a50ac901760ef80d5026a012c01c821727ca00541d683bb1f763f147e9825b09060872026c009007e008c01d82c51f6a0b347cb8f8f279a3cdc09a804b05a20b547dd825b009a00b401892e5018101360048fc91f1e372c01c856524d627347e983a5042e0eec9dd403f8012008c01d82c51f6a0b347cb82b11b963e3c9e68f37026a012c7cf82d7007e3f34a358fc9009a0ea41d683b31f8a3efc241838127ee04c2026c1df01aa00e49f2403f9e6e3e7c16b81df1b963e3c06a81350096000c7e4819103be0ee40878127046e450c7d440039b963e3c06a8f37026a012c01c840b00063f142118fc91fa204a4090403b80123e3c7e4803b1f9a15142af81a480774c5c011400980760dac026812d03ce008c096946b02a60134004805d09060f02004c12d004621ac01d946b0cae0b6c085804d102a0024233846f07c61bac9ec40098fe6088c04c83b3080600fc09b80f3009651ac0628de305ca03645878227001211fc04d83e3023e10fa062c3b3007e04dc079804b01ba243411387410136047ca11404d825a008c02685cd0abe21ac271405da02e05a470f404d825a2054026855f025a1fcc01d8251139a008c9e6810b10d6138c31785d1070a032412d809b05ae0d74577404d825a205401d804d039a04e412c811d05690136096855f081614ac096803b004651ac176869b0d4a1a9c177809b021601340ec813702621fcc09c84210846109c12c805d09de11ec87789cd01b6031431787b5088104e6096855a8263054ca03412d86de00ea08fc1df03c6047c39089cc82530ee43a0873b232e08a406e8de280eb415c3a98f6705ae423201dc0750046385c0b4803b2011026e04d8fe880eb013c01180752b3e205204cd01302d2386a03ac04f004601d488a810b01e60bf416a813710fa1d0c3cf812901320c240ec81e3139a1c8404d85c88133013c0118075013104a6027802300ea445408580f310fa1d0c3cf813705aa047c0ef830901331acc98b809880eb013c01182b1059a0b1440a811f03be01d49e6810a823f3f7c0b48dea821736e40b48f4681af1a6403286ca8107019495b40818792254203ac0f305aa04dc182887c809f008c01dc0e3295a540c915944a804706bc071802306f20ddc1b783fd02de192c027803b0292063403a82d126f64c3203ac1af0046038c1bc83fd06ee05bc1b7864b009e00ec0a4818d0a56078c03a81390d660514184879d0f421eec3c087b1137620cc18384af081608dc233880a80eb06bc01180e306f20ff41bb816f06de192c027803b029206342a88730809f078c0d780f3026e0b54306887d05621d0c3c1879f10261ebc18486b3027251c4295855113760abc06f862f0dca09d43878353042a1b64685403b9d3e05b46dc402380ea3ac46e5803b035e038c1bc837706de0ff40b7864b0102008c7e983c9078e04e478a8403137611541f28b0c804706bc0718dcb1d6200ec03a837907fa0ddc0b7836f0c9602041d4808300463cdc09e80d7007218ac35891cb22aa08dc11c804f1f3e04b43c64081827a078c06b805301023e5c0dc82170f2e1e743b08781035609d47cf862b05bd02060f481f51f3e)) (q (ReplayFast.packedGroup 6 0xcfc43684b50aa60cec04940958646017c28a9375088e4544272823b0aa617342e8836d067a0e14a9d81610a61024e03d84b7096604641079431103d01fe2598515088e087c03f869f23ae4a0c50b83a122c61dc404a407f8a2a087c25b84b3088e01fc0498119040a02ac24e80c501d60e82062c0930232332a049c4b5016a2bbc9918b5326e235543c38cd280ff1a8c33f93750a2a087c22884b5016a01fc049834906d20db406280e281ef083c0f782be81c72bbc0c7932316a64dc40d98b0102c2180c37388410e2a07ec0848cd28127120c351805f096e12cc25a80b50a2a4dd42238093145e017c25a80b50a2a4dd406e811906fa154c1c2916881bb2bbc0c7932316a64dc40d9816109ee42c427f8a228127021c0498aef086a063c9918b5326e206cc0b084f72162154c1be409390c60df405d809280ff12d405a837500fe10d451780c58c2a0e2203fd59f06ee0dac241805f096a02d428a80dd018a01fa06ec375096a02d49ba8a25040a5294996834125cd03163b5921103ca13fc26a894b144632dc20680b1135a265203fd00300fe3c1205dc0e328aa266a05bc2b900f502d605a82b901760d9405b80ce817702ec05a82b90aa60312067c5150aa90316ab0862524d201ea05dc5150ab613fc05a82b90c4a02ec293807a817714542ad84ff036212cc05a82b9088e00cc34f9283093a0e849c1821e816f13fc01940b5816a13fc22385150156285c9ba805f016e13941ef942901ee0de409d928d020200cc002c1490a2a111c27290af110e249c88683c3105a062c00240b7816a13fc28a80ab142e07c401940b58a2a4dec07f91630aad02ae07f9163036102a635394f2812b14748a2403187ea05ca016c075022a006e02f8787045602541f0801b0a5602a41a1800b000200b401887db068a4c3a018d3fd09824cb4223812a805b025405492690dba0d1400d852b0686000400585e9067e00c41b7809507c20cfc10f9189072617a41a1802d00365334aa3832f274e0e142728447029e1d2a018c52b0002087c1f094cd00620cbc08b85310a6a255a054c0750e1600b45ab402fa45a149c30e83d91b02087c01793aa805b0d0c0a18c4d0036000419f821f2506163c04a83e10bde19e41a294cd005a00c419780b5022e285c260810b06de462426294b0812b0cfc04a8d070286006c586926904de05c405b9458812b341c58c4089813a2cba03acd0701121b6419f80748113025402f80890bca006c050926906862cc456d829703fe0c8c0868671125a068427f87a52a8e00041e3821f072502561a2826680fb1464000406986320c5c0294059a8aa025487d810702c901265a981612139011e7bd905d05ae427a020c553011d00fe1388d55131d00d60238c5f1aaa3172017d26724b601f447b402b8566085c5bc402783b62c02011c05f001700bc054800b02a621ac1738069079218dc271400b818a0de4007802b001602a40138049019e0464295837506da00bc1408289051a189402081af242202ec3f481330a3254f426d80350046559419f82c9145d008e011803e806b20a40d78035065e503c228833b036e1e8c207911b16460c0c567403f807e02ac02c8346818b003c0158517001500fe08d803e8093003c015800b005e0a04062402b80560124017800f24d20232015c02f06f2156a013c28f0512531c89583d5005e51d4270828f05124a1ca63912b07aa17ac013836d28ea00bc1bc828d01520374163802b005a0dd4140800f27d24dcc0e582f102ea28ba06ec153022502a6017800f06f202a42af800a815300bc00783790ab214bc2c7402f8152003c0878049005d02a614480a90a02531a054c50109fe069436e833f06da02a41bc800f021e0124140821f01ba0d0c14485e9065e533206ec10b0ed6130451786a701ba53ca054c379001e043c088931704be02a2088c00f021e01241a1802f805e0232024c36d098900be1bc825f023200bc024410f816e002a085c00b0a6503ee007837c81cb09fc06440db84fe22ac15e942b019103168a194732a0502e6316805e815f071414f409f801e356a04dc6f915b5026634a846080930de40fb80490123146407d404996662d742f38049164a4dcc5a78561231e2b1424f80910512003c08c8aad167a08440fe850f04ba1f8c3f087ff0f72210c8b58b17071a06d49a68349078a52ba048c5e700922c949b98b4f093e18fc2cd8091096e0a6459e40919ab62d6431f859b08ba0e149b98b4f0bce0124592918f158a181c041805f0542131c10291690a2a4dd40ad82e724b6139c076809f294a0d0456e810d0122026ca7c916f0131026e20684191c7d02663a3817c81231a243038f211de63914207823d251e53e2041c18903160de4150863e80df1664a3d8594804b003c31f8083067633f411b85a300de00942d1809115e9009619d85a3046e020c037800f063633f41b4837d04fe006c012827b160d009619d85a3046e020c037800f063633f41b4837d04fe189400d834f013602e401280988137189437e80b8804b168c4a1860b0b36026c8f680251a7247c428587aa8137182c3fd916f21e6210c8f88cc70e4d0266041801b046e02bc037c31b0cfa1a6c14e806f03820a1a048c59b01221fec8f68b50812343cc8f88b0880df1a6c11740258b36168cacc400f91ae0a2400d800f068e) (ReplayFast.packedGroup 6 0x462013c0dd0152009c0d2861100c1049e1b0861f004d04861ad80a8823f12d403d411d832e0f2402d4119933e06c2087c10f2725024634d83150cfa1e6414e89b3129e0704232856d089e0bdc04881cb050a06f2077c315014e4b6c3cc84bd097e16cc00680ee82130d342df9164819b02a425a8116809b0db4054402781521bc402686950d3e06943db81010e0e2cc40138b04815303341aa80a90c3e52541b3801902322d4c084929d0035046e043837c819b4e1403980cd0233146426240cd819a04645778519266d04660668119100a09ac5818ac1126e2d2a08cc10f0a321bca066d385003100e618a87ad1886065c9c8803903de033208bc36f03d9043e1ad80a98d421a5400c804d065602a434e867f0676043c08b84c50dea2d4c5778b4b01562c8456c85f9052a06ec1cb86d30cce12c42228b2e822f1464026410f821e1a5400c804d0d0e2b02087c04d0a32464a026c69500320d6c0d2804d098a224c055404d8d2a0cec02640c5821e496c19c40a98152069434386950d3e006459c40a981521a544498695067614ac24d800101521a7c3838a78815314ac34a869f0676045c054849b0002031208bc695003100a6014800480830104621411580ba0692089c11303164442089c0e728e215440bf411186de2162087c20b251102e657a80cf0df22bc2029c3c902b2014a016c02d0171042e0169226818f00b40634109805a094a02ec02d00b904160168262807f00b401f4101805a089207fc02d0c5903f60168d1e81eb00b488b40eb805a30aa071c02d167903760168b2481a300b456240cf805a2bca062c02d14f5030e0168b32817700b45ae40b7805a2c1a05ac02d169d02ae0168b54815300b469e40a7805a0d1a04ec02d15b902560168b1680d700b4556403780d654c40ba833907ba0f7c156803681230a9ca89407782ae0202013c077004e2d1203bc07700322d4c5788091012a01ca048c749050201ca013c07700322d4c275803b01220d24402866d088a1b4c5788749004e0a6c69a9093155620d492c4091807613ac00c8b530cda2bc414d80a70e9234d4555407780ee0a6c578408d805a023203bc0770cda11145ad868b040e024452084f9221102465ad8207214e017a03bc6f90e96027400c8aef0e0e02442c74073805a01cc00c8b5516a62cbc369929d00360c8c436835b16722014195805f09462d2c590816100ee0cec1658aef052a2b6200dc02d16aa1b4c5978b0300362bbcae18865262251640a38b2116722d2c28382d915b1009e0138aec805f00bc8b44097805a03f2049c02d29b501ee016807a8113065458c4031829a00c203fc5210d9900ee049803b0e0e2bc402f809300fe0224308870723e21ea43ff800b0bce332c31c92c316990256135836d126e20145a640898112024e04f807e811314ac36c808c80ff1c2437e8b57003f00ec3848aef0e12224c03f80890d2a21c42cd801f1695022634a85a110e101fe449803b046e4a9401d870900fe181c100823706461b4c57781511146229c56c829b03761a44337881d2366295449b87a90f4e04dc0f187770ffe4a7c12391ed052603d4068846d0762494a03fc709169500ee01d88930e121bf403f8b5715b20d7ca2c8097028d01fe01d87090dfa19bc14b8089012601fc5ab88d51641024e38486fd16ae529c59c40898e121bf49888b5680ff1c243698b4b00fb2cbc284880e80c31c24590403baaea14ac36c9487011900b63c3802c80670a5caa64031a52e1a6ca08402f8ab60e1401d863680534dec28a80310151006e0448b028033006c01980610bb61ca403e8467002601fc561851928b24a0c0d88af1169a00a40dd8019164645ac3fd8715005e4ad456d833b160a26c4598402f8066018400d801909f22cc2014c519005200ba03fc03300c2492c394407d80c21ca4019807d06be02d400d8b3a80fb018439480330036216459d4077a8b2051c03e4075a6ea13f4a8192850a2e016417182130aa9018600d804980ea2d6201ec061000900d692d80088067006c03a803280371bfc382801b16ba1bfc00d8705006a0c8c112803d147900d651e86ff00361c1401a8af3007b1464a2c4035947a146437f801b0e0a28f401a8013160e0d6c1958b25167a20145a78d0322de2034400871b0bfe189403b922d03620cf419d8ac506f20ddc55682630c4e06ec2ef81fd0c620bfc8348242806b21b458340318cc20a9c08282088053475c32e851f280618748578337273a5012002c035088e1454002802901560d9424a82b9043e02d49ba81b106f2062c0c4836f006218fc1e18951092e2884a5e939d115900c621a80dd07d9001601480b50a2a454450b844709ca17442e6803504be0de431e843515de42bc05d85d5079613fc273937506de0994018800505720372002c0b50052111c28a915109fe139450b85d10b9a00d412f83790c7a0ddc9468101144600143674031949e2a3454781d5007a00c44f34029806a145419f804922a208ec1b780288093012401a80ce8093145401a80ab26ea12543f7899d05720cfc014818903160de419180b506ee01243e6856f10da145419f80ab016d012631f8048806b01fc05a80350186025201ac51500fe0cfc436832300be12d405a937527ba024c8b480c506f24f5419d8377070a058401a89ce818b14542ad409380fe))) (q (q (ReplayFast.packedGroup 6 0x51ac18a84450d164d5c2d0869b01a202d42b089af05160272010c00f002602ec00a84b501c6005c05b806b03fe12f41ae80cf0212009c28b8075043e06f41d1824c802f003c1ac80d100c6005425a84bd002e008419d809c8043033c07180c3088a004c05d82b10ce2035405a86752502532c34b877b03e60e3a00bc00f06b2034403180cf002a12d407180c3088a004c05d86c50676027433880d50ef602d2007c015002e018c0678021252e0cec04e800f0d721afc36283c900be03a401c84bf0186043402581ef0ef6003408d957a8073005c19d809d001e16ac0098114801f00e4007863e807300e4068801700c6033c00980bb002a030c338802101c6111406a80b5009e02ac02883750ef5014615880508073013c00b80150676027401c84bf097a08d406180870156014602f9317021a3ba43158f0e809f005c03180cf002602ec1a880d1059e005c1918063019e004c05d835101ea027406880150156045425f84bd0186021c02f9317055500860328014802f00540328057034a0144068802105fa02dc00b80cf0536004c05d834d0d1a038c285884b10861e4c16e81b5012647ec027405780a20344010831b013a005436282fd016e005c0678013017612d407180c3088a19c406a80b505360d34346954d066a1e44085898905b90146010831b013a0c7c18e82fd016e005c067829b002602ec1a6868d002a00e425a84bd00da038c0618087088a19c4aa6879110820b741c681b52ab6009a01cc1a5002602ec38182cf0155008600980bb002a019401081a50e0602ac007807101f5008605b8017019e0054032803901a2004c05d834d097e12f408d808704fe032c2a980ab12ea017c085807501fe188411680950efa5024010403981c6004c05d834d040247c408487a9004e1ddc3ff877b128a02d412080aa802f005400980bb062a1a6c03280e30d16005c32d829d054e0aa408e805b0062027417881ef007203443e58a15066a161c283810b00ae10a201cc015062a521c055801301761c0c0d284bf001a046a00bc015062a01949c894bb0206088200ac0150d32493400b801301760c54067835101a20b3c18a8013002a001408a4015802a069400980bb00a2521c01c405180ce02740718013017600540d28061016a1a242b086d5019e0a5402f87f701850056071805100ce027400a80c880cf005c00980bb25b60cec067834d016d0056367859b032e005c1a480130176018405a86890ac21b5400a80cf00c6310c03380b7018619940da82970b0100560c4818b06f21b3c0cb80170692004c05d834d06a202dc068820b067252f400a895080a30ddc064401780c202d400980bb0daa005c36787ad0636033c04e829506ee01bc07180510a0e142c0d881a480df005c34c8460802f16c400b401d836a206a00bc0170492033a00bc0130176018405a801d0d9e208c0cb81ad002e190c42090f300de027407a948f068201aa037c01d035a038c00980bb0daa0a5403080b50d9e208c0cb801700a3023c32140398e0602aa00bc0e30b36004c05d86890ac21b54283850b021606941ec90f70362030c006818b2922005c2228465072a02744088c150ff5007616880130176018405a86030d120bf418d831d063e014404e829500de166c35d86c12542034400e8039108a1ffc2bf8395029500e618f80130176018405a86030d121b9c2838ad300fe1b4200ec0870b36004c05d8061016a180c34480e3010a1c9c01c810b0156184c00e4085802602ec301884510821ffc87988492a4e009c0da80bf04f20212037c31b013a0a5418e80130176018405a86890daa19d4363869901c601bc0558039011f210c12b80c2810b08cc0359361016d01be18f820e80c31a5c2d08460807317f438186e7034a141c00681b080270184055808f003201bc0828013010a02d2009c061015601bc315808f01a200641358099002615ec01c80cf23da1fec879810523e20cf405b40398d2a0d7c18a803906f9026603080ab0032019406640858c2e2614a3e406f80c202ac00c806f010a185c94189850325021603080ab003201bc2938027011e0344042806b03fa177c05a85230522554450b945912720d241b6925b019e024c6b78773208a105c736406f80c202ac00980db004e0184055808500d6177c00c808f01a2180433a80990b42310c2cd80b5019e01bc8f681a522de10e49d940db80c202ac00c808f01a2187446a9389019e02dc49b80b50b420262042c0610156006433a8084819b0184055801901b60d92042c0610156006434a808f019a1b1c36487fd0026071c25d84b9063a149c0d28085004e10e406e8093039e410206ec6950e4a1c6494180f30911033603080ab0b3601bc534833d00c202ac00c8c43112e0bf4067808f01a202dca4f85a1016901be03080ab00321a5404780d10c0202a409091d7038e03341a4835f016e4acc44b80e3019e03ac10082fd06e607743498795036202d40da86ed0b320e1c03740db8a4651640e48a16811f0184055836101520694891870b00910186087957519fa0402013c0dd004e2c9c37e81a50df22c8c37d8b2104fe023c06d85ab0385009e03081a501520d7c013406181ba1c243838b2119fa2c8a013c02700c22c84572835b19fa078457c406180c2432c00c4061804e037430886ed16421c2400c81a5038e) (ReplayFast.packedGroup 6 0xaec0ad882c804f2c0c1688027000a2ce2013c0ab2afa009a015c34125922ce433e80ab16062aa40158aef0d364b6c0778041097e4ffc048402b815619b441f80278fce2d5c1a480a8802f005c19d806315de2b6414a810d01560cf455485e326421a0c41a82fd0cea1dec06b8b4b2a722ce200bc0170349008e1af801080430d6c008401f803e2c0a00ac4f900bd0046aa886950de2187495f850706aa480c40280150dae004c0088709003e300c6098bf917fe1284222866d05960f4414b859b10e22f3200ac6e30016004438486d32aa21a54378861d257e480c4028015015e0084577802716722d2c56c866f052a01f2010c063002b004438492031605004605481a4801b1b8c0d2808d0dfa003a004c00300f5001e32d837d032e035c98a800d004600ac0198007005a15442a98015289200bca814007804600240108553000e1afc018818b00ee00cc25e802b0aa20ddc0ab804715de0dbc0a04007806a00cc00486ab005600842a9800d0046044c2a8837707fe00dc32b86950d361a5c0188039086a086c0038f7b21a2427c86e90b1026e00441b4403787fe1aac438802d0072434484f8f2901be04f41b780a72162085421a82d1041900d601980090056003401180210aa2154c1bc8377210600d41ff803928b21a549868036807343ec00a403786f21b241b780a9059210d4837403586f2154c010802302263bc41bb90670316002403681d30d56055c03b871d0d7e07d4821815d205a00d47ac40338316002403681d30d5600842a9802302260de41bb8157126601dc38e86bf03ea057401990671de23d64821902d006b0b5c07882b3278500ce3178f732072416c84c83f3026e0b5c0c8875d04da069a017c059014500262a9800d0042008c02f802b02ae51249d685510012016405180bd007e00b61b780a880130914a998009017a00fa015c02306f2055c13f845d098d008e2a88553005e044408f4021801a15442a98021005a479c0838165111a269a010d39b00590036001800d096a005e090807a801b017c1b7833d031600341528185001a018c1b7837702260cec1bc833d0646062c2a8855302ae00dcad782f101024e9c31f84d900422d4c4bc89cf0d6240ec795802b1c5d00361b781130aa2154c1bc8377261a005c01189d3139e003431f865515de0b547bd8dbb02f23a82006c5530aa20dbc01b94990019008e2a8855306f2044c1b78017006e52641918021001b003402a40218c7e13640b0400d8316055c1e48951001a07d40cf401786de0cf40c58553288600da00ad2bd16ad002e00980ba8007017c001800b0c7d000e00180230b5601ca001c0030042005c0534003804216ac00a80330046166c66585e70b5e16b48fb800d004e02c402f8d43018e0e14001855f0ab60c3424f85070a2a0df41a4803508ea0224060856d026226ca01ac6470cce2d341e88b3a804316ac011810f0042020c00a85ab021e008c1ab80b10abe156c1be83c902b200e200bc01719fa521c13f803501f60cf469a8368806b1b140724017867a005a010c0830007000c0644017802e06240c582a0802f34d402f83410046485c0138015004200cc06380b1002e19bc01e8045011213ec23a917d006a35dc11e8d5c808b07e413e80ad00a6157a01ec0150682005c0638023242e009c058805f0b360df41a4803d0112160c2ad94c50c1e157c28a838b093e20743d487a70faa01143ff8b2d10922ca201ec5e109f611d41f5866715b500860118072802f026c56f4015802a0d0400a85ed0046485c00980bb001e0124340809d002e02dc01080c7066a004c0078097013a009c05d850702161a9c061812300be087c0868205117e496c2184017867a005600a802101a1005600980bb001e012434080230b3608dc00b809d067602dc00a884b108a1ffc01e80e30712183c30980b51092009a00ac01301761c7c01e810a8007000c025833b2862005402f881f0676000c06380b90162156c28a8ccb0bce1aa48fb946b004e034c04586f9047e2cea025c3c900060da404b837d0162056401c855a806706a45844003859e000c140863f0166025c058855b08ba00cc03c80398a2a131a001c28108ba18fc6a4918f1a6a06240c5930f001a039c03b805f01ee03fc130800306b20162019c2810192117431f80332ad200e42db806c80730a0431f80c908ba00cc059852b231e17ac69a8625046e025c0bb8a310162156c12a805f21be13ec050853f1bc6380470683e9030e078c487403380d250c2010c00f0026350c03d4017802a004c007808d00f6179c8fb80490cd60ac40538357054a031404183570026003c046807b0bce47dc0138ccb016a01241be82fd062618fc51080c90b360a848cc849f01da1a14a52937501c50056068800f0026033c04b8015002e0cec04e8013001e02ec1a88049199602d407c859b0c7d005e0118015802601ec007c013001e027c08a400f802e00e4007802106b2005400b84b501c60d240618671016e080c222801301761a2c0198841071a009c31083d9037d008600b80210682027403180b701a2005425a80e30186111400980bb0d16003c1a489af066a158408580b500ea06f201cc3410139008600b80130496003a00bc013001e005c010836900721e640534039802a003c1a480130176030c25a80e3002e02dc01083690d36)) (q (ReplayFast.packedGroup 4 0x1a0c41c80088017017c003800100061bec59a816b106e1ffc41a80070002000c37d8019166a0c5434d86750ef6010436586c916a2029401480310b362cfca9395492a71000600381a50002003c384802101190006006800b034a005c02f8001002a48b40094017801a06940038709003d0036006800b15ea005c00d833d1611005e04681a5000e1c240068adf052a2abc59a80fd25ee20d43c4805f29ba068400b401b801a06940038709011a00ec00d400b801a002c007808d003a006e00d8ac68027001c3838b0500762b0a007c00b003e00540d280070e0e2c1401d80231585002e0d28709000d002600386d316a22cfc12b8b34800f004c005800f00120032001c003000d008e11880068043521c003401f99fa001a00ec025000d006e1678006802f010c0034015821e001c01080188023045c0544007965e004402e8006802300540558007024e2b0400b8b5300220d6c00f4017800e1c1c0554015800e02ac0118382800f001c00a80aa800f017c0d280ab0cda005c0038b53003601ea003c0ab160619b40158ad9052e04340138aef005a2ce4222802316ae1a2c88e80d906920edc3ec845f093e1eb42cd80ef062a1a6c05586d3064e09dc5a580070ac20074179402d862a02ac25a85150a7206c43d68493024a06040c583c302f6) (ReplayFast.packedGroup 2 0x2001405480030022001c1b782c28007000c0008005009a071c039400380060002002c05f000e000400186fb0016001459f8b35088a2bd4349801900122b7c19d831b16120a6c4d1856101c10026003800100061bec0058005166a13e457a80190bb60a5495a810d106a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29279 : (runProg 6 (evenMask 217) (s29279,get4 s29279 0) p29279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h94 h96 h104 h106 h109 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29279 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,Z7441,(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u104 104),Z5278,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2810 53),Z6825,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4061 u15 15) u79 79),(R Z7676 u104 104),(R u68 Z172 68)⟩,⟨(R u96 Z1217 96),(R Z4885 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2222,Z5463,Z2222,Z2222⟩,⟨(R u57 Z3000 57),Z7009,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4213 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1404,(R (R Z4974 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2382 109),Z5707,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u64 Z3270 64),Z7125,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z758,Z4494,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5092 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6681,Z2635,Z2635⟩,⟨Z3548,Z7294,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,Z7479,(R u65 Z22 65)⟩,⟨(R u94 Z1104 94),(R Z4787 u78 78),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2018,Z5316,Z2018,Z2018⟩,⟨(R u117 Z2848 117),(R Z6869 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z248,(R (R Z4104 u15 15) u79 79),Z7728,Z248⟩,⟨(R u121 Z1270 121),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z5507,Z2243,Z2243⟩,⟨(R u121 Z3038 121),Z7050,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4250,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1444,(R (R Z5008 u15 15) u79 79),Z1444,Z1444⟩,⟨(R u109 Z2438 109),(R Z5779 u106 106),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3352,(R Z7160 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z864,(R Z4563 u106 106),Z864,Z864⟩,⟨Z1814,Z5141,Z1814,Z1814⟩,⟨(R u114 Z2694 114),Z6740,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3587,Z7332,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7572 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R Z4810 u78 78),Z1151,Z1151⟩,⟨Z2055,Z5359,Z2055,Z2055⟩,⟨(R (R Z2911 u104 104) u128 128),Z6896,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4124,(R Z7820 u104 104),(R Z328 u79 79)⟩,⟨(R u94 Z1320 94),(R (R Z4933 u15 15) u79 79),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2289 u106 106),(R Z5550 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3093,(R Z7076 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z563 4),(R Z4329 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z5037 u15 15) u79 79),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u64 Z2470 64),Z5843,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3427,Z7193,Z3427,Z3427⟩⟩,⟨⟨Z950,Z4662,Z950,Z950⟩,⟨(R u68 Z1853 68),Z5186,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6767,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3674,(R Z7377 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4033 u78 78),Z7636,(R u4 Z147 4)⟩,⟨Z1177,(R Z4854 u78 78),Z1177,Z1177⟩,⟨Z2160,Z5415,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z6933,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4174,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1367,(R (R Z4952 u15 15) u79 79),Z1367,Z1367⟩,⟨(R (R u109 Z2345 109) u125 125),Z5662,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7101 u104 104),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4381 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1588 96),(R Z5063 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6109,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z7244,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z986 4),Z4729,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z5226,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z6788,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3719,Z7411,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,Z7457,(R u1 Z9 1)⟩,⟨(R u117 Z1062 117),(R Z4761 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u104 104),Z5284,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2820 53),(R Z6833 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4068 u15 15) u79 79),(R Z7699 u104 104),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),(R Z4896 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2226,Z5474,Z2226,Z2226⟩,⟨(R u57 Z3010 57),Z7018,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z436,Z4225,Z436,Z436⟩,⟨(R Z1419 u32 32),(R (R Z4978 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z5737,Z2406,Z2406⟩,⟨(R u64 Z3278 64),Z7140,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4505,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1706 u113 113),Z5098,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2647,Z6719,Z2647,Z2647⟩,⟨Z3566,Z7300,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,Z7492,(R u65 Z27 65)⟩,⟨Z1114,(R Z4794 u78 78),Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z5323,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u64 Z2876 64),Z6876,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z258,(R (R Z4108 u15 15) u79 79),(R Z7782 u104 104),Z258⟩,⟨(R u121 Z1277 121),(R (R Z4917 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z5523,Z2248,Z2248⟩,⟨Z3050,Z7057,Z3050,Z3050⟩⟩,⟨⟨(R Z540 u79 79),(R Z4273 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2452 u79 79),(R Z5786 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3359,Z7167,Z3359,Z3359⟩⟩,⟨⟨(R Z887 u50 50),(R Z4575 u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1818,(R Z5153 u106 106),Z1818,Z1818⟩,⟨Z2701,Z6744,Z2701,Z2701⟩,⟨Z3594,Z7339,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3891,Z7579,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R Z4815 u78 78),Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R Z5378 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6904,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4132,Z7825,(R Z333 u79 79)⟩,⟨Z1328,(R (R Z4937 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2293,Z5558,Z2293,Z2293⟩,⟨(R Z3100 u128 128),Z7080,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4342,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R (R Z5041 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u64 Z2474 64),Z5848,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3456,Z7199,Z3456,Z3456⟩⟩,⟨⟨Z964,Z4670,Z964,Z964⟩,⟨(R u68 Z1864 68),Z5194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6774,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3683,(R Z7384 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4045 u78 78),Z7640,(R u68 Z160 68)⟩,⟨Z1181,(R (R Z4861 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2196,Z5420,Z2196,Z2196⟩,⟨(R u57 Z2949 57),Z6950,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4181,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1379,(R (R Z4957 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2359,Z5673,Z2359,Z2359⟩,⟨Z3254,Z7109,Z3254,Z3254⟩⟩,⟨⟨Z654,Z4394,Z654,Z654⟩,⟨(R Z1605 u79 79),Z5069,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u114 Z2599 114),Z6133,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3527,Z7262,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,Z5247,Z1942,Z1942⟩,⟨(R u117 Z2781 117),(R Z6800 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3730,Z7419,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,Z7463,(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R Z4767 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,Z5297,Z1986,Z1986⟩,⟨(R u117 Z2834 117),Z6849,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4080 u15 15) u79 79),Z7707,(R u65 Z207 65)⟩,⟨Z1231,(R Z4901 u78 78),Z1231,Z1231⟩,⟨Z2234,Z5480,Z2234,Z2234⟩,⟨(R u57 Z3014 57),Z7031,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4237,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1425 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2424 u15 15) u45 45),Z5750,(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,⟨Z3317,Z7145,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4512,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1750 114),(R Z5105 u106 106),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2659,Z6727,Z2659,Z2659⟩,⟨Z3574,Z7304,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R Z7516 u104 104),(R u65 Z31 65)⟩,⟨(R u94 Z1120 94),(R Z4799 u78 78),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2028 u104 104),Z5329,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2882,Z6884,Z2882,Z2882⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4113 u15 15) u79 79),Z7791,(R Z276 u78 78)⟩,⟨Z1288,(R (R Z4921 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2268,(R Z5532 u106 106),Z2268,Z2268⟩,⟨(R u64 Z3070 64),Z7064,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z546,Z4302,Z546,Z546⟩,⟨(R u94 Z1476 94),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2458,Z5798,Z2458,Z2458⟩,⟨Z3384,Z7177,Z3384,Z3384⟩⟩,⟨⟨(R u114 Z908 114),(R Z4585 u106 106),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1828 4),Z5161,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2706 114),Z6751,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3613,(R Z7347 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3985 u78 78),Z7585,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R Z4824 u78 78),Z1163,Z1163⟩,⟨Z2147,Z5388,Z2147,Z2147⟩,⟨(R u57 Z2927 57),Z6914,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4141,(R Z7837 u104 104),(R u4 Z340 4)⟩,⟨Z1341,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1341,Z1341⟩,⟨(R u109 Z2325 109),Z5571,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3104 u128 128),Z7087,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4354,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1571,(R (R Z5050 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2487,Z5868,Z2487,Z2487⟩,⟨Z3471,(R Z7221 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z969,Z4713,Z969,Z969⟩,⟨(R u117 Z1903 117),Z5208,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6779,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3707,Z7392,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4051 u15 15) u79 79),Z7657,(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),(R (R Z4867 u78 78) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,Z5427,Z2210,Z2210⟩,⟨(R u57 Z2956 57),(R Z6965 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R Z4963 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2363,Z5688,Z2363,Z2363⟩,⟨(R (R Z3259 u125 125) u128 128),Z7114,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z661,Z4410,Z661,Z661⟩,⟨(R u96 Z1637 96),Z5074,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6457,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3533,Z7275,Z3533,Z3533⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z5254,Z1948,Z1948⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6812 u104 104),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,⟨Z3756,(R Z7428 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,(R Z7474 u104 104),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R Z4779 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1995,Z5311,Z1995,Z1995⟩,⟨(R u117 Z2844 117),Z6853,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4088 u15 15) u79 79),(R Z7719 u104 104),(R u65 Z214 65)⟩,⟨(R u57 Z1244 57),(R (R Z4906 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z5493,Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z7044,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4244,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 Z2430 109),(R Z5769 u106 106),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3337,Z7154,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4549,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5114,Z1787,Z1787⟩,⟨(R Z2665 u113 113),Z6735,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3582,Z7323,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7553 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R Z4804 u78 78),Z1134,Z1134⟩,⟨Z2038,Z5339,Z2038,Z2038⟩,⟨(R Z2907 u128 128),Z6889,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z281,(R (R Z4118 u15 15) u79 79),(R Z7805 u104 104),Z281⟩,⟨(R Z1311 u30 30),(R (R Z4926 u15 15) u79 79),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2276,Z5541,Z2276,Z2276⟩,⟨Z3086,Z7070,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z555 4),Z4314,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u125 125),(R (R Z5025 u15 15) u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u64 Z2464 64),Z5809,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3418,Z7185,Z3418,Z3418⟩⟩,⟨⟨Z928,Z4613,Z928,Z928⟩,⟨(R u4 Z1836 4),Z5174,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,Z6760,Z2717,Z2717⟩,⟨Z3645,Z7365,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4002 u78 78),Z7602,(R u4 Z143 4)⟩,⟨Z1169,(R Z4842 u78 78),Z1169,Z1169⟩,⟨Z2156,Z5402,Z2156,Z2156⟩,⟨(R u121 Z2933 121),Z6923,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4161,Z7844,(R u4 Z347 4)⟩,⟨Z1355,(R (R Z4948 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u109 Z2334 109),Z5586,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3158,Z7095,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),Z4366,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1581 96),(R (R Z5054 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2503 u128 128),Z5993,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3489,Z7234,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z978 4),Z4718,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5219,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2753,Z6784,Z2753,Z2753⟩,⟨Z3713,Z7400,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4056 u15 15) u79 79),(R Z7667 u104 104),(R u68 Z168 68)⟩,⟨Z1211,(R Z4873 u78 78),Z1211,Z1211⟩,⟨Z2216,Z5447,Z2216,Z2216⟩,⟨(R u121 (R u114 Z2977 114) 121),Z6980,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4194,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R (R Z4968 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2367,Z5698,Z2367,Z2367⟩,⟨(R u64 Z3265 64),Z7120,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z670,(R Z4473 u106 106),Z670,Z670⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5084,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6497,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3543,Z7284,Z3543,Z3543⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,Z5264,Z1959,Z1959⟩,⟨Z2806,Z6820,Z2806,Z2806⟩,⟨Z3784,Z7435,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7454,(R u1 Z5 1)⟩,⟨(R u117 Z1053 117),(R Z4751 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u104 104),Z5281,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2817 53),Z6826,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4062 u15 15) u79 79),Z7682,(R u68 Z173 68)⟩,⟨Z1218,(R Z4887 u78 78),Z1218,Z1218⟩,⟨Z2223,(R Z5466 u106 106),Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R Z7010 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4214 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,(R (R Z4975 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2388,(R Z5710 u106 106),Z2388,Z2388⟩,⟨(R u64 Z3272 64),Z7126,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4498,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z5093,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6713,Z2639,Z2639⟩,⟨Z3550,Z7295,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3860,Z7480,(R u65 Z23 65)⟩,⟨(R u94 Z1107 94),(R Z4788 u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2021,Z5318,Z2021,Z2021⟩,⟨Z2857,(R Z6870 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z249,(R (R Z4105 u15 15) u79 79),Z7730,Z249⟩,⟨(R u121 Z1271 121),(R (R Z4912 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z5508,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7053,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z523,Z4257,Z523,Z523⟩,⟨Z1447,(R (R Z5009 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u109 Z2439 109),(R Z5783 u106 106),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3353,(R Z7161 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z869,(R Z4570 u106 106),Z869,Z869⟩,⟨Z1815,Z5146,Z1815,Z1815⟩,⟨Z2697,Z6741,Z2697,Z2697⟩,⟨Z3589,Z7334,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,Z7574,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1152,(R Z4811 u78 78),Z1152,Z1152⟩,⟨Z2083,Z5366,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z6897,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4125,(R Z7821 u104 104),(R Z329 u79 79)⟩,⟨(R u94 Z1325 94),(R (R Z4934 u15 15) u79 79),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2290 u106 106),Z5552,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3094,Z7077,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z564 4),(R Z4330 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5038 u15 15) u79 79),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u64 Z2471 64),Z5845,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3428,(R Z7196 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z954,Z4665,Z954,Z954⟩,⟨(R u68 Z1854 68),Z5189,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6768,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,Z7378,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4034 u78 78),(R Z7637 u104 104),(R u4 Z150 4)⟩,⟨Z1178,(R Z4855 u78 78),Z1178,Z1178⟩,⟨Z2161,Z5416,Z2161,Z2161⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),Z6934,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),Z4175,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1370,(R (R Z4954 u15 15) u79 79),Z1370,Z1370⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5665 u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3211,Z7103,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z645 109),(R Z4382 u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1592,Z5064,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6119,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3501,Z7245,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z987 4),Z4730,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,Z5228,Z1935,Z1935⟩,⟨(R u53 Z2762 53),Z6789,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3721,Z7412,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,Z7458,(R u1 Z10 1)⟩,⟨(R u117 Z1064 117),(R Z4763 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z5293,Z1977,Z1977⟩,⟨(R u53 Z2821 53),Z6834,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4076 u15 15) u79 79),Z7700,(R u1 Z186 1)⟩,⟨Z1224,(R Z4897 u78 78),Z1224,Z1224⟩,⟨Z2228,Z5476,Z2228,Z2228⟩,⟨(R u57 Z3011 57),(R Z7023 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨(R Z1420 u32 32),(R (R Z4991 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,Z5745,Z2407,Z2407⟩,⟨(R u64 Z3281 64),Z7141,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4506,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1712,Z5101,Z1712,Z1712⟩,⟨Z2648,Z6722,Z2648,Z2648⟩,⟨Z3568,(R Z7301 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7506 u104 104),(R u65 Z28 65)⟩,⟨(R u94 Z1116 94),(R Z4795 u78 78),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2025 u104 104),Z5325,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u64 Z2877 64),Z6878,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z264,(R (R Z4109 u15 15) u79 79),(R Z7783 u104 104),Z264⟩,⟨(R u121 Z1279 121),(R (R Z4918 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5525,Z2254,Z2254⟩,⟨Z3052,Z7059,Z3052,Z3052⟩⟩,⟨⟨(R Z541 u79 79),Z4285,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1472 u30 30),(R (R (R Z5014 u15 15) u79 79) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z5787 u106 106),Z2454,Z2454⟩,⟨Z3373,Z7170,Z3373,Z3373⟩⟩,⟨⟨(R Z888 u50 50),(R Z4578 u106 106),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u4 Z1822 4),(R Z5156 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2703 114),Z6745,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3596,Z7340,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3970,(R Z7582 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1157,(R Z4817 u78 78),Z1157,Z1157⟩,⟨(R u121 Z2125 121),(R Z5381 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z6906,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4133,Z7827,Z334⟩,⟨Z1330,(R (R Z4938 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2294 u106 106),Z5567,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3101 u128 128),Z7083,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4350,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1564,(R (R Z5047 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2476,Z5849,Z2476,Z2476⟩,⟨Z3458,Z7206,Z3458,Z3458⟩⟩,⟨⟨Z966,Z4694,Z966,Z966⟩,⟨Z1871,Z5197,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6775,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,(R Z7386 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4046 u78 78),Z7641,(R u68 Z161 68)⟩,⟨Z1182,(R (R Z4863 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2198,(R Z5421 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2950 57),(R Z6953 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4182,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1381,(R (R Z4959 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2360,Z5675,Z2360,Z2360⟩,⟨Z3256,Z7111,Z3256,Z3256⟩⟩,⟨⟨Z656,Z4405,Z656,Z656⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5071,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u114 Z2600 114),Z6149,(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3528,(R Z7266 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1943,Z5249,Z1943,Z1943⟩,⟨(R u117 Z2782 117),Z6802,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3732,Z7423,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,Z7464,(R u1 Z14 1)⟩,⟨Z1070,(R Z4773 u78 78),Z1070,Z1070⟩,⟨Z1988,Z5303,Z1988,Z1988⟩,⟨(R u117 Z2835 117),(R Z6850 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7708,(R u65 Z208 65)⟩,⟨Z1235,(R Z4902 u78 78),Z1235,Z1235⟩,⟨Z2236,Z5489,Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z7038,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4238,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1426 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2425 u15 15) u45 45),Z5751,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3323,(R Z7146 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),(R Z4513 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),Z5106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2660 u113 113),Z6732,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3575,Z7305,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7517,(R u65 Z32 65)⟩,⟨(R u94 Z1122 94),(R Z4801 u78 78),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2029,Z5331,Z2029,Z2029⟩,⟨Z2892,Z6886,Z2892,Z2892⟩⟩,⟨⟨Z277,(R (R Z4114 u15 15) u79 79),(R Z7797 u104 104),Z277⟩,⟨Z1302,(R (R Z4922 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2273,Z5535,Z2273,Z2273⟩,⟨(R u64 Z3071 64),Z7065,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4305,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u94 Z1479 94),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u64 Z2460 64),Z5800,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3385,Z7179,Z3385,Z3385⟩⟩,⟨⟨Z911,(R Z4586 u106 106),Z911,Z911⟩,⟨(R u4 Z1831 4),Z5163,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2707 114),Z6753,(R u114 Z2707 114),(R u114 Z2707 114)⟩,⟨Z3620,Z7348,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3993 u78 78),Z7586,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1164,(R Z4825 u78 78),Z1164,Z1164⟩,⟨Z2149,Z5389,Z2149,Z2149⟩,⟨(R u57 Z2928 57),Z6917,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4142,(R Z7838 u104 104),(R u4 Z341 4)⟩,⟨Z1346,(R (R Z4943 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u109 Z2328 109),Z5582,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7088,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4358,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5051 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2493,Z5870,Z2493,Z2493⟩,⟨Z3472,Z7223,Z3472,Z3472⟩⟩,⟨⟨Z970,Z4714,Z970,Z970⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5211,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2745 117),Z6780,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3708,Z7393,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4052 u15 15) u79 79),(R Z7661 u104 104),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R Z4869 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,Z5428,Z2212,Z2212⟩,⟨(R u121 Z2973 121),Z6967,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4188,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z4964 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2364,Z5689,Z2364,Z2364⟩,⟨(R (R Z3260 u125 125) u128 128),Z7115,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z4414,Z663,Z663⟩,⟨(R u96 Z1638 96),Z5077,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z6469 u104 104),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3538,(R Z7279 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z5257,Z1949,Z1949⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6813,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,⟨Z3760,Z7430,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R Z7475 u104 104),(R u1 Z18 1)⟩,⟨Z1099,(R Z4780 u78 78),Z1099,Z1099⟩,⟨Z1998,Z5312,Z1998,Z1998⟩,⟨(R u117 Z2845 117),Z6859,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4094 u15 15) u79 79),Z7723,(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R (R Z4907 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z5499,Z2240,Z2240⟩,⟨(R u121 Z3029 121),(R Z7047 u104 104),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4245,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1433 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2432,(R Z5770 u106 106),Z2432,Z2432⟩,⟨Z3339,Z7155,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4550,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5134,Z1797,Z1797⟩,⟨Z2666,Z6736,Z2666,Z2666⟩,⟨Z3583,(R Z7326 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,Z7564,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R Z4806 u78 78),Z1135,Z1135⟩,⟨Z2044,Z5352,Z2044,Z2044⟩,⟨(R Z2908 u104 104),Z6892,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4119 u15 15) u79 79),(R Z7806 u104 104),(R Z302 u15 15)⟩,⟨(R Z1313 u30 30),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2278,(R Z5542 u106 106),Z2278,Z2278⟩,⟨Z3087,Z7071,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z557 4),Z4322,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5026 u15 15) u79 79),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u64 Z2466 64),Z5811,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3422,Z7189,Z3422,Z3422⟩⟩,⟨⟨Z935,Z4618,Z935,Z935⟩,⟨(R u4 Z1837 4),Z5177,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6761,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,Z7366,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4009 u78 78) u106 106),(R Z7619 u104 104),(R u4 Z144 4)⟩,⟨Z1172,(R Z4845 u78 78),Z1172,Z1172⟩,⟨Z2157,Z5408,Z2157,Z2157⟩,⟨(R u121 Z2934 121),(R Z6926 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4170,Z7846,(R u4 Z351 4)⟩,⟨Z1358,(R (R Z4949 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2336 109),Z5658,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3183 u30 30),Z7096,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z599,Z4373,Z599,Z599⟩,⟨(R u96 Z1583 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6009,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3491,Z7235,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z980 4),Z4719,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z5223,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),Z6785,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3715,(R Z7405 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4057 u15 15) u79 79),Z7671,(R u68 Z169 68)⟩,⟨Z1212,(R Z4874 u78 78),Z1212,Z1212⟩,⟨Z2219,Z5450,Z2219,Z2219⟩,⟨(R u121 Z2979 121),Z6983,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4197,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1393,Z1393⟩,⟨Z2368,Z5701,Z2368,Z2368⟩,⟨(R u64 Z3266 64),(R Z7122 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4476 u106 106),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u96 Z1649 96),Z5087,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,Z6513,Z2613,Z2613⟩,⟨Z3545,Z7287,Z3545,Z3545⟩⟩,⟨⟨Z1023,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1023,Z1023⟩,⟨Z1968,Z5266,Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6821,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3786,(R Z7438 u104 104),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R Z7455 u104 104),(R u1 Z7 1)⟩,⟨(R u117 Z1056 117),(R Z4753 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1973 u104 104),Z5282,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2818 53),Z6827,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4064 u15 15) u79 79),Z7683,(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),(R Z4888 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2224,(R Z5469 u106 106),Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z7013,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4216 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),(R (R Z4976 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5716 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3275 64),Z7138,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4499,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1694 65),Z5095,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3563,Z7296,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,Z7481,(R u65 Z24 65)⟩,⟨(R u94 Z1110 94),(R Z4790 u78 78),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2022,Z5320,Z2022,Z2022⟩,⟨Z2859,(R Z6872 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z250,(R (R Z4106 u15 15) u79 79),Z7772,Z250⟩,⟨(R u121 Z1274 121),(R (R Z4914 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,Z5521,Z2246,Z2246⟩,⟨(R u121 Z3040 121),Z7055,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z529,Z4265,Z529,Z529⟩,⟨(R Z1469 u30 30),(R (R Z5010 u15 15) u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2441 109),(R Z5784 u106 106),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3355,Z7163,Z3355,Z3355⟩⟩,⟨⟨Z875,(R Z4573 u106 106),Z875,Z875⟩,⟨Z1816,(R Z5150 u106 106),Z1816,Z1816⟩,⟨Z2699,(R Z6742 u104 104),Z2699,Z2699⟩,⟨Z3591,(R Z7337 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,Z7575,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,(R Z4812 u78 78),Z1153,Z1153⟩,⟨(R u57 Z2086 57),Z5369,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z6898,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z330,Z4128,Z7823,Z330⟩,⟨(R u94 Z1326 94),(R (R Z4935 u15 15) u79 79),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2291 u106 106),Z5555,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3098,Z7078,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z566 4),Z4334,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z5039 u15 15) u79 79),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2472,Z5846,Z2472,Z2472⟩,⟨Z3451,Z7197,Z3451,Z3451⟩⟩,⟨⟨Z958,Z4666,Z958,Z958⟩,⟨(R u68 Z1859 68),Z5191,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6770,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,Z7379,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4035 u78 78),Z7638,(R u4 Z157 4)⟩,⟨Z1179,(R Z4857 u78 78),Z1179,Z1179⟩,⟨Z2162,Z5417,Z2162,Z2162⟩,⟨Z2946,(R Z6940 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),Z4178,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1372,(R (R Z4955 u15 15) u79 79),Z1372,Z1372⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5668 u106 106),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u64 Z3221 64),Z7104,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4386,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1594,Z5066,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6121,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3503,(R Z7259 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z5231,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6790,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3722,Z7414,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3828,Z7461,(R u1 Z11 1)⟩,⟨(R u117 Z1065 117),(R Z4764 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,Z5294,Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z6835,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4077 u15 15) u79 79),Z7701,(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R Z4899 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2232,Z5477,Z2232,Z2232⟩,⟨(R u57 Z3012 57),(R Z7025 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z459,Z4234,Z459,Z459⟩,⟨(R u96 Z1421 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2409,Z5748,Z2409,Z2409⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7142,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4509,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1723,Z5103,Z1723,Z1723⟩,⟨Z2649,(R Z6725 u104 104),Z2649,Z2649⟩,⟨Z3569,Z7302,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7508,(R u65 Z29 65)⟩,⟨(R u94 Z1117 94),(R Z4797 u78 78),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R Z2026 u104 104),Z5326,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2878,Z6879,Z2878,Z2878⟩⟩,⟨⟨Z270,(R (R Z4110 u15 15) u79 79),(R Z7784 u104 104),Z270⟩,⟨(R u121 Z1280 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,Z5528,Z2264,Z2264⟩,⟨(R u64 Z3059 64),(R Z7062 u104 104),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4298,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1473,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1473,Z1473⟩,⟨Z2456,(R Z5788 u106 106),Z2456,Z2456⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩,⟨⟨(R u114 Z897 114),(R Z4581 u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1825 4),Z5158,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2704 114),Z6746,(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3606,Z7341,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7583,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1158,(R Z4819 u78 78),Z1158,Z1158⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5383,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2922 57),Z6910,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4134,(R Z7833 u104 104),(R u4 Z335 4)⟩,⟨(R u94 Z1331 94),(R (R Z4940 u15 15) u79 79),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u109 Z2322 109),Z5568,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3102,Z7084,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z581 68),Z4351,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1566,(R (R Z5048 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2481,Z5852,Z2481,Z2481⟩,⟨Z3469,Z7212,Z3469,Z3469⟩⟩,⟨⟨Z967,Z4698,Z967,Z967⟩,⟨(R u53 Z1874 53),Z5204,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6776,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3691,Z7388,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4049 u15 15) u79 79),Z7655,(R u68 Z162 68)⟩,⟨Z1186,(R (R Z4864 u78 78) u106 106),Z1186,Z1186⟩,⟨Z2204,Z5422,Z2204,Z2204⟩,⟨(R u57 Z2952 57),Z6959,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4184,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1385,(R (R Z4961 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2361,Z5676,Z2361,Z2361⟩,⟨Z3257,(R Z7112 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z657,Z4406,Z657,Z657⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5072,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u114 Z2602 114),Z6161,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3530,Z7269,Z3530,Z3530⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,Z5251,Z1945,Z1945⟩,⟨(R u117 Z2783 117),Z6806,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3750,Z7426,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R Z7468 u104 104),(R u1 Z15 1)⟩,⟨Z1076,(R (R Z4774 u78 78) u106 106),Z1076,Z1076⟩,⟨Z1990,Z5305,Z1990,Z1990⟩,⟨(R u117 Z2836 117),Z6851,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7712 u104 104),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z4903 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z5490,Z2237,Z2237⟩,⟨(R u121 Z3026 121),Z7040,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4239,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1427 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u109 Z2428 109),Z5752,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3331,Z7148,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z4542,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5108,Z1765,Z1765⟩,⟨(R Z2661 u113 113),Z6733,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3577,Z7309,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,Z7535,(R u65 Z33 65)⟩,⟨Z1125,(R Z4802 u78 78),Z1125,Z1125⟩,⟨Z2032,Z5333,Z2032,Z2032⟩,⟨Z2898,Z6887,Z2898,Z2898⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4116 u15 15) u79 79),Z7799,(R Z279 u78 78)⟩,⟨Z1308,(R (R Z4923 u15 15) u79 79),Z1308,Z1308⟩,⟨Z2274,Z5538,Z2274,Z2274⟩,⟨Z3072,Z7066,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1485,Z1485⟩,⟨(R u64 Z2462 64),Z5801,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3386,Z7183,Z3386,Z3386⟩⟩,⟨⟨Z917,Z4607,Z917,Z917⟩,⟨(R u4 Z1833 4),Z5164,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,Z6755,Z2709,Z2709⟩,⟨Z3633,Z7349,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),(R Z7599 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R Z4838 u78 78),Z1165,Z1165⟩,⟨Z2151,Z5398,Z2151,Z2151⟩,⟨(R u57 Z2929 57),Z6919,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4143,(R Z7840 u104 104),(R u4 Z345 4)⟩,⟨Z1347,(R (R Z4945 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u109 Z2330 109),Z5583,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7089 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4361,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5052 u15 15) u79 79),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5871,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3473,Z7224,Z3473,Z3473⟩⟩,⟨⟨(R u4 Z973 4),Z4715,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5215,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6781,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3710,Z7398,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4053 u15 15) u79 79),Z7663,(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R Z4871 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2213,Z5430,Z2213,Z2213⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z6976 u104 104),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4189,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,(R (R Z4965 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2365,Z5691,Z2365,Z2365⟩,⟨(R (R Z3261 u125 125) u128 128),Z7116,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z665,Z4417,Z665,Z665⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5081,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z6471 u104 104),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3539,(R Z7280 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,(R Z5258 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2787 117),Z6814,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3761,Z7431,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R Z7476 u104 104),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R Z4782 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2001,Z5313,Z2001,Z2001⟩,⟨(R u117 Z2846 117),(R Z6863 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4096 u15 15) u79 79),Z7724,(R u65 Z219 65)⟩,⟨(R u121 Z1265 121),(R (R Z4909 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z5504,Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4246,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1438 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2433,(R Z5772 u106 106),Z2433,Z2433⟩,⟨Z3341,(R Z7158 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),(R Z4561 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z5136,Z1808,Z1808⟩,⟨Z2671,Z6737,Z2671,Z2671⟩,⟨Z3585,Z7327,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,Z7567,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R Z4808 u78 78),Z1137,Z1137⟩,⟨Z2052,(R Z5353 u106 106),Z2052,Z2052⟩,⟨(R (R Z2909 u104 104) u128 128),Z6894,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4120 u15 15) u79 79),(R Z7818 u104 104),(R Z303 u15 15)⟩,⟨(R u94 Z1315 94),(R (R Z4928 u15 15) u79 79),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2285,(R Z5544 u106 106),Z2285,Z2285⟩,⟨Z3088,Z7073,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z560 4),Z4325,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z5027 u15 15) u79 79),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u64 Z2468 64),Z5812,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩,⟨⟨Z938,Z4657,Z938,Z938⟩,⟨(R u4 Z1838 4),Z5183,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6764,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R Z7371 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4021 u78 78),Z7627,(R u4 Z145 4)⟩,⟨Z1174,(R Z4848 u78 78),Z1174,Z1174⟩,⟨Z2158,Z5413,Z2158,Z2158⟩,⟨(R u121 Z2937 121),Z6927,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4172,Z7849,(R u4 Z352 4)⟩,⟨Z1363,(R (R Z4950 u15 15) u79 79),Z1363,Z1363⟩,⟨(R (R u109 Z2342 109) u125 125),Z5659,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u94 Z3203 94),Z7098,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z605,Z4374,Z605,Z605⟩,⟨(R u96 Z1584 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6085,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3493,Z7236,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z982 4),Z4722,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5224,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2756 53),Z6786,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3716,Z7406,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4058 u15 15) u79 79),(R Z7674 u104 104),(R u68 Z170 68)⟩,⟨(R u96 Z1213 96),(R Z4875 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,Z5453,Z2220,Z2220⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z6986 u104 104),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4198,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z4970 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u109 Z2376 109),Z5703,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u64 Z3267 64),Z7123,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4485,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5088,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2623,Z6581,Z2623,Z2623⟩,⟨Z3546,Z7290,Z3546,Z3546⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,(R Z5270 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2808 53),(R Z6823 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3787,Z7439,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,Z7456,(R u1 Z8 1)⟩,⟨(R u117 Z1058 117),(R Z4754 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u104 104),Z5283,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2819 53),Z6830,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4066 u15 15) u79 79),Z7685,(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),(R Z4894 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,(R Z5470 u106 106),Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z7017,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4218,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1418,(R (R Z4977 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2401,Z5718,Z2401,Z2401⟩,⟨(R u64 Z3276 64),(R Z7139 u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4502,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z5097,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6718,Z2646,Z2646⟩,⟨Z3564,Z7298,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,Z7483,(R u65 Z25 65)⟩,⟨(R u94 Z1113 94),(R Z4792 u78 78),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2023,Z5322,Z2023,Z2023⟩,⟨(R u64 Z2873 64),Z6874,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z251,(R (R Z4107 u15 15) u79 79),Z7777,Z251⟩,⟨(R u121 Z1276 121),(R (R Z4916 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z5522 u106 106),Z2247,Z2247⟩,⟨(R u121 Z3041 121),Z7056,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z535,Z4269,Z535,Z535⟩,⟨(R Z1470 u30 30),(R (R Z5011 u15 15) u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2444,(R Z5785 u106 106),Z2444,Z2444⟩,⟨Z3357,Z7165,Z3357,Z3357⟩⟩,⟨⟨Z885,(R Z4574 u106 106),Z885,Z885⟩,⟨Z1817,(R Z5152 u106 106),Z1817,Z1817⟩,⟨Z2700,Z6743,Z2700,Z2700⟩,⟨Z3593,Z7338,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,Z7576,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,(R Z4814 u78 78),Z1155,Z1155⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5375 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2917 57),Z6903,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4130,Z7824,(R Z332 u79 79)⟩,⟨(R u94 Z1327 94),(R (R Z4936 u15 15) u79 79),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2292 u106 106),Z5557,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3099 u128 128),Z7079,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4341,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R Z5040 u15 15) u79 79),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u64 Z2473 64),Z5847,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3454,Z7198,Z3454,Z3454⟩⟩,⟨⟨Z961,Z4669,Z961,Z961⟩,⟨(R u68 Z1860 68),Z5193,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6773 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3682,(R Z7383 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4041 u78 78),Z7639,(R u4 Z158 4)⟩,⟨Z1180,(R Z4858 u78 78),Z1180,Z1180⟩,⟨Z2189,Z5419,Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6942,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4180,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1377,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1377,Z1377⟩,⟨Z2348,(R Z5671 u106 106),Z2348,Z2348⟩,⟨Z3237,Z7107,Z3237,Z3237⟩⟩,⟨⟨Z653,Z4393,Z653,Z653⟩,⟨Z1597,Z5068,Z1597,Z1597⟩,⟨(R u114 Z2598 114),Z6125,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3505,Z7261,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,Z5232,Z1939,Z1939⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6791,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,⟨Z3729,(R Z7417 u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7462 u104 104),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z4766 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z5296,Z1984,Z1984⟩,⟨(R u117 Z2833 117),Z6836,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4078 u15 15) u79 79),Z7702,(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R Z4900 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2233,Z5478,Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z7028,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z461,Z4235,Z461,Z461⟩,⟨Z1424,(R (R Z4993 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2418,Z5749,Z2418,Z2418⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7143,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨Z811,Z4510,Z811,Z811⟩,⟨(R Z1735 u50 50),Z5104,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2658,Z6726,Z2658,Z2658⟩,⟨Z3570,Z7303,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,Z7510,(R u65 Z30 65)⟩,⟨(R u94 Z1119 94),(R Z4798 u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2027 u104 104),Z5328,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u64 Z2879 64),Z6881,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4112 u15 15) u79 79),Z7787,(R Z275 u78 78)⟩,⟨Z1282,(R (R Z4920 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2267,Z5531,Z2267,Z2267⟩,⟨(R u64 Z3069 64),Z7063,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4299,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u94 Z1475 94),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u64 Z2457 64),Z5797,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3382,Z7175,Z3382,Z3382⟩⟩,⟨⟨(R u114 Z903 114),(R Z4582 u106 106),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1827 4),Z5160,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2705 114),Z6749,(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3611,Z7344,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3977 u78 78),Z7584,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R Z4822 u78 78),Z1161,Z1161⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5386,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2926 57),(R Z6911 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4136,(R Z7834 u104 104),(R u4 Z339 4)⟩,⟨Z1338,(R (R Z4941 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u109 Z2323 109),Z5570,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3103 u128 128),Z7086,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4353,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,(R (R Z5049 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2484,Z5867,Z2484,Z2484⟩,⟨Z3470,Z7220,Z3470,Z3470⟩⟩,⟨⟨Z968,Z4706,Z968,Z968⟩,⟨(R u117 Z1900 117),Z5207,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z6777,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3692,Z7390,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4050 u15 15) u79 79),Z7656,(R u68 Z163 68)⟩,⟨Z1195,(R (R Z4866 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2207,Z5424,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z6964,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4185,Z387,Z387⟩,⟨Z1386,(R (R Z4962 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2362,Z5679,Z2362,Z2362⟩,⟨(R (R Z3258 u125 125) u128 128),Z7113,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z659,Z4407,Z659,Z659⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5073,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u114 Z2605 114),Z6403,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3531,(R Z7272 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1946,Z5253,Z1946,Z1946⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6809,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,⟨Z3754,Z7427,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,Z7470,(R u1 Z16 1)⟩,⟨Z1088,(R Z4777 u78 78),Z1088,Z1088⟩,⟨Z1992,Z5310,Z1992,Z1992⟩,⟨(R u117 Z2843 117),Z6852,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4085 u15 15) u79 79),(R Z7718 u104 104),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R Z4905 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5492,Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z7042,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4242,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u109 Z2429 109),(R Z5757 u106 106),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3335,(R Z7152 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4545,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5111,Z1782,Z1782⟩,⟨(R Z2663 u113 113),Z6734,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3581,Z7316,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R Z7546 u104 104),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z4803 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2033,Z5336,Z2033,Z2033⟩,⟨(R (R Z2906 u104 104) u128 128),Z6888,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4117 u15 15) u79 79),Z7800,(R Z280 u78 78)⟩,⟨(R Z1310 u30 30),(R (R Z4925 u15 15) u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2275,Z5540,Z2275,Z2275⟩,⟨Z3076,Z7069,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R (R Z5022 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2463,Z5807,Z2463,Z2463⟩,⟨Z3413,Z7184,Z3413,Z3413⟩⟩,⟨⟨Z922,Z4610,Z922,Z922⟩,⟨(R u4 Z1834 4),Z5173,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,Z6759,Z2710,Z2710⟩,⟨Z3642,(R Z7364 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4001 u78 78),Z7601,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,(R (R Z4839 u78 78) u106 106),Z1167,Z1167⟩,⟨Z2154,Z5399,Z2154,Z2154⟩,⟨(R u121 Z2930 121),Z6920,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4149 u106 106),Z7843,(R u4 Z346 4)⟩,⟨Z1349,(R (R Z4947 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u109 Z2332 109),Z5585,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7091,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4362,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1580 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2502 u104 104),Z5872,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3488,(R Z7232 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z976 4),Z4717,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z5218,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6782,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨Z3712,Z7399,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4054 u15 15) u79 79),Z7665,(R u68 Z167 68)⟩,⟨(R u96 Z1210 96),(R Z4872 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2215,Z5443,Z2215,Z2215⟩,⟨(R u121 Z2976 121),Z6978,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4193,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z4967 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2366,Z5692,Z2366,Z2366⟩,⟨(R Z3263 u125 125),Z7119,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z667,Z4418,Z667,Z667⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5083,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6477,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3540,(R Z7281 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z5263,Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z6818,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3763,Z7432,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7477 u104 104),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R Z4785 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2016,Z5315,Z2016,Z2016⟩,⟨(R u117 Z2847 117),Z6865,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R (R Z4101 u15 15) u79 79),Z7727,Z228⟩,⟨(R u121 Z1268 121),(R (R Z4910 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z5505,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7049,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z517,Z4249,Z517,Z517⟩,⟨(R u96 Z1439 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2435,(R Z5773 u106 106),Z2435,Z2435⟩,⟨Z3351,(R Z7159 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z859 u113 113),(R Z4562 u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1813,Z5137,Z1813,Z1813⟩,⟨(R u114 Z2693 114),Z6739,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3586,Z7328,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,Z7571,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,(R Z4809 u78 78),Z1146,Z1146⟩,⟨Z2053,Z5356,Z2053,Z2053⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z6895 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z317,Z4122,(R Z7819 u104 104),Z317⟩,⟨(R u94 Z1319 94),(R (R Z4930 u15 15) u79 79),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2287,(R Z5547 u106 106),Z2287,Z2287⟩,⟨Z3092,Z7075,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z561 4),Z4326,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5028 u15 15) u79 79),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2469,Z5813,Z2469,Z2469⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩,⟨⟨Z940,Z4658,Z940,Z940⟩,⟨(R u68 Z1848 68),Z5185,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6766,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,Z7373,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4030 u78 78),Z7634,(R u4 Z146 4)⟩,⟨Z1176,(R Z4852 u78 78),Z1176,Z1176⟩,⟨Z2159,Z5414,Z2159,Z2159⟩,⟨(R u121 Z2938 121),Z6928,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4173,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,(R (R Z4951 u15 15) u79 79),Z1364,Z1364⟩,⟨(R (R u109 Z2344 109) u125 125),Z5660,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u94 Z3204 94),Z7100,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z607,Z4378,Z607,Z607⟩,⟨(R u96 Z1586 96),Z5057,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6101,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3495,(R Z7242 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z984 4),Z4726,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5225 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2757 53),(R Z6787 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3718,Z7407,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4060 u15 15) u79 79),(R Z7675 u104 104),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),(R Z4884 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2221,Z5462,Z2221,Z2221⟩,⟨Z2999,Z7005,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z424 65),Z4206,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R (R Z4972 u15 15) u79 79),Z1398,Z1398⟩,⟨(R u109 Z2377 109),Z5704,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u64 Z3269 64),Z7124,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z678 u30 30),Z4486,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),Z5091,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6673,Z2634,Z2634⟩,⟨Z3547,Z7293,Z3547,Z3547⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,(R Z5273 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6824,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3789,Z7440,Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29279 ok29279)
