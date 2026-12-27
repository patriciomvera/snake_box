import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s29029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195229) (lf 90117) (lf 90117)) (node (lf 1017906985415508131) (lf 918828888023990316) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 56630687948871) (lf 1022435873675477028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 1153024869840420902) (lf 1859755) (lf 1859755))) (node (node (lf 1646761) (lf 136348502523932) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1035930175722438714) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697804) (lf 140752723837016) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 811059)) (node (node (lf 14026940557) (lf 94564040146972) (lf 14026940557) (lf 14026940557)) (node (lf 11879686313) (lf 1135020364117311566) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 6936768483318561112078) (lf 119311441748167) (lf 119311441748167)) (lf 1720444884832141422)) (node (node (lf 50031738740763) (lf 125351037190172) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221912093) (lf 140752723214348) (lf 35738221912093) (lf 35738221912093)) (node (lf 1859779) (lf 122056529362970) (lf 1859779) (lf 1859779)) (lf 3211559))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 9371972904725949218860) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4899528773) (lf 1022424879364341808) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 1153029268558086192) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 1135009369739460666) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 113256140750912) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 828750301762093068) (lf 131405666967695) (lf 131405666967695)) (lf 8121147479)) (node (node (lf 1220629) (lf 1135002771930857500) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 9298276023513268551766) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 792721505279934484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067257)) (node (node (lf 4093878299) (lf 1135043453861691420) (lf 4093878299) (lf 4093878299)) (node (lf 69823350956063) (lf 124805308383252) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407277777095) (lf 972868789715271718) (lf 131407277777095) (lf 131407277777095)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 9371864819434403758126) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 124809469460540) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 1153040264479834172) (lf 17114718415) (lf 17114718415))) (node (node (lf 43433863553039) (lf 1144039658134208517) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 1135033558256894016) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553310987325458780586000) (lf 1153025967607234572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13872496543863466164312)) (node (node (lf 10671562903) (lf 6040322076) (lf 10671562903) (lf 10671562903)) (node (lf 11511308769138242289688) (lf 1117019159478976608) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711884953) (lf 747685509140365334) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 105014166282391) (lf 963857187447767070) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356260921) (lf 140754333909014) (lf 35738356260921) (lf 35738356260921)) (node (lf 66527500738601) (lf 122058140024888) (lf 66527500738601) (lf 66527500738601)) (lf 3293509))) (node (node (node (lf 335897) (lf 94560953008133) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 9298194936729743179822) (lf 3959808043) (lf 3959808043)) (node (lf 5167996997) (lf 124809469526084) (lf 5167996997) (lf 5167996997)) (lf 17248886961)) (node (node (lf 7600842263877932630150) (lf 86865713807388) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1035940071327137868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 720660612304289806) (lf 14564352197) (lf 14564352197)) (lf 1153058410315055288)) (node (node (lf 12416393367) (lf 963883575726948380) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 1022399588180606988) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976598687) (lf 1153022669743390742) (lf 122609976598687) (lf 122609976598687)) (lf 3293461)) (node (node (lf 8191075032088930599054) (lf 1134993975838244894) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8338874188302428700867) (lf 124807724400708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 1044949473497514064) (lf 909387) (lf 909387)) (lf 3359063)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 10773348921001831055364) (lf 963864884297777196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821735768226848774) (lf 1022418281623388198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 1153022671488221232) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 139647037456412) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 1026922976333529146) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 17181687907) (lf 44535523106831) (lf 44535523106831)) (lf 2023651)) (node (node (lf 7674638256168252850316) (lf 1116987273641295900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 9372062995410194464846) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 7010609502809062080526) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544902529086)) (node (node (lf 102815008776339) (lf 139646433181724) (lf 102815008776339) (lf 102815008776339)) (node (lf 11658630518499585654812) (lf 137999447867406) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 107598678076773038304280644) (lf 7674638252865355120666) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 837765192497971246) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 138003608895536) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 1153040263674527792) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017453136196747268) (lf 1026932871938015239) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 6443188288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491847) (lf 936836692819181580) (lf 131406606491847) (lf 131406606491847)) (lf 17114800375)) (node (node (lf 10268876947) (lf 927843783054671900) (lf 10268876947) (lf 10268876947)) (node (lf 16577454247) (lf 136347495694426) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348809) (lf 891800697082265620) (lf 53332287348809) (lf 53332287348809)) (lf 3227907)) (node (node (lf 4093878285) (lf 774706003769131038) (lf 4093878285) (lf 4093878285)) (node (lf 69823216607263) (lf 124809469132820) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 855780696961564720) (lf 128108608413863) (lf 128108608413863)) (lf 3309885))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 9298086850338686091310) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 140754334220348) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 1153040264614051902) (lf 16040927441) (lf 16040927441))) (node (node (lf 81605370723237347941498886) (lf 1135033558995271782) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 927853679464792140) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 1153035863212032012) (lf 14027448521) (lf 14027448521)) (lf 13872496542763149099064)) (node (node (lf 14429642899) (lf 136347495432220) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 1144050653250650208) (lf 2039993) (lf 2039993)) (node (lf 6510305357) (lf 855771900197453846) (lf 6510305357) (lf 6510305357)) (lf 3260685)) (node (node (lf 122608365609119) (lf 1144001175226941470) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806208975238779568176) (lf 1022424877887946778) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16712016103) (lf 972880884343177276) (lf 16712016103) (lf 16712016103)) (lf 3260743))) (node (node (node (lf 1187975) (lf 102263641554972) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 102260621705274) (lf 11611234443) (lf 11611234443)) (node (lf 5436448781) (lf 124809469542470) (lf 5436448781) (lf 5436448781)) (lf 1153052362330144944)) (node (node (lf 1140973581) (lf 86867861291036) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622125) (lf 9371972922318135263308) (lf 35737416622125) (lf 35737416622125)) (node (lf 14497235140) (lf 828750301896310798) (lf 14497235140) (lf 14497235140)) (lf 1007707)) (node (node (lf 14563877013) (lf 1035941170838618140) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261226) (lf 1022408384273760268) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122609909481630) (lf 999906879482658838) (lf 122609909481630) (lf 122609909481630)) (lf 3227927)) (node (node (lf 8191210140077751713934) (lf 9372062969021915398174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 15235530912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 140751985180760) (lf 614443) (lf 614443)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 11611218085) (lf 1035922479141044268) (lf 11611218085) (lf 11611218085)) (node (lf 127007486173379) (lf 138003608813606) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389500973) (lf 7674692308155511570480) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 1134993976576671774) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 1144016568389992506) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920480632667160590) (lf 1152999579327774732) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1859795)) (node (node (lf 1812127763) (lf 95661806960668) (lf 1812127763) (lf 1812127763)) (node (lf 12684927125) (lf 1117010363385856086) (lf 12684927125) (lf 12684927125)) (node (lf 122609976631495) (lf 1153025967741452302) (lf 122609976631495) (lf 122609976631495)) (lf 141304358756543)) (node (node (lf 102265185853586) (lf 138546787385372) (lf 102265185853586) (lf 102265185853586)) (node (lf 16980091053) (lf 1022425976594284558) (lf 16980091053) (lf 16980091053)) (node (lf 1062977070778040516) (lf 1153025968546758682) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3309873))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 9371783754641110941742) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022431476971077688) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 1153030368606601272) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552868493) (lf 1035945571099918422) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 138546787336256) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 140748226920460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114783975)) (node (node (lf 47830836387863) (lf 1026922976333217820) (lf 47830836387863) (lf 47830836387863)) (node (lf 135252682408086) (lf 1117019159478976602) (lf 135252682408086) (lf 135252682408086)) (node (lf 12691900403601495359512) (lf 140748226986004) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3514795)) (node (node (lf 34636696870927) (lf 783713202621235230) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911243935) (lf 137999447932950) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394278) (lf 972874287273410608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473729))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 1026916379263713326) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 124809469476926) (lf 13893214411) (lf 13893214411)) (node (lf 16040730801) (lf 140752388145222) (lf 16040730801) (lf 16040730801))) (node (node (lf 96216999387275) (lf 1144050653720461432) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 963882476483821644) (lf 105015105904783) (lf 105015105904783)) (node (lf 941365585509941392) (lf 7969660050658608447502) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905775456441)) (node (node (lf 1677910037) (lf 963882476215304220) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 9372081021903331885156) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107537437) (lf 140748227002390) (lf 6107537437) (lf 6107537437)) (lf 3244303)) (node (node (lf 105014032031887) (lf 963857188119035934) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 140752723329050) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 936853186835775550) (lf 15638241449) (lf 15638241449)) (lf 3457359))) (node (node (node (lf 1187973) (lf 113258757996572) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 918836584605384762) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1022435876628267088) (lf 114912724082829) (lf 114912724082829)) (lf 1153051262549885104)) (node (node (lf 5435957261) (lf 1134993975837704220) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681343016) (lf 963883575995449422) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14497120404) (lf 972865489972428814) (lf 14497120404) (lf 14497120404)) (lf 2056379)) (node (node (lf 7969822190145161576596) (lf 117653784674332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 1022421578413490188) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144036915261587614) (lf 140752387751958) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277083)) (node (node (lf 10805821584) (lf 837764094731173932) (lf 10805821584) (lf 10805821584)) (node (lf 15369543875) (lf 17181925536) (lf 15369543875) (lf 15369543875)) (node (lf 2056429) (lf 7674638258362913259556) (lf 2056429) (lf 2056429)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1026915279752134700) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1022418282294476848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941709) (lf 1153024870511509552) (lf 1941709) (lf 1941709))) (node (node (lf 11476885643) (lf 963865986829303854) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 112156226453568) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945543) (lf 720658413146783756) (lf 122609573945543) (lf 122609573945543)) (lf 8389566565)) (node (node (lf 10403111059) (lf 95663551791132) (lf 10403111059) (lf 10403111059)) (node (lf 12617810068) (lf 1117010363385905238) (lf 12617810068) (lf 12617810068)) (node (lf 122609976533143) (lf 6493929535256949604372) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099733975230)) (node (node (lf 33537051025429) (lf 1144039658134208540) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738356244511) (lf 138003608616974) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273252903) (lf 828752502127525924) (lf 57731273252903) (lf 57731273252903)) (lf 3277113))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 1135002771931004974) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022421581634715708) (lf 14564270279) (lf 14564270279)) (node (lf 1958063) (lf 1153025970828460092) (lf 1958063) (lf 1958063))) (node (node (lf 918828891447050372) (lf 126452897726554) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 136347495694400) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 1153018271025725452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023655)) (node (node (lf 10256777027746147745798) (lf 1144016568389681180) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524816023577) (lf 1144052852273938522) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564384921) (lf 1153024868632461332) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 88521357615247) (lf 837756398552432670) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 1022431474689376278) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498697) (lf 855785095008075832) (lf 57731273498697) (lf 57731273498697)) (lf 3178821))) (node (node (node (lf 139269) (lf 3473791) (lf 139269) (lf 139269)) (node (lf 15637881001) (lf 1116988373153349678) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 140754334236734) (lf 13893197963) (lf 13893197963)) (lf 17248919761)) (node (node (lf 113811198697611) (lf 1144052852273938439) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 1117004865827717196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 7305586271203111387150) (lf 1728707) (lf 1728707)) (lf 141303956054201)) (node (node (lf 5972893717) (lf 1035940071326973980) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 9372081032898448162936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402653) (lf 999890386807996438) (lf 8389402653) (lf 8389402653)) (lf 3178773)) (node (node (lf 122606218043535) (lf 1134993975838195742) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 124806919094328) (lf 13624713411) (lf 13624713411)) (node (lf 909421) (lf 122058945331268) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 1384593) (lf 9060483100) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 963872580879171642) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 140754334384208) (lf 130305886822541) (lf 130305886822541)) (lf 958515)) (node (node (lf 11879456911) (lf 94562295316508) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 1135020364117262414) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104419557713788950) (lf 6494001589552452780046) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 140754468946156)) (node (node (lf 32437539397651) (lf 1117010363385823260) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723839311931) (lf 1022435872064864268) (lf 68723839311931) (lf 68723839311931)) (node (lf 827491) (lf 846764701211131930) (lf 827491) (lf 827491)) (lf 3260709)) (node (node (lf 2617548835) (lf 94564040310828) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1022420480512458788) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 6936768496512700645414) (lf 2056431) (lf 2056431)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 918828888426643500) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1044959919126413348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056395) (lf 999903582021468198) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 138546786828293) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 1116994970223067194) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 140754334449752) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 679987)) (node (node (lf 11879587985) (lf 94564442800156) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1144027563506270286) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 999895883829346318) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 50031738707987) (lf 126450683035676) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311917) (lf 1022398488803180558) (lf 68723839311917) (lf 68723839311917)) (node (lf 1859747) (lf 140748227035162) (lf 1859747) (lf 1859747)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 11342766243) (lf 9371981911925203976236) (lf 11342766243) (lf 11342766243)) (node (lf 5436416071) (lf 1022431476434206768) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 1153030368069730352) (lf 16980484269) (lf 16980484269))) (node (node (lf 80999653353768227677749252) (lf 138547525812288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 117653784674368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439695047) (lf 846764700271607820) (lf 122609439695047) (lf 122609439695047)) (lf 8523800679)) (node (node (lf 10182728842672787832836) (lf 1144009971319816220) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577405095) (lf 9372062999808240975958) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061472918) (lf 828750302298963988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249050873)) (node (node (lf 33537050976269) (lf 1144050653250650140) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576082975) (lf 1022424877485293588) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777063) (lf 122056932065318) (lf 131407277777063) (lf 131407277777063)) (lf 3473723))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 927837186790375470) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 138003608993852) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 140752388063292) (lf 17114718383) (lf 17114718383))) (node (node (lf 43433863667727) (lf 1144039658604183652) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 1144040757645852736) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 999906878811570188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13872496543863466164280)) (node (node (lf 14429659287) (lf 6442975260) (lf 14429659287) (lf 14429659287)) (node (lf 11511308769138242289688) (lf 1135033558256894048) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1117012018962432152) (lf 792721505414152214) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178765)) (node (node (lf 122606352326807) (lf 86867458916382) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356260913) (lf 124805308432410) (lf 35738356260913) (lf 35738356260913)) (node (lf 13282128667113555558440) (lf 140749837697080) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342661))) (node (node (node (lf 598041) (lf 94567060045852) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 9298276001523035996206) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 1044959921273897028) (lf 5167996941) (lf 5167996941)) (lf 15638077617)) (node (node (lf 7600842271574581174406) (lf 918821190502694940) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 1117004865827766348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 6493947546356924235790) (lf 14564352149) (lf 14564352149)) (lf 1121531562716496056)) (node (node (lf 14563877015) (lf 113255738097692) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 1022401787203895308) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 999902481436082198) (lf 140202699579551) (lf 140202699579551)) (lf 3326229)) (node (node (lf 8191210140627843104918) (lf 1144001175227203614) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 124807858618438) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 140751448309840) (lf 909355) (lf 909355)) (lf 3408215)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 963864884700430380) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393167559) (lf 1022424878693253158) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 7010609521500759752752) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 86870479028254) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 1035930175722487866) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435743043599) (lf 17181925598) (lf 43435743043599) (lf 43435743043599)) (lf 2023635)) (node (node (lf 1204243) (lf 1135001672419213340) (lf 1204243) (lf 1204243)) (node (lf 12685090981) (lf 9372081009808703979598) (lf 12685090981) (lf 12685090981)) (node (lf 135804250415303) (lf 1153024868229808142) (lf 135804250415303) (lf 135804250415303)) (lf 141304358953183)) (node (node (lf 102815008776331) (lf 125351037239324) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 1022408384407977998) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 1153018271965249562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 7527109347266800336942) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 1044959919931719728) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 140752387964976) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136398098436) (lf 963883579015348302) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 125351037190208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 972865489838211084) (lf 122609439662223) (lf 122609439662223)) (lf 16712130791)) (node (node (lf 1220755) (lf 963872580610506780) (lf 1220755) (lf 1220755)) (node (lf 16577454231) (lf 138546787385434) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 936836693356052500) (lf 66526963769431) (lf 66526963769431)) (lf 3260675)) (node (node (lf 1302559) (lf 9371720695450234617886) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 138003608666132) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 882802294725836848) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 963865984212058158) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1022424880303865918) (lf 6107537483) (lf 6107537483)) (node (lf 16040927409) (lf 140752388079678) (lf 16040927409) (lf 16040927409))) (node (node (lf 81605370723245044590043142) (lf 1144040758115811430) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 927853679867445324) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 140752387670028) (lf 14027448465) (lf 14027448465)) (lf 141303956300009)) (node (node (lf 14429708439) (lf 138546787123228) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 1144052852273938528) (lf 16711622825) (lf 16711622825)) (node (lf 8389402715) (lf 936836693490270230) (lf 8389402715) (lf 8389402715)) (lf 3326221)) (node (node (lf 87421577519247) (lf 918821191442595870) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441187619047702584) (lf 1022425977399590938) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257833) (lf 122058408460348) (lf 15638257833) (lf 15638257833)) (lf 3293511))) (node (node (node (lf 1253511) (lf 9060220956) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 102261024358458) (lf 11745452195) (lf 11745452195)) (node (lf 5167947789) (lf 138003609075782) (lf 5167947789) (lf 5167947789)) (lf 1071986469257216176)) (node (node (lf 3288473615) (lf 1026907583170199580) (lf 3288473615) (lf 3288473615)) (node (lf 35737416605737) (lf 9371981929517390020684) (lf 35737416605737) (lf 35737416605737)) (node (lf 14497235092) (lf 846764700405825550) (lf 14497235092) (lf 14497235092)) (lf 1007675)) (node (node (lf 12416458905) (lf 1117005965339246620) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261210) (lf 1022413881831981068) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139652943757470) (lf 999907978994302998) (lf 139652943757470) (lf 139652943757470)) (lf 3277079)) (node (node (lf 88521290481808) (lf 9372080983420424912926) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940561512800755716) (lf 16846143648) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 109412288176133264657432618) (lf 127558248300648) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 15369314469) (lf 1116987273641672748) (lf 15369314469) (lf 15369314469)) (node (lf 127008023109831) (lf 1044959919260631078) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315497005) (lf 7969840213335401267248) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 918828887084204039) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 9371972912422530613306) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 5534689831825006821388) (lf 114912858300615) (lf 114912858300615)) (lf 137455464104146)) (node (node (lf 10134659219) (lf 918829986595848220) (lf 10134659219) (lf 10134659219)) (node (lf 12617973924) (lf 1135024762163773526) (lf 12617973924) (lf 12617973924)) (node (lf 122609976631447) (lf 7969885230639977381902) (lf 122609976631447) (lf 122609976631447)) (lf 140204310257855)) (node (node (lf 102265185853578) (lf 139646433230876) (lf 102265185853578) (lf 102265185853578)) (node (lf 138551150198956) (lf 1022431474152505358) (lf 138551150198956) (lf 138551150198956)) (node (lf 1062977070778040484) (lf 140752387784730) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178809))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 918829986595995694) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 124809469427768) (lf 7047159881) (lf 7047159881)) (node (lf 1958119) (lf 1153040264211398712) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 6443188229) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 139646433181760) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 7231862344203410636812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783959)) (node (node (lf 47830836371475) (lf 1035930175722176540) (lf 47830836371475) (lf 47830836371475)) (node (lf 135252279607446) (lf 1144040757645852762) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691900407449987383320) (lf 7969741118750436147220) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3547567)) (node (node (lf 34636696838159) (lf 783713203023888414) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866543) (lf 1022420479572934678) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 122057603153968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506497))) (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 15637749925) (lf 1116988373153300526) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 138003609010238) (lf 13758980291) (lf 13758980291)) (node (lf 17248919785) (lf 140752388292696) (lf 17248919785) (lf 17248919785))) (node (node (lf 96217938927759) (lf 1144050653854679160) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 963882476886474828) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 720658413281001486) (lf 1728595) (lf 1728595)) (lf 136905775325369)) (node (node (lf 3825410071) (lf 112156226453532) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487963) (lf 9298276032309361573990) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389353501) (lf 999889287296352278) (lf 8389353501) (lf 8389353501)) (lf 3260687)) (node (node (lf 122606218076303) (lf 86867861782558) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 124805576917028) (lf 4765294659) (lf 4765294659)) (node (lf 16712016073) (lf 972881983854805054) (lf 16712016073) (lf 16712016073)) (lf 3490127))) (node (node (node (lf 1253509) (lf 9060433948) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 918836585008037946) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 124809469624400) (lf 112713566560397) (lf 112713566560397)) (lf 974965)) (node (node (lf 5436219409) (lf 1144001175226662940) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 9298122896727891165262) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 122056529264654) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 1269787) (lf 117654187327516) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1022424876948422668) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 747685509408800794) (lf 6510288977) (lf 6510288977)) (lf 3522847)) (node (node (lf 88521290481808) (lf 837764095133827116) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758963909) (lf 1022408385884373028) (lf 13758963909) (lf 13758963909)) (node (lf 1941707) (lf 1153018272636338212) (lf 1941707) (lf 1941707)) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 1116987273641721900) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489772093574) (lf 1022420481317765168) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941677) (lf 7969849220534656024624) (lf 1941677) (lf 1941677))) (node (node (lf 13624369291) (lf 1035923580867362862) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 112156629106752) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 999881590043754508) (lf 114912858267791) (lf 114912858267791)) (lf 2023543)) (node (node (lf 14161207443) (lf 95663954444316) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 1135024762163822678) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 999881590580625428) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 1946378261) (lf 1117019159478976540) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956091) (lf 1044959917650018318) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798918) (lf 122056797847588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 1144009971319963694) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1130507972691607612) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 1153029269363392572) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 126452897726560) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 138546787385408) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 1153024868095590412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023639)) (node (node (lf 10256777031044749778950) (lf 112155286831132) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1405158271937216536) (lf 1117018059967332448) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 136903762043081) (lf 1153025968144105492) (lf 136903762043081) (lf 136903762043081)) (lf 3227913)) (node (node (lf 105014166282395) (lf 8412553054010376405022) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 124809469149206) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 891813892027105336) (lf 57731273498665) (lf 57731273498665)) (lf 3195205))) (node (node (node (lf 204817) (lf 3506559) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 1135002771931267118) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1022425980218163268) (lf 927853687049044106) (lf 927853687049044106)) (lf 17248919729)) (node (node (lf 113811198828687) (lf 1144052852877934716) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 1135019264605634636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 7969669057857863204878) (lf 1728659) (lf 1728659)) (lf 136904835801273)) (node (node (lf 5973155865) (lf 1117004865827602460) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 15235022971) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389238813) (lf 6936768487716607623190) (lf 8389238813) (lf 8389238813)) (lf 3195157)) (node (node (lf 122608365592727) (lf 1144001175227154462) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 124807187529788) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 122059079548998) (lf 893003) (lf 893003)) (lf 3260753))) (node (node (node (lf 1646737) (lf 125351036682245) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 963872581281824826) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 124809469689944) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 974947)) (node (node (lf 14026940559) (lf 918828887084204060) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 1144027563506221134) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 6936723447322287325198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1153060609606910140)) (node (node (lf 32437539397643) (lf 1135024762163740700) (lf 32437539397643) (lf 32437539397643)) (node (lf 33539064438813) (lf 124809469067276) (lf 33539064438813) (lf 33539064438813)) (node (lf 843875) (lf 855771900465889306) (lf 843875) (lf 843875)) (lf 3309861)) (node (node (lf 11208532131) (lf 94564442964012) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1022424878559035428) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958091) (lf 999895885439959078) (lf 1958091) (lf 1958091)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 10773096719422698307588) (lf 9371864818334892130348) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217785703672605851654) (lf 140752723410980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056363) (lf 1153025969352065062) (lf 2056363) (lf 2056363))) (node (node (lf 1006739467) (lf 138546786828295) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1135009369000984634) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027648652) (lf 127558584352872) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 111830139851395718072385586)) (node (node (lf 14027071633) (lf 1026915279751708700) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 9298194954321929224270) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881991) (lf 1153018271159943182) (lf 122610110881991) (lf 122610110881991)) (lf 1720444884832141374)) (node (node (lf 50031738707979) (lf 136347495645212) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723839311901) (lf 1022399588314824718) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 6125057707475405668378) (lf 1876069) (lf 1876069)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 11745435815) (lf 9372062976718496792620) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 1022435874480783408) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 1153035865627951152) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 139646903238720) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 117654187327552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 855771899526365196) (lf 113813078204559) (lf 113813078204559)) (lf 8523800663)) (node (node (lf 1243006692703223812) (lf 102258876825628) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16577405079) (lf 125351037239386) (lf 16577405079) (lf 16577405079)) (node (lf 9076798001593970114710) (lf 846764700808478740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304291885304)) (node (node (lf 1946329101) (lf 1144052852273938460) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705583) (lf 1022425976996937748) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288199) (lf 828759099197292592) (lf 135805324288199) (lf 135805324288199)) (lf 3506491))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 927837187193028654) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1044959920737026108) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 1153049060572987452) (lf 16040714415) (lf 16040714415))) (node (node (lf 81604190059559036492267526) (lf 1144039658134208519) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 1144050653250650176) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632502259728) (lf 1153029266142167052) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13872496543863466033208)) (node (node (lf 10671546515) (lf 125351036977180) (lf 10671546515) (lf 10671546515)) (node (lf 1515689) (lf 1144040757645852768) (lf 1515689) (lf 1515689)) (node (lf 6107521051) (lf 828750302433181718) (lf 6107521051) (lf 6107521051)) (lf 3195149)) (node (node (lf 105014166282383) (lf 86867861569566) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 137999447965722) (lf 35738356228145) (lf 35738356228145)) (node (lf 13282196222757367775272) (lf 891816091050360892) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162439))) (node (node (node (lf 598057) (lf 95666571690012) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 9372080992216517935150) (lf 11611234467) (lf 11611234467)) (node (lf 5436448837) (lf 140752723673156) (lf 5436448837) (lf 5436448837)) (lf 17248690353)) (node (node (lf 7600842271574514024582) (lf 963857187447488540) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 1135019264605683788) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 747685508603494414) (lf 14161584277) (lf 14161584277)) (lf 1024123)) (node (node (lf 10805780629) (lf 113256140750876) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 124805308317708) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699514015) (lf 1153024868766679062) (lf 140202699514015) (lf 140202699514015)) (lf 3162391)) (node (node (lf 8191210140627843104910) (lf 9371972897029367824414) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953832472922519257092) (lf 124808529707088) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 122060287508568) (lf 811083) (lf 811083)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 94564443177004) (lf 11611185315) (lf 11611185315)) (node (lf 127007486189767) (lf 1022431475763118118) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 7231970450385677025328) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 86870479077406) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 1116994970223116346) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758551622) (lf 140753059471464) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056419)) (node (node (lf 1543675923) (lf 1144008871808172060) (lf 1543675923) (lf 1543675923)) (node (lf 12685090965) (lf 117654187360342) (lf 12685090965) (lf 12685090965)) (node (lf 119311441649815) (lf 7969849201842958352398) (lf 119311441649815) (lf 119311441649815)) (lf 141304358953151)) (node (node (lf 837756402512576650) (lf 126450683084828) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16980091067) (lf 1022413881966198798) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 999902481704517658) (lf 130307766132901) (lf 130307766132901)) (lf 3178801))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 837765194242801710) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 140754334122032) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 1153049059767681072) (lf 8523735119) (lf 8523735119))) (node (node (lf 95117487743115) (lf 113258758144078) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 126450683035712) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 122056529248268) (lf 131405532684431) (lf 131405532684431)) (lf 16712130775)) (node (node (lf 1253525) (lf 102260621656092) (lf 1253525) (lf 1253525)) (node (lf 104465954029718) (lf 139646433230938) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526963769417) (lf 122056529313812) (lf 66526963769417) (lf 66526963769417)) (lf 3326211)) (node (node (lf 17044242358287) (lf 6862972508620426952734) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 1044959918052671508) (lf 12819325087) (lf 12819325087)) (node (lf 135805189808295) (lf 891809493980594224) (lf 135805189808295) (lf 135805189808295)) (lf 3375425))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 9298122879135705120814) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 1022425979815510078) (lf 5302214723) (lf 5302214723)) (node (lf 17248936145) (lf 999913479639531588) (lf 17248936145) (lf 17248936145))) (node (node (lf 81605370723245044522893318) (lf 1144040758250029158) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015105904807) (lf 9150512914241415659596) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432137) (lf 5534689832924518449166) (lf 14027432137) (lf 14027432137)) (lf 141303956299993)) (node (node (lf 7895918115861830975622) (lf 139646432968732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 9371981942711529554020) (lf 16711622809) (lf 16711622809)) (node (lf 6510305309) (lf 972865490509299734) (lf 6510305309) (lf 6510305309)) (lf 3162383)) (node (node (lf 105014032031895) (lf 918821191845249054) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441187619047702576) (lf 1022431474957811738) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16712016101) (lf 140750106132540) (lf 16712016101) (lf 16712016101)) (lf 3342663))) (node (node (node (lf 1384583) (lf 112155286536197) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 1135009369000771642) (lf 12550791339) (lf 12550791339)) (node (lf 7315496973) (lf 140752723689542) (lf 7315496973) (lf 7315496973)) (lf 1153052362329948336)) (node (node (lf 5435957263) (lf 1035914782559158300) (lf 5435957263) (lf 5435957263)) (node (lf 35737416605713) (lf 9372062994310682837068) (lf 35737416605713) (lf 35737416605713)) (node (lf 118761350267028) (lf 855771899660582926) (lf 118761350267028) (lf 118761350267028)) (lf 2072827)) (node (node (lf 14563942553) (lf 1135020364117164060) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1022418279878557708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943691934) (lf 999913476552523798) (lf 139652943691934) (lf 139652943691934)) (lf 3293463)) (node (node (lf 88521290481808) (lf 9371729710346070769708) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758931139) (lf 127558583844968) (lf 13758931139) (lf 13758931139)) (node (lf 1958125) (lf 17181687968) (lf 1958125) (lf 1958125)) (lf 3211609)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 1135001672419590188) (lf 15369347237) (lf 15369347237)) (node (lf 7896134315035445444742) (lf 140752723427366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 999902483180912688) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 1026915279751708679) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 9372062984415078187066) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 720657313635139596) (lf 122609573945547) (lf 122609573945547)) (lf 8389599349)) (node (node (lf 10403094675) (lf 927837185984806940) (lf 10403094675) (lf 10403094675)) (node (lf 12617973908) (lf 1144031961552732246) (lf 12617973908) (lf 12617973908)) (node (lf 118211661586583) (lf 140752387686414) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106334)) (node (node (lf 102264984453258) (lf 1117018059967332380) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 1022435872199081998) (lf 1564735) (lf 1564735)) (node (lf 1062975421309026468) (lf 747687708834709540) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211577))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 95663551938606) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 138003608961080) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 140752388030520) (lf 2089199) (lf 2089199))) (node (node (lf 918813498284261508) (lf 6443188231) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 125351037239360) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 6936768482219049484300) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2089207)) (node (node (lf 10256524826167014998022) (lf 1116994970222805020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135252682260630) (lf 1135043453861691482) (lf 135252682260630) (lf 135252682260630)) (node (lf 14564384969) (lf 6936768486617095995412) (lf 14564384969) (lf 14564384969)) (lf 3383707)) (node (node (lf 1288063580369010710) (lf 9371729702649489375262) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 140200551866527) (lf 1022424877619511318) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 1044931881311469616) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 12416589993) (lf 1135002771931217966) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1044959920871243838) (lf 13758980235) (lf 13758980235)) (lf 15906709713)) (node (node (lf 113811198713999) (lf 1144052852273938437) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 112156629221452) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 6051207674188580175886) (lf 6107619411) (lf 6107619411)) (lf 141303956185305)) (node (node (lf 5972893719) (lf 112156629106716) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 9372063008604333998182) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389402701) (lf 7305658333195195957270) (lf 8389402701) (lf 8389402701)) (lf 3293455)) (node (node (lf 122608365592731) (lf 1026907583170691102) (lf 122608365592731) (lf 122608365592731)) (node (lf 5033746499) (lf 124805711134758) (lf 5033746499) (lf 5033746499)) (node (lf 16712016041) (lf 122058542678078) (lf 16712016041) (lf 16712016041)) (lf 3178833))) (node (node (node (lf 1646725) (lf 6442680325) (lf 1646725) (lf 1646725)) (node (lf 6862972516324592599178) (lf 9150503897146556252218) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 138003609157712) (lf 114912724033677) (lf 114912724033677)) (lf 958563)) (node (node (lf 9731956877) (lf 783720896249823260) (lf 9731956877) (lf 9731956877)) (node (lf 11215908654132681310224) (lf 113256140849230) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 140748226936846) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 32437673631771) (lf 1026938369496236060) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026797) (lf 1022425976460066828) (lf 35738222026797) (lf 35738222026797)) (node (lf 193520556769360) (lf 792721505682587674) (lf 193520556769360) (lf 193520556769360)) (lf 3178789)) (node (node (lf 10805772432) (lf 9297996777246626889772) (lf 10805772432) (lf 10805772432)) (node (lf 15369609413) (lf 1022413883442593828) (lf 15369609413) (lf 15369609413)) (node (lf 1941675) (lf 1153024869706203172) (lf 1941675) (lf 1941675)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1135001672419639340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 1130506872374657072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 999903582692556848) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 1135002772669693998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1144026463994478656) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606508239) (lf 720660612170072076) (lf 131406606508239) (lf 131406606508239)) (lf 8523817079)) (node (node (lf 14161240211) (lf 1026916379263352860) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 1144031961552781398) (lf 12819308695) (lf 12819308695)) (node (lf 8191327264458147414166) (lf 720660612706942996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304359002361)) (node (node (lf 33537051025421) (lf 1135033558256893980) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356146207) (lf 140752723230734) (lf 35738356146207) (lf 35738356146207)) (node (lf 108203214782563847118798886) (lf 792724804620124198) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3539321) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 918829987535618094) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022424880169648188) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 1153030368875036732) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 138547525812320) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 139646433230912) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 7674701295563557027852) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 10268893331) (lf 113254932676636) (lf 10268893331) (lf 10268893331)) (node (lf 1405189058732695592) (lf 1135032458745249888) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 136903762043033) (lf 140752387735572) (lf 136903762043033) (lf 136903762043033)) (lf 3260681)) (node (node (lf 122606352326811) (lf 9297996769550045495326) (lf 122606352326811) (lf 122606352326811)) (node (lf 140200551768223) (lf 138003608682518) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755017) (lf 936849888300892216) (lf 66527500755017) (lf 66527500755017)) (lf 3227973))) (node (node (node (lf 335889) (lf 3539327) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 1144009971320225838) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1022431477776384068) (lf 1679437) (lf 1679437)) (lf 15906513073)) (node (node (lf 6420178585566483398790) (lf 783713199668314140) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 1144026463994593356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 999881590177972238) (lf 14430134467) (lf 14430134467)) (lf 1153058410315186392)) (node (node (lf 10268893333) (lf 1135019264605519900) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1022395190134030348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846489043020) (lf 999895884366217238) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 3227925)) (node (node (lf 122608365592719) (lf 1026907583170740254) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 138001327063100) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 140750777221190) (lf 892971) (lf 892971)) (lf 3293521))) (node (node (node (lf 1384601) (lf 125351036682247) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 102261024571450) (lf 33538393350157) (lf 33538393350157)) (node (lf 936861435992506508) (lf 138003609223256) (lf 936861435992506508) (lf 936861435992506508)) (lf 974931)) (node (node (lf 10805715085) (lf 927836086473162780) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 1035941170838765646) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419007622332438) (lf 999890386271125518) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105000063164)) (node (node (lf 50031738724379) (lf 1144031961552699420) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 138003608600588) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 936836693758705690) (lf 1876195) (lf 1876195)) (lf 3326245)) (node (node (lf 11476967587) (lf 1135001672419377196) (lf 11476967587) (lf 11476967587)) (node (lf 47834057990211) (lf 1022425978070679588) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958059) (lf 1153018272770555942) (lf 1958059) (lf 1958059)) (lf 3490139))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 927836087278747692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1022413883576811558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 6936804530807277813808) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 138547525812252) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 1144016568389943354) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 138004280361064) (lf 1695823) (lf 1695823)) (lf 2056439)) (node (node (lf 14027202705) (lf 1035922479140667420) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 9298276019115222040654) (lf 3959840803) (lf 3959840803)) (node (lf 135804653084887) (lf 7674674275065304383502) (lf 135804653084887) (lf 135804653084887)) (lf 1720444884832075838)) (node (node (lf 85232590831888008332066826) (lf 138546787336220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 124805308334094) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731139018789) (lf 6936768489915630878746) (lf 57731139018789) (lf 57731139018789)) (lf 3375405))) (node (node (node (lf 1597579) (lf 3506539) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 9372080991117006307372) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 124809469362224) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 999917876343930928) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017446539126980612) (lf 139647037456448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1117010363385823296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 891800696545394700) (lf 122609439694991) (lf 122609439694991)) (lf 7986798679)) (node (node (lf 1243008891927830532) (lf 918836583665713180) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12819161239) (lf 126450683084890) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 855771900063236116) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 4093878293) (lf 774706003366477854) (lf 4093878293) (lf 4093878293)) (node (lf 69823216705567) (lf 1022431474555158548) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288167) (lf 846773497706807344) (lf 135805324288167) (lf 135805324288167)) (lf 3522875))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 8486430111093989425198) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 140752723607612) (lf 15638143177) (lf 15638143177)) (node (lf 17248936169) (lf 999917877283455038) (lf 17248936169) (lf 17248936169))) (node (node (lf 81605370651179753903570950) (lf 1144039658738401380) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221927) (lf 1144052852273938496) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448525) (lf 999913475881435148) (lf 14027448525) (lf 14027448525)) (lf 13872496543862660726840)) (node (node (lf 118208171532435) (lf 126450682822684) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515673) (lf 1135043453861691488) (lf 1515673) (lf 1515673)) (node (lf 12765696388194831515674) (lf 846764700942696470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244301)) (node (node (lf 122606352326799) (lf 1116979577060065310) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222010417) (lf 1130507970409906202) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257893) (lf 936852087324147772) (lf 15638257893) (lf 15638257893)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 102258473926661) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 918836583665762362) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1022431477910601798) (lf 44535388872717) (lf 44535388872717)) (lf 1153052362330144976)) (node (node (lf 1187857) (lf 86867458637852) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 1144026463994642508) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564237461) (lf 792721504877281294) (lf 14564237461) (lf 14564237461)) (lf 1040507)) (node (node (lf 12416393365) (lf 1026933971449659420) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1022407284762116108) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943757518) (lf 999903580947726358) (lf 139652943757518) (lf 139652943757518)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 9298194927933650157598) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 124809066578008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 1044953871544025176) (lf 811051) (lf 811051)) (lf 3473751)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 1026915279752085548) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 1022435873809694758) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 7305757426680649449520) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 1035914784774340638) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 1135009369001033786) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182758551566) (lf 720654015100207116) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2056403)) (node (node (lf 1812111379) (lf 837765192095219740) (lf 1812111379) (lf 1812111379)) (node (lf 12416491669) (lf 1026938369496268886) (lf 12416491669) (lf 12416491669)) (node (lf 135804250415255) (lf 999903580410855438) (lf 135804250415255) (lf 135804250415255)) (lf 141304358887647)) (node (node (lf 86871821664394) (lf 136347495694364) (lf 86871821664394) (lf 86871821664394)) (node (lf 139100906021037) (lf 1022424877082640398) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 1153024869035114522) (lf 128108474179749) (lf 128108474179749)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 837765194645454894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022424879901212728) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 1153024871048380472) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835723) (lf 117656804655190) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994343) (lf 136347495645248) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491791) (lf 1044923083876270092) (lf 131406606491791) (lf 131406606491791)) (lf 2040055)) (node (node (lf 1237015) (lf 102261024309276) (lf 1237015) (lf 1237015)) (node (lf 135252682408102) (lf 1144039658134208602) (lf 135252682408102) (lf 135252682408102)) (node (lf 12691792317210438467608) (lf 1044923084413141012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3416479)) (node (node (lf 34636696870935) (lf 783713200876404766) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 124805308399638) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 936845490254381104) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408193))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 95663954804782) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1022431477373730878) (lf 6107553867) (lf 6107553867)) (node (lf 17248936113) (lf 1153035866970128452) (lf 17248936113) (lf 17248936113))) (node (node (lf 87420906365067) (lf 1135043454599921784) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 9298086866831360507980) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 720657313769357326) (lf 14027432081) (lf 14027432081)) (lf 136905775456473)) (node (node (lf 1253401) (lf 927853678659469340) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9372063007504822370404) (lf 1531963) (lf 1531963)) (node (lf 8389353549) (lf 122056529330198) (lf 8389353549) (lf 8389353549)) (lf 3211535)) (node (node (lf 122606218076311) (lf 9298077834343338311710) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441187618913452080) (lf 138003608715290) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241481) (lf 891817190561988670) (lf 15638241481) (lf 15638241481)) (lf 3440975))) (node (node (node (lf 1646727) (lf 112159246352412) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 1144016568389730362) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 140754334302278) (lf 114912724082885) (lf 114912724082885)) (lf 1153052362061512880)) (node (node (lf 3288473613) (lf 1116979577059786780) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 9372081008709192351820) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14094467220) (lf 936836692953399310) (lf 14094467220) (lf 14094467220)) (lf 2089211)) (node (node (lf 14564139161) (lf 1144027563506122780) (lf 14564139161) (lf 14564139161)) (node (lf 1126003273486385306) (lf 1022420478901846028) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1144036915261587614) (lf 1044957169407819798) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326231)) (node (node (lf 10805821592) (lf 837764092986343468) (lf 10805821592) (lf 10805821592)) (node (lf 125907840311491) (lf 17181728928) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 6936768495413189017636) (lf 1941731) (lf 1941731)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1144008871808548908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 140754334040102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2072813) (lf 8560136023695180660784) (lf 2072813) (lf 2072813))) (node (node (lf 13624270987) (lf 1144008872278605868) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 9372080998813587701818) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 7010429357724455305228) (lf 114912858300559) (lf 114912858300559)) (lf 8121131109)) (node (node (lf 14161191059) (lf 963865983540641820) (lf 14161191059) (lf 14161191059)) (node (lf 12349374612) (lf 1035945568885276758) (lf 12349374612) (lf 12349374612)) (node (lf 135804653068487) (lf 720658413683654676) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099734106302)) (node (node (lf 15944730714125) (lf 1135032458745249820) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 124809469083662) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 792723705108496420) (lf 1892455) (lf 1892455)) (lf 3227961))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 95663954591790) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 140752723574840) (lf 14027399367) (lf 14027399367)) (node (lf 1958095) (lf 7969849227131725791292) (lf 1958095) (lf 1958095))) (node (node (lf 7527046280383705464964) (lf 9060483162) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 126450683084864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 7010555458514021908492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 1135009369000722460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 1144050653250650202) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 1153018271562596372) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 88521357615255) (lf 837756396404949022) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 1022425977131155478) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 140749300826160) (lf 66527500755045) (lf 66527500755045)) (lf 3547567))) (node (node (node (lf 204807) (lf 3441023) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 1144009971320176686) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 140752723623998) (lf 13893198019) (lf 13893198019)) (lf 15906709681)) (node (node (lf 113810124955787) (lf 1144052852743716988) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458745999) (lf 1026932871938129996) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761491) (lf 6493929531958414721038) (lf 1761491) (lf 1761491)) (lf 141303956185273)) (node (node (lf 3825410069) (lf 1026932871938015260) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 9372081023002843512934) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510190621) (lf 7969741119849947774998) (lf 6510190621) (lf 6510190621)) (lf 3326223)) (node (node (lf 105014031999119) (lf 1116979577060278302) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 124806382223408) (lf 13356277955) (lf 13356277955)) (node (lf 9150634525732254580904) (lf 140750240350270) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211601))) (node (node (node (lf 1253521) (lf 6442680327) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 927843784262795322) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1044959922079203408) (lf 130306155323533) (lf 130306155323533)) (lf 958547)) (node (node (lf 10805715087) (lf 837764092583575580) (lf 10805715087) (lf 10805715087)) (node (lf 11215908654132547092496) (lf 1117005965339344974) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12618104419557713788998) (lf 6125057700878335901710) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 141304224653501)) (node (node (lf 50029859676187) (lf 1035945568885194780) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738222026781) (lf 1022431474018287628) (lf 35738222026781) (lf 35738222026781)) (node (lf 1859683) (lf 828750302701617178) (lf 1859683) (lf 1859683)) (lf 3195173)) (node (node (lf 1335331) (lf 9371783753541599313964) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1022418281489170468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 1153025969217847332) (lf 1958115) (lf 1958115)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 1144008871808598060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 855780692867924016) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1153025970023153712) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 102263641866298) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 113255738097728) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 792721504743063564) (lf 122609573945487) (lf 122609573945487)) (lf 8121147495)) (node (node (lf 945840594210685075) (lf 1116988373152940060) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16577454265) (lf 9298194958719975735382) (lf 16577454265) (lf 16577454265)) (node (lf 9076798002144061571222) (lf 999883789603913748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067261)) (node (node (lf 1946378253) (lf 1144040757645852700) (lf 1946378253) (lf 1946378253)) (node (lf 69823350956079) (lf 140754333843470) (lf 69823350956079) (lf 69823350956079)) (node (lf 108203214782563297027211302) (lf 936839992696242214) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 918829987938271278) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1022431477239513148) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 1153035866433257532) (lf 16040911023) (lf 16040911023))) (node (node (lf 43432789811215) (lf 1035953267681312868) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 1144039658134208576) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 7969849200743446724620) (lf 53331750412365) (lf 53331750412365)) (lf 66527500640313)) (node (node (lf 118207768879251) (lf 117653516058652) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405189058262794264) (lf 1144039658134208608) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885001) (lf 720660612841160726) (lf 16711885001) (lf 16711885001)) (lf 3293449)) (node (node (lf 88521357582479) (lf 9371783745845017919518) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 1044959918186889238) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500754985) (lf 972878685319921720) (lf 66527500754985) (lf 66527500754985)) (lf 3260741))) (node (node (node (lf 598033) (lf 86870478536732) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 9371972905825460846638) (lf 3959791659) (lf 3959791659)) (node (lf 5436448843) (lf 1022435875822960708) (lf 5436448843) (lf 5436448843)) (lf 17248886993)) (node (node (lf 7600770206283894702214) (lf 837756396002066460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 1026932871938179148) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 8559964868217642598414) (lf 14430134419) (lf 14430134419)) (lf 1153058410315186360)) (node (node (lf 10805780631) (lf 1144026463994478620) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1022398488668962828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567305452923486236) (lf 1153018271696814102) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3277077)) (node (node (lf 7010483411371519295630) (lf 1116979577060327454) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161633475) (lf 124807321747518) (lf 14161633475) (lf 14161633475)) (node (lf 909411) (lf 122059750637648) (lf 909411) (lf 909411)) (lf 3342673))) (node (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 1026922976333479994) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 1044959922616074328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899)) (node (node (lf 11879456909) (lf 963864884028997660) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 1117005965339394126) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 1153012773601722382) (lf 122610110882003) (lf 122610110882003)) (lf 2089087)) (node (node (lf 50029859659795) (lf 6443188252) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723570860061) (lf 1044959917515800588) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892579) (lf 972865490777735194) (lf 1892579) (lf 1892579)) (lf 3162407)) (node (node (lf 11476983971) (lf 1144008871808335916) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1022431475628900388) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859787) (lf 7010609516003201613862) (lf 1859787) (lf 1859787)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p29029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c0cb8d789f13213c39983c88a0314043494f8781862e1a7c2c39306310ade17482b69f0717f43364f818f161e8a7bfc03b007a3df61a483169ef708cc6094f799ef2019a7bbc0671ef202aa7b9c6350e2d3d8e2fe82a49ebb18cc2d84f5b9d021eb215bc25d056d3d663578f5a8b2315f42e68590905b20b401d803f0d1e13ba408c82b10211d36021883f0e9a031a7a4c3b70609320e37786f105920efa63cc6270b351cee418873b00cd31be7a48066935f26bc1d289b6982f1a643058579062e0c5410183730b161bd44078839109120b63438f591eba17542fc8c170cda20b45d88bf098d7058404142c3858608ba5d8cf6511561b825c4cbeb178a2e2428c81ad17611fae3f58765907e1d925e0c8170ff52e7e3778c6a915705ac7b1482d8bf2180c0258051096a3ddc36d8bc1173e22aa342c847105a1a125cfcc7918de12245cf48ab8d1e013402886870a4222ac64184f518dd2f060268bc0985b122427a88aa982f3d747ac8f7b0d0e3dcc37086630baa305c1a68082982f320c616868f0d0e18142fc804d0096013c0288bc1173e305c16e8c6f0a420ac427a88988fdb1fb43adc8410eb53dee0828bf098d7159c6354f798e8a1ce27b9cf79099614dc3778f729ef31b6c2ea8f789823013c6084f798a82020c7bbc04f009a1a1c1994f75821a04da7b9c56719150d061a08f718f2e1e3a7b7c419097528e67b783a5073628e27b7ca65072e2b1a7b6c04d009e0cd2417c839105e1a123f7c8310fdd3dae41f874c9d731a9c27b8eb90b351d1642087449ed3076c1994f6782960cca7b2c16d1ec7040c0414f61872a0cba7afc04d009e0cca7aec6871eb70d2436f4f598d0e17e42e9866708861b727abc10501053d562a086e09ea705ac7a8c10503e93d3e34784ea9e933d2439d4f4d82063d2e0b581f49e9320c43ec4f478606020a7a2c6f107253d0e02582e29e83230c46380829e7f03ec0414f3d82de020a0c9c5370a3d06460c98023032139e631786a51cf13cee12f837d06b93ce617d8f378c720b7a79ac15302b613e2797c35d1e5e151a799c23b04093cc61ee83d709d13cbe3d387b70ffd3cb637786b10c761c5a795c10303e51f9641c87e48fa720243e94f298f6e1e9a40bc82b102d3c9e17482b890a3104c2d7479d90a21e74381c6e70e0619fc1ac4f259d02210a791c3991cbd3c860de81ee9d7f15ec75f4f1f8d46189c3804f1d85ca0f3278dc4010b353c6626384b49e2f0e0c78ac2e907993c4e228847a9e231104041473d8e7a019a3cbc8310f2d1e6e402879a9e1f135427c4f0d8b52175a785c6190ccd3c2631c866c904b20942f547158c6a1c52783c63905b5211637286a50e091cbe39788449e0b09b43044f0381b612da780c3f508f53bfe13383689dfb135c28f47f590a61fd2383c6e70e0d3bee03d807f03d93be620981f09def18b43834807908a211c3d747318e62201a733c6f11ccd3bd6139818b1de70eb41b84ef18c2e18221b4c6f106d10dae37883ad06d53bbe378836a9ddb136426d802e9dd71bc41da871a9dd31bc41d78e549dcf1aec0a583348a471aec19a451d8296148c345851c9dcb116422b802e9dc71b9c35186270e05167e2bd859e9d9711447654ee18e3e1c5a76fc3b90e2d3b762bf8583045d208673187008e6b1cd441085ea9db717ac421885310411ff639887fc9db3211c3fb4ed788aa114c0174ed58056063a769c09b07be04740174815902a215a768c5810b0600ba1b8c6f106e13b3e35287009d9b135c2904ecb8c4a3a7a764c6e70e053b1e06d826d07620b7a762c6bb02960cc2761cebb10a11c26373825d0e11205641c88149d83098415b4823904617aa75fc4010b3d3af60c08d809d73205c41587e68e130e7c17487091d720ada1b4c3ad06d139e63748261074a05f473c87088e031b9c3804ebb90a6210a3c5c82b0f153ae63c5882b10b13ade1e2833a8e7b20a439e4eb58d26046c19845a387ae105a163c04f0b460b1c1174eb3820607d2059c039053202ca758c1170d25141e31c80bb01661864048826f0c1107c635c81f089ff13fc28386929d5f00ec0b380829d5b15fc2d586089d5707ec10b4ea9809e098c132822e9d4f15f42c083f69d4b092412382a29d472f8c2118be48947128c1ed841484eb07fc13a4ea1886a10dc23d4e578946395a74fc6f104ce182274ec16f088e3a5a74dc63d08a218226cac2350476365274cc039053e11dc05b4e97809e092c0414e9584820f1c19d45178a2e14443494e9380a210ec0414e91823a063a747c29d1d0d3a3674380b50c4a0a8a745c36303193a2607e81ea9d0f00e4059477790821dda742c16b03e51f1641f87c49d0711140414e8190a61e7273fc14b03d139f610a82a49cf71b9c1d2862f04c21c1c73cce6d06b939de2be85909ceb1aec34947b590ba0f34399c7330f690fbe1f7802e9ce708440414e71842a39be2be83f50b2939a637883688f3f1b9c7348735108639943cf872f10aa1c1438386730bb21bd2732c35b0cf23992736c8551cd7211c3cf4e698dce1e74428835b0cfe1c12733c26d06d139961ae85dd0de9398e2f588551047211c4114e618d2a183c37a4e5f8dd206041ae4e5d85d218bc1cf83c90e06396e3d68e5990a621420f8c57f0c7e08b42d941ef83de01dc0f84e5787b6107272ac6b50e35) (ReplayFast.packedGroup 6 0x8fc39e502d875e40b48175041875609b41b8503f8fd614c281ec69d0e0940ee311838f0df540e63528704a06f08b419a503582320532819c3490629211e0c08399108d40c60f781911b0540be35a83af0e2d40b62fe8370908f0de4423502b871a1bea813c6af204d3eae1a48faa86bf06041d387070e0a178c33f835ea05318bc383482b8d6a190c415502786921b82812c3490625408e13182a6a043098c16f501f84c6182280ec4d70d25406e7728608a0333b0c38250179f6a0dba80ac08b005d404e10a8592a023030c31882b8a01f1cec3a8500d8c0e0a9a247c44f018618c4247500b88a215a2804c07900fa07b2803c07b03e540162f48546a007135c275500187da13a217bcf7105ed3ffe1b181909ffb085430f85949ff70e3437e4ff986ea3fde12f835c9feb19143044c6f98de130a7f9c3a10e093fc604a80e49fdf099c7344fed84e23fae1398eec9fd3023c7434fe7841a0a8a7f2c61107061bd2718c3f90b5d358671884f51ac13f8e29386c09fc33b0c37a4fdf87ae1052792c6f51e4a0d6a7ebcfd70b5d3f7631d86b10872111c2d74fdb87ca1eac0334fd98d82202640488329faf20142da86c09bbb37a46ee84f51aa13f5613682e29fa7024c06e4fd18e5e20d27e7c16f0a853f3634b85b70d853f2e3f287f89f930e9c3d38fc09f8f1ce43c882f49f8b08541894fc38e4e1d3a7dec1391f631d943964f018c3a3c027cdc09301bd3dde30e83f51ced3dd607d80e29edf188437c4f3b820a07b2799c5050a853cbe07b80829e3714ac36047cf8f9e3b863f284f69dbf03e407144b38bf612ca75cc3d708313ade2db86c09d1b00c47bb4c178dca305a732c6eb1e5d39760258fbc98f3007c7b748ab8af63ae2283c0390a0d214e01c8e8c908f1b9473248418dce397241fc6a71e351c2631787089073090475b48378af63ec2418c68b1f3520ae3778ede905301147ba48278af631e2161c04f0585209612a88aa903f1bac79d481d806a3cca40dc6ef1dc1204e0468e9086bb1bac1ae45898af216222cdc57b0b35081e01a8206841300d41044205806a08121f3c03707cd0f9601b83e487d300dc1f440a78062029a054c0310151028e01880a2814b00c405240ab806202aa09cc045027104de02281368277011409d4135808a04d2092c0330249031602180c48193010c06440c78086031a066c0430199032e02180ca843b011c10e421f808e087a10dc0470435049e019812687d700dc1f54221808e0882091c033024510160248404880f012420344038092100a204c04908111c1637387048b3b15ec2ce480d908e2032404c85310251f8642987e08e5720a439547bf90521efa3bcc8290ef11d2641487488ea720a43a947db90521f6a3e4c8290f911ca641887288f7b20c440d47b790621ef23c1c8310f051da641887688ebb20c43ae47738f6e1dca3f4c8090fd1203e4158824900b20e441b47c39072203a3d5c7ab0f8520063d5881e8fe71eac3f947df8f561f7a3e6c7ab0f991eee402881c8f5320143d44791900a1e423c2c8050f091dee402877a8e4f2104393477f908220023a0c8410f751cfe41f877e8bd7209c2f540678e82019a39cc73f00cd1cde39c80668e5b1cdc03340178e5a005a395c72b002d1ca639480168e4f1c9c00b47a78f4e1edc42e8ec89f830e9c0c0835b0d061b9c1ae85e90cfe178c76487f790aa211c3fb85469def1b9c77b43598dd60d621afc6eb06bd0d6e375835a9cc31b9473045478dd2151a2c5c5790b150f6e02883da892701442494f958dde3e527b9c6ef1ee53d762bf8f5c9f4b131c7d24f9f8c323e7a79cc2631e711c563778714858f092416340b381fe02ca2d1c0510b453b1e3228ec69f7f18b47674e5780a2395a251c05109453aae1238eaa9d33040474c422f809e08ba20cc05108311076028841c882f014420b441580a2105220dc05108351c6637787188e2f1bbc38b471b8dde1c6a72ac6ef1ca9085e01e8216817300e405c40b5807202d2100c58304010f862c083e081c3012c07040e5809603922d9c57f0b650536026814c81c7012c07140dd8096037206fc04b01bd02de01c80b6817700e405d45938afa164a2d8c57f0b6116be2bf85ae87ef00fc1fb436d8de20db21b7c6f106dd16562be85948dfb1bb437e46fb8dda1bea37cc6ed0df13ebe0258fae8b2318542c84edd809e3b72753c03f1d4d3ef606e80951f77025c3044fb9883216041ee86929f6f1a4c08f8fb29f6b180413982710d26137626e84df005d3ece30085ff013a3b427b4cf69065d3ec6313859c9f5f03ec24b8fae8927124c1edc3db082d3ebe04b80de9f5b09b41d582de9f1f15fc1168f8e9c0b0eb477348518d5a18dc2bf85c910a12c7e35186a5163d344668882b11c090d2e1a6834a9f571ab429b86e09edf009c22c8f6e9f5305b40fa4fa782c605843704fa58c6e114425b434b8696020a7d1c6af0baa0d2c36f4d27994a06946934dcf9b9e33b42448dd09f43007c010818e9f3f18dc263866c899718dc265866c9f3b1abc1a6814106611e76372879c9f37140c3704f998d32182c37ac6e50de93e5e2bf8f8e9f2b1aa47b9478990561e227c9cba116ca065c5e14f91880231a272dce5b07953e3e2e486ab1eb93e36039807103e93aee2e486330cd11e7637a8ebb0f391f4641587d09f17)) (q (ReplayFast.packedGroup 6 0x18fc16d509ba1361cb2853c10d024912162f685fb08fd11f624285f308f94296138836ea14710841e9812320fa0f92850c77b0f81427e16a901ea13b166410e509b8eca1cfc09a821b0356426615680dca12f00c4078872ca12b16942858418a12717d430384808c9319543248608a1231b6c22385d70b2a1b6c30a85d68277019403084890366100c09d908f8f9a1dba25cc3d307c912ce25984b89ad701240228d6aa11b18ec38d508b87ca1eac3a5508980fa150a843c0770a85421621d841aa10705b483d908180f607d283fc5ed0bf6120280fc625203d41f63d58762a0f705b42a1474d81121d3283cc0fd1f5141de213873aa0eb1ae431f822d0b6141ce31186fc88ef11c423b8608a0e308f401a804502a61cf2834c159021a13d409c50678a861aac34944e189c21a4a82fc49b01c1415e01380b4a0ab0434091504b8936106a7dcc123001a028a788c5a50bad3bf619286929be3043c0cb81229b2b023405a4d898132063a6c2c73f0ee935ce3b281389aaf021406380a50e8a1d3a6a0c123209604da699c0850191346640c875099f3022c07a80de8e073964740870299ef1ebc3d68e6b1cb21c0a66dc6890665335e375867b101e1e8c42c87028cf719ec3408c7f9d9230067368358972b094410b470d8d5e0cba1a5c54f0aa6255218fc1031d090afe01f8f1080b318dc2638619063e19ac36b834b0c6e131c22882bf096e186402c8609063e19ac36b870d09011f76350852b09ed1c3604a82d101ea037430c83bb0e4a1bf41488e868a2f1a5c34e86c3107620cc4088e590b12176476444138cfe0d6218fc637098e114415f84b700b2186433085170c123bf423f8637098e114425b80f90962186418f841320ce3ae228bc34906971bb483442bf80b218642638637069619ac15f81dd19050afe263863708a212d41a484c70c6e18641a5866b00b20afc209c31f06363d7215fc2550e22114439286ed0c120afc28b807b086a0c14145847e8697114426386370dae09641a584b50876417c26384510c6e0d2c25a80510dae0c74330871100b21c3430c905708ba121c20985a90fba06ac0ea81c90e4a1bb430484810dfa023c18684eb172a3bb40fb81fd1b3e31fc10f87830ea230046774cd1822204d2600cc0119c6032c1588d8898ff08d41198df0980303ac6d74b958522023c2758eed03ee07f45ca806100c6016c26187d90faa1e0c7b5821f1ae6338c6008cf8972b2e540798cd119ae336c11a823b18fe3614671c089018d336e0798cdb085e130c3ec87690f0604d410f8d4099b703cc66b8cdb026a1db43c2821f1b41336e66d8d570562032a66bc7510eae1da43c187df026a130c032842f043e355a668c0f3001a334406387510eae1e0c3ef84c300ca10bc10f8d33021a355a668c003000e03cc63f8c6f085e33440868cda98ff08d411d8cf6980333946ca821e972b3a1c0738c010fb21f545ca8f6b001a031c66b811119c53006261842f1b612e563ae8769024a04d468c48198ed204d23eec7110ad51ef626d86928b8b08d411043618d7216ca1a5c6d70e220164263861908a218dc1b0405988a2131c31b857f0afa1a4434480590dae09642eb843b096a12c40ee907280b3131c31b86190cd61c3402c834b03ae114482b804b01ae1a440e88ed10a2304ac08f434b8c6e131c30c870d0cd601642bf868908a212d4750905480b31144240848708a20c6c1a58819172a09542be858308ba03fc83085110d7a1f747428bed008e10cc11c85c50f7a1f645f284c300b6016460047dd97e630346098b8b047e10bc07685c509861eec3ee451184aa15fc2288819096e1c443928c7f01fe014475786890d1a14447dc4c7f881615aa600cc6f01da2e1a5cac2550afa160c22e8c71181e31fc11c8431172a03b426187d90f0612048308c0103f2087a40cc6890afe114425580f90592419c06e8eb9011611fa1a5c31b04aa18042289057090e12d4258804b01f20b2482c8711077e3f4c1b7838f05263a1439286bd0696107c5f68bd50472171440c87c50e7e087c00a81f9080a2ff2386c4c708a218dc38684b50962077483886910d1241ce388831d0a4215aa838c4c708a218dc38684b5096207743888619190619ac36b836186c21bb4392436183ba1c4402590570c120b441df831f06c20d9c80b856a990703e41648c831cb941a63778724a0cb2d242db8b3ea0bf41a42eb505d863e1a4a77ec25520bd1c3602885970c32131c31b834920ca19ac12c843b0bae41a482e86ef0e1a3ee418e8efca0df1a7c34a86c3107620d440b872f0b36176437a505d898e18dc30c90650cd6165c1a4843b04b2175c2be831f0e4a1bb480e905c89bb137428f506d8d463b8c40a8826a0d7047c01750698afa145e38887250dda0c7c28b905ca0cb131c30c845120ca03fc2404eb9886a3ae2833c25500a2114482b840b0106058477e506584aa0144263861908a2415c1a38ea10105418e0fc8204a0c30a5410b505f85164162288c45109021bf414c9059096e1444275505d8dda416e0288fb8a0b30b2407c8304a0af00fc01c847ea0ab160434884190ac212dc0eb851e9c67392471983c51c51414e378836f0c021a4a828c6f11ce93cbe79782dea09f03dc071504d8246412e3ad8766a09302340c7504781ea02ea822c62f1d9133b60d68ceca087) (ReplayFast.packedGroup 6 0x1aec19485d70832382c2c2858f1c1e06bc70683d3026a1d9c3b587410ea60f9c8cc845d1a0247d465a84671c2204a407d91eca44334648cc521f82da471290ec3230629486e01490cf045d48662c785d68f7b0f4c03280610f7a429c2c2875f0f7e0fa23dec4f500ca018485387590ebe1d8c3e287bf0fe614bc29886bd24350c8e90c8def046637e419187bca437019411883d30806101c1f28597097e175c2228e10a4330c946ad8061021600ac3de86b906461abc35d8df90472385c90a8e13242e383c27a81390ece1d6c18781251a69485e21d8418a42b05bc909c4470a851ef660d8c1d0f7948469068cb4a41f008400d843d1ead483622e80fd0169482e07e8e86864b306c60e8325215d482606f8d00864b044c1928314a40f02d465a520581e2119c05252038846100a900c259010547fe0b6918d81ee07ca3cdc79b0ed941360a8904d231940d60db9034a3fb173430a8668a3f742bc0a651f986561a4a7cac7211f2947de21c8414a3eb022c07a80b4a3e7044c0eb814ca3e333e41d89164a3df110c2a15077809241da8f6c01b0042020a8f5c019003e020a8e5c1cf23953ee63a28fb8a3d30f641fb51e78d5a1aac20c51e580920f4c7ed51e384b2175a8f0c11d0329477e04780910c11472e28491caa3bb163c1fb51db856a03128ecc489018d475e0d682b1018947560d68ce2a31300cc8c451d3806605642179188a3a306fc85651cf87a6166420251cd83a23f4a053c08508ce029a8a6c61b2299472e0b19034a39303d474351c789ae14928e2c03901fa020a8e1c497094218228e0c3e50e821f1a8dfc6950de9129625284ad0c110b0616082cb0c1146f620f807b0f7212e422e80b4a377073c81a51b989ea04da8dbc10f024546d613d80a6a36710ec2d483daa363058c284814ca35f07e43c2879b0ef6081410d82e9067546b602384270b321ce48d5c785043d46a601a8155008a10cc82151a78a26046c0a651a5804e03828d1c4ab0829082611981f904113e6e2558f9aa343134430c8482a33f10d42558fde9d07041c741519d804a03828cdc03708561cf28ccc0890189465e15182a901fe02d2752cea505860cc28cac0af1da1464e0498ed0a26345a48985191925e26344c98973128625941cd840120d9463e0a8918d821a04d28c5c689066a3db40a28fb2a2d71a240e281bf06693dee8b58c63085231da5f9cbf31ef6300a8c4c73d0ebe048a8c3c0f5230b022c06e51838c020a9c8998314a3031cf435f8799068545fe03f9080a2fb03cc0758b92a2f7188c1c886fca2f31a241975177839e06428bac10322e705940fa517182be336a8b7c16522db03f40fa4bf3847e08e45f9516b886210b462e4fb98eb63ee24abc9590b6e255a8b4c01f00d202d28b3c69109d9459604580e0985745946158235182545961218239180d452e21c914aa2c7057c8b0c1c103d5457e0dd81b706611fae09b87eb0a5d4576074873ca2b73dac062515984920cca8abc69109d1455601180b4a2a7161c5f04bb7809201145db515182c2453e34486910afe1604290851f0932105a640cc8d186f320435f8c36a29b0c0c3364ea79ede3a9a8a4d14917a9452e2bf85810a0a10628a4c59917c5451e0ba8bc2a28b1a247af5133807644ca8a1c6890afe160c1988333076e08ba8a0c0670f560faa89fc54d15650d6e42a8e6b06b53e460b7808304aa094415248af86361b7a456c6890bee17fc348857f009a012c02888bb0a4a12ec4578f91115944f66348c7b09ea2eea89dc2fb0cd144e60bb8a7ca26f3dbc4aa51358d2213aa899c11522630234768512f83ea0594275512d80f207d2895c17d165144a604580b4a24f1c7c38a51258c82159472a4f5b9eb60f3228dc43b0a3540fe81f8138a2471ce43cd88389e1b17b42fa82de8a37093478645158a2a146c349512181fe3a1a88fc2b51bf11f7626a87dca23b09c4734511b81fe041c23f51198c32445e26780fd0901445632e86510c11444e026804b03d144460818fa8a21f13542a3510d8c6a3ba2885c6330b92199a884c6171ff5441e2bf86b720391dc63a98770a057185c81551058d5e0cc2881c6170df544067f08700a1ff246c48c85490a96244c49090fd8c323fea85dc71f2176246a87dc91b0a962484338c6170df119be33885ed0cdd20fe2bd883ea1f318d48174eeb8c82159477550f79fa21b0287ac6b521d543ce6d78dd1078a36f2878c6af21d543be31086fc86db02341b6505189ae414274dc57f1d3543b61f18588a1d71bc434950e9849e0c1228ec5610a39439e35d833090131d1c051459b8d8220242cd50e58736097c63f50bba1762482871c61f042a43862e6859291bb23740f781910302360a86fc4011155437638f86f8a1b71bbc35a8692a1b3152448c50d784be23d286ac7231edd434e1fa8590a1a316d47bb50cf8d721a4a866c6b5065d3fae8528feb06dd39c63128e70a1970fd430e8595062213ba864c31109e1431e2a98a4ea18b135c2a1480d901a20d2861c16d1e75430672c8ec885570aac153820d04d200ba85fc12f066142f63578349066142ee2a58918a027187c80950b98baa3dfc04150b7823642d63678692a167067c0d68d56827f00a4011813f09b942c615a821aa15f046c34950ad811603d474380b519f203742288645203d42ae3e68756a153))) (q (q (ReplayFast.packedGroup 6 0x6ac0f6476f9836307407880ed196a34040e390ac87cf369c1f384f31ab6011405f8e170252384c21980631a6a00cc08b810b0042006c7bc81370ed61dbc39e87f301ce3c440414f79835607ba703c0bf1c2e04a4709843300c634d40858021034a32d48e2816b1c0e1afc81f43e79ab63de41f381ab03de369a7bcc02b008a02fc70b81291c2610cc0318d350066045c3b5873d1d523852788c16b1c0e1afc2984ea9882a12648d18e1101da34021f3cd5b00c60f9a094c1291b4d37e624f80fb01bd1b4e2cc82208a1f1b3485743e7821604d2094c063017e385c69a8033022e008400d816d1bf2384421881291ab601141f38e0f1c2a143c36991c5010632d407380f7212e34047b5848923aa3c846c346d382da401a287c1ab037a071c6c38d0101da022424490770ea2031a1f3c1291ab6011405f8e171bf23844218816d00c634d401981170042006c0158c1b183a10e48e28083196a039c39e875f1be2361c08e8e15029310e40b685051e2104a60b6802b1836307408d81291c1e10e48334129817e385c6fc8e11086205b40318d35022e042c010801b009204a4706843f07ce020c07391888253012408c8d87086200cc08b8129196a065c04380f11ef24812094c1191b0e05b401981170046306c60e80fd025207b48e881ab1a0203b483b875119c5018e69a814f00c605440ac81571b4e356c7098e070232361c0a48cb5032e021c3698e0d0a1e383c1e985a71c2237e622192088a1f306c60e84390a1e42ba369cc1b183a10fc270850f8da6143c2a145a788ce422c90241499a6a05446ad81571c0e05647098da700c6053c05f8e170046008407e91c5087210fc2218e0f1c1a38441e98129241a47048e783211bf104a624384891c2a34040ec80de817f34d401080bf025205640a44129817e008409481499c26169c6d341299d5202fc0948d35022e042c09187590ebe1cfc3df814908ba4254706842b09720fac1f28e0f0b0a005421d851b0bae37e42cb821e829334d40948149017e455408b810b01ce04048e98e10a12b042c09187630fe6052408b802108ea38448e9842f01da15cc0738d010a5e0afc6d384f302be356c27a8e15233e383a754c0bf00423aa470985a70daa3732754c5270046008400d80291dda13aa09fc4c707ed02fe69a8c1b183a02fc0a8815902ae42dc6ad40bf996a04a469a810b0042006c0158123017e039c07880e91b4e384468084452412020c709815f212a383c24d8ea9027d42566ad87590eca41a209fc0230042006c015849b082a037c0e3813e817f34d40948cb5017e11a485a40bf8292042c08b9189083e048c3af87490056306c60e80a50022021c0428d871a02046408e8d5b0d2602fc70990951c1e108c90d40bf8216045c8c4841f024600cc01591d3017e3844707849b1d53169420b4149808a05246ad45a7888e487a094c1291b4d0c963b58134825334d409483e71ab60c942d38def834a32d2429c73d0da31d7c09240bf884a02fa2d3c1511bde045c08580230042471407e8e8702da214c13b8e13024a1d643af87650ef2418c6fc8ea90b5241a470743e7804204646c381971b4e32d40af91c4825301ec20f843b088a111c2208e0f1c22384c70681590252356c1f38da68253111c70981590882383421d8e0f07a61114708841f00f6042c01184f502521f143b292032372121c24485a687cf00cc08b80231836307408c8d87032e32d48e880b51a02117436843259a6a0c946ad81191b0e066c1f346d181da47921f3cd35064a356c90a81491b4e057c1f381170216008c010801b0da2462470680e701063a4c2228e0f1c22428c078845d240d485660d8c1d02b2055c85bce131c0e42dc857850f242905260158049008e383c6fc8149087616a420c46d1864a356c6d3815f07ce34d408b810b0042306c60e86d1057e383c073804923110f9e1928d5b023600ac60d8c1d083e0f9c70786d11c1a10ac709816320cf1434788d06708310c9660d8c1d064a383c21d86d11c1a3c4421584291c26486e7088da7241305b408291eca37b13cc09c4f11864a383c69a8151008a00cc08b90a70ebe1cf418a801b01ce3a4c0b58da68da310ec0118021003600a42c78eed062a1a4c3688f10a20f054401983d3214e02fe27a8045022e042c01187590ebe1f143b2873d080646e40738487017e169e0d59208864b0c941f3c4250842384c1f38e0c864b34d40a880450066045c1928e13088e0f9c70683d3220e019c3d585a70b0a0fa2883c0210036039c041816d1b4d42d6708865f1c31169e69a83250b4e384a3dec139211e101a2d3c4470046008400d80291836307477690b5062a485488385d687cf111c0118021003600a460d8c1d0b1e3bb427090b50d72175a192c151021641a43b383238eb6049209dc7670eb60544853412982a2011408b8023088a11047088e0d212e46f465a4117864a356c1918e07048a385c08b843b088e11047078e131c1a04a43de8d3482530c946ad83231c0e091470b81170876383c2238e1309ea110470683d3088a384403d82371bf20194030810b0046306c60e8eb1065204e4705876b02761f246808403090e037c70a81c71b4d045e1918e07048a385c11e8def046e37e41928d5b00ca018402e8231021600ac60d8c1d243a045408b8eb11b0e169c90d82ad0d5e) (ReplayFast.packedGroup 6 0x4aae040822ea5533ae425852a783f60cca952c1fb045d4a8e1d78fee905f15ec41752a1876e40da94fc30b06614a761db8ec4a5370e5c130835ca533355c14145898c1a162294bced708f51cd631487348bd317a41ae5295811a0652949c1bb03d54a466c38194a51f1e2414149db82fa276a417c6a7105d16c631d86b10b61490e1329242a51b190c1dc8e54a51705d40c08986a5130ddc1ba890aa50f11442405285871649c2941c0a10c260a0a940c07d00ee0c1293fc25506090f661ec845aa4fb099c1c5836e9fdf0e2c7f7527b889e151a93cc3af06e217f4774447988e611e43045277a3be02d293ac26706dd465e8cb808d055149ce07f80ba9ef317b42fd847a8b273de41b743ef8c3a39dc1f78592a4e30eac7334ed5804e3b52937c3b11ccd49b60808ea8a4d7058c0a650a9845a42a281bc6b9206d49a66df83c51b61499e04d808d09014996026804b03cd498e01380dea4c348dc1b8525f84520b6292ec47d090200fc76b43ef841e0fba92dc8170b3d49661d088449e071914781525784da0ec41b8525588a218647d291c90901494e1d08706a4a3023405c524f8c3619b27f3c2651fcd49361069244a49705840a65249845a1ae483a832f0b6a0cdc361524782260532922c26b04520802792cf9910863a0472c86990c163c941ae867f0bc63b222c5c60b0d32162a921c20d0401490691b90a4a45340bc2fe9228a47f098c30d8608a47b060438387050bc6178433e8e64a47707c483a92398876105291bc0250052063a1b6c02504ca465a047c0b9011e0db27f0cfe11d911e9e1bb87a6a173174c85c50178de2405a915c6e7245546be11e91ae8293452c0a4476f82b21dba8f2c42123c91e6e0a9879aa35b08e48d651838bde460a7dac6f11f69474621991d09a3306b468c46d384721b4a60ec0ed183939be34e8e6ea3af02248eb50b3839207ba848c0e9216519ee12c90908bbf177c33d52358c42120290ac155242944b6219912ca467055c0934f57809a3d5a918c157236d02fe07680bea36b03bc8da51d981da47628e7c42d239d46e60aa91b8814f03b4053522f837a07b2898c0392261355e0748d568973109425c50a782aa429a84ec239213948b611e82048697152c1a54fcd8d3e3f3290cc2532431484624f92109f7b0e347de51f382da47ba8f8c0f523e147760ae91f2a2b711048ee50638466418a7cdc1d31f351c361a4870c907f18a441f4d3381d234ca830c24f20c120de35188369053054441448278d46209a161c2490585206e31a881a8f1b03ac17a915b0f19243e87f890ea393022c8e4516581ea4592892c3bb22494236358908c9fbf10d47ef4493886e124a416c5f11059168e21a85a29d5700f4755522b8af6398c7715229875e39a2811c2fb20451c563548714a44f0e4437d47a7873605f43d3835ca44b135473252238d6a1c5a79ec2551e79487608080baa14310b42c380b51d0e117413b83eb2142081a90dc4370932106a90cc441243113962728692a42b13d40888138a42307647ba520f808a055439d520d9cee085a103c2390b0e07e4103520984de0b547dd52078c6e19ac2f984b6a40b191425a5203821e05640cd8122a3a309148e0c15b0e75455630d866aa25b056c35f8532a20f00dc3db873b00160f9285bc0ff1d5142d607c8fd2a12f04147d44da78202369a741c2571d05425604d80990c11381e0808e06a11700b410b50878c6e114483bc6190c113d5e0af8f568e2b1c8438a50678c3211447d29055858203e472e504d82ca07aa68cd1d50222346281fcf6b0eca031c006813485c301ec84342d985c217f416c4fbd9cd23de62fa86fc9c2f385c23d4f1181fa3aa60468e869cdf1a548804e178c4a3a1c23e4e138c6616ba708c6330cd5383e20085b711553836086904c9bdf054482a4da788ea02da3cdc33f0f3604d26c3c11d0d2532d60428cb48037006c6d34d5b8c3a39ba369c2b50da5006e00d8d3580fa44b265ac0e901491fb614786088f7f07e410d43e788ee02d2094c4430105045e21c8082817f02248ec4063a3ce1a4a00dc12b022e042c0118021003634d401980bf1c2e018c0948e1308660f9c08c8d870fda369c0af87bf1c22041490780831c1a10dc707804923ca462422e8197240d30760d891d88f7f369c3f683e70232361c05f8e170252384c21980631a6a00cc08b810b183630743df8197196a4744680804310a51efe1f38da702be1fb405f8e170252384c21980631a6a045c08580230042006c8c481230092010c002800b0ebe383c68087490f7e03dc04184351c1a481490883e48fdb039c1f3802100361fb4041815f1b4d1fb603f80e707ce05140f58da687cf02fc70b81291c2610cc0318d35022e042c0158d5b008a0f9c8c487ed09e613d470a8e0f1d5210dc70880f101da369c65a8d011ae712ac0e38cf88fdb048c6b987588edf048c3f6853087cf356c02280bf1c2e04a4709843300c634d4019811702160f9c70784f51b4e37bc706876f01ce3ef26f7c1291c2602fc70b8433220e34d23b7cd3500461dbc7088def1c0f11d405a476f817e385c0948e1300c634d43b7807f1c0d1dbe21981171e210f9e6ad83e7086e384470a8f790ede369a7bcc1291c2634d402280bf1c2e10cc0318033022e1cf43af90a69e23369c70a804500661dbc39687651052)) (q (ReplayFast.packedGroup 6 0x1e949e48a8d06ea216c426825f0dd64f5c52c93c716921c7c5a38fe50c223e6433a867916760d6496493cf16822bfc5948629089e17aa9e3d3c9151a0e6c9e353d7a7922a341ba885b0f4a21341cb93590cf219fc7f2930d168e1c7c5a453d58ffa216c3ff8f2927a70e6c20953d18afa09bc77690daa79f4f245468399224a277a9e6c253042d4f2e1388370a183477c0594f178c5e3c5c40387ad0ce643029e4d3c91651114e229938aa793263c2a98551168e43f457153c79dee1c1c3828f1f15fe18bc3528b4114b23be458c53479cb21fd426a93471d9d4f1613d8b649d7f18a475f53c3811a00ba9e0d17b168d4efe2a9898ea6af4d5c49c8385152d4ef601e803b062d4eee1fc87dc9c1f08641fc83608e5318a470740578eba1ca402b8122a6b711449ad53b98ac64ede1da871a9e1718d478553b58b6e20fa9d9c4d50302151a9d8c6830a8d166e35084010c52166a403cfe5100e3c5a9d7c09f25c94eb64218f989e371a8478d53ab8876105a811c61b20454ea6392866ca74f0dfc4a653a58c0e11ea977c0f9058a4bba7e8cfd1237d4e8e2da83f925a14e8683a851c904f16dc413539f86e63e627f0c37907363f822cdc5b70b353b0610c8ec0a73b18b4411539b845a0b6a80cc69d06f20e6c80c8f989c6318cc7185399877e0cba526d07514994e5e1cf90288bc71a944bc44138e0e1c142f18412a72b0984958539384ce0e2c1b453918bae19ba92dd25b09f93c961cd8f24a71f195c3044ec185ca3b029c6c2db0c360bec11286690cda11142eb538b8c323c127adcff906ea0ba47ad50bf8e7a1e6419d47018c5a1c020dad0bf03694e26258938788721062900c44524014e1639186f89e071c7c9744e7f8d5e1b8a545c3bb261d2a0639092e892671a74380451d951624cc54044dd82961aec2b0864501b60edc73f81e71e064e141148225270e137428e809908160b7c4128330a70f05b40418439088612ca9c2c3b71dcd3c0e06d8645020a040c781419389ae064a499c54d126500a6012802903294e0e25884b501b615aa9c0c66b0cde185c392537f874224e2062c08501894df614c90b6a6f710fc01f804b01f23cf29bcc38f20e54dde30c93758e4a19a2691cca1034a348a9b9c451098e11ea9b8c64f23bd3a6e1368e9aa6df131c31b8f0a9feb09b47fa50c99ab60fd486452978c2e43bc7b78f771ab60fd4865865f041e136c94b536d89e213641fb536b821a46229b4c44b101d48f61d3923ca5db1ba49764f058de23c129b3c6ed0d254a0e1c09282a4c309c4930528986f24a2260ec0891839475e07591d6a6cb17fc91a52e78c2a4b9a971c61925c54b1e30092c6a2071c7c881509b808e426a9b1c5c71eed20364068fcc94932934530840114914d8669681a519594d7e07081e4a6bb110c26850d784c2435a968c6b125a14d6e26384b089f7012402284fa9a8304346a0535984c20d629abc37706f226929aac2fb22a94d4e1eb83f6a277186c31c913aa6a318dc25a52e78c664b9a876c66b08f616d48764fe39eee0fd42da8fe309d1406e31b901aa69f39c44c547eb82aa1faa9a5c4e909d60fcc9a5534d887e13ba9a5c12d0105489e3119226a47b3f04736923c85b7098c31c82fb05b54d26794885d0f4a1ff426a8ec9268f17842a353458c5a3b2299fc62f267d4d0e13182dca6830a1c14b8608a67f18b4524533d84ce0c1299dc17d13a54ce631b92eaa66f013402581dea66b080c142525ba4b61f9a999c44509a14cc684a8194a65f3aac19952bd8d724af263fc3a50c5e098463f532da12a0632781cf032657181c16f5329817a0b8a958c44f25611c6635a87170e3219042b453278d6a3dca992c0db03cd4c8e35c8e129dc33b8442b53218bfa0a9a73bc6151ced4c7e30d82a4a63b184473747358c360a9a2bdc57b0e69448e1209122a63715f47558312a6334c0c98c892e8f3f0e6c3cf531986f2264298bce411c8a1afc7175315a43a49cc33653138d661a4a86ec61721b94c46735868110451c6e31a871aa61f18d472a524782ba491a986c39f20894c2e313922aa60f02e492882731de54bfe97f9306a613185c37e5307943a0e144814e7f876e39fa982c0db05b14c0e1c28377151d4c0607e8f4aa5ff0e0c1c08990a5fb18dc263866aa5f73b8c58b5065a0ca2d1297cc6b91eb94b0e26392c325c94bde123822e8bcf0e1449745df8bce177a97ac39f145d3c1631c8f04a5e718441c18fe0a47f18e491f52f187360e5c52e52ef84920c12976c57b089e1cd2975d0671f3d488e1dd9222a5d31ad41dd8f72a4ab131c92a52e78b8e19aa972c619098e4a1a971c4c708a211fa970c3bb1ca94b7e1dd85631ca94b760ef871103c14a4684a9290a5b7068c64e52d9838607ba96bc12f09f14b561bb837512054b4e0b681f2a5a318ec2d743bd8d66190c1de52cf90761b021dec563077a1c6a966c39713694a3e3088fe505d20974947884aa597113c40752c98b8e41d27b3c6bb1ecd2bae2db8aeaa58f1a241d68ef303163db40c48ed0a58b1aec7da52c3a39212d2941c25d05d24a0a960d1df0171290650282e914814afe7408680a57b18f42d746818bce1a041ac52bb8b6a4ada95cc18102ea262295bc6af06921b8a95ac61d08fd4ace35585aea56318c440752af84060a022d9c04f00a216ca956c6070549) (ReplayFast.packedGroup 6 0x1dee2fb85ef0b6a19ac8a2857f0b061dec124822f05fe4ef4041477ba7ea1a2419785bd0a751ce62bf85810a1a10622dec10322c10f2634485b5079e04a429f86e2867315fc2c182c327ea4514344857d27be418418a8113248e47745948fb2850316e42be8b3f0afa0a02094c5b502522332140c559133104a61e7857d02522d3c2da82810e4a3202140c57d02522d3c2bf85b5079e2afc9fa8b4d0b7e16f42dc868902c6201c19c8f4105fe0c0c51083831dba3d8414043398bee17bc22187250ccd0a062bf857d169a297c3158abf05ca1a5446288c114420c143088fe504ba039c1e4884b06721e243c5873905020adc3bd8208900f15f434a868906020bf41248a2114be0cbc1ca880682530f3c2dc86890afe182c46c82e511a22d5446188d306260dcc8df884f0e6604a4124832f072a0f32094c57f11a22d542da83cf119623642dc914527ea230c2fb85ef0e4a199c18b8c37020e057409448c38afe15f49ef88d311861c9462348d18b6e0f3c46c93f50b7215fc39288d315da27a4468815f17dd2bb62da85ef0bee199c2db857f119615f42c092c702962a545918379188e4f7c602858718ca10f41fb8eb9098e31b42008b0891a306ac7958bee9197232c2db88d095d72bac57640ad9da217bc2c082ab015a39ca5a8c27b16e523662da88cd8bde17dc9ba48c7944a16dc51143cf869216d42f785f726ea0d242dc88d9079e15fc46988cd0b6a17bc2fb866716a2231c6234b51820e1a449ef830d180a161c632803f087a3cf427548c78afa15fc461c38526510f3e2da85ef0bee2364333834904aa0b942dc857d0afe160c5a68abf169e1a544618c6d0b323054117913b14423f94427873307060cdc1e748c38afa231c461810704aa1a24346857f086e3d0479e915120b523661a4872491af15f41c28998879315f446182e505fe0c0c52f8a211fca0e0c427873307920e5c1ce8a93258e2792469cac30b6e2b12466c8cd0b6e234a46acf891f3116e62da857d16a215fc5ab85b716b22b1c2dd85b911ae236c2fb85ef06924adc0e693f70cd6454c84b831711b223545eb8bd91742055c19f87990e7a0bb40778a27053a2d928a9c5f70bde16d43358311212e454a9fbc5b511b6235c2be8b510afe2d5c2db8b59158e073495b834927be0c5c8889152a7eb1a242bf858306620b0c66d51538afa2d44752c4e70a77454c5e941cda56e0d24344857d0afe160c18a831302d24fd41279061042e0bec7528303045e044c041832f0a7647740e69246a7eb17dc2f7866b212e4f829f9c6890c0217bc15293f105f60c0419983bf27ca05140eb8fb2a7e318042f782a505f60c0476e53ef968a152c59953ed81ea020a9f5c24d1db94fa634486910d1a07040dd8fb6a75715fc2c093aaa7cf153459741cd839a3eca9f2c6890afe160c117832f16520efa752c6890c0217bc2bf85831d494f8e34482c9058a0cba9f0cbdb17b20f1c5eb53df8afa160c14993dd849e085a9edd3cf27b33b740f793d78bee18041db9143037e0b7a9e7c689065e0ccc0af81c10bee18041df918d05b94f2619382de9d4b3a9466d53c783d60cbc0e08332a7831a448c9c43f09d53f6608c91928b3b1a7c34b85b71fb21672797c5f70c023cbc76e53bf9736315415a8c12899317dc300822505b9102e2fb85ff00fe13240a6840b09694d9e2bf8583045e1a242fb85ff0afa248c2eb807b088a10ec8e684b512de4d9c0618b2911e54d9e5c6866117394d262228a58a653268c4cc85b7133d4bb62fa85fd0cd13eb631c8faca57f360c0cf8cb09f033e0469851c7820649fa79fc4431e7d3e060d28cb09c0b18448df401d803a4b1c82843bd805a08ac20b401d80e61bc41de801d0d7640747598bee803b052c1d68e05206e007403a8ec7082e3e0435d86391f5a074c8e343bda57e0eb470283bd029642f439252bf9c0a4ace1c692709c0b0eb47028ec504963b748284f8180e20eb4762814b24ae3d2c03880191f0203840ef527b8ba617540414f198c6e014402584511e313ade34f8eb6a45718b4499463b8c761ac42d9512b8c6e17cc24a8666a02337ac2cc8dda9e4f17249594f1784ba3c9a236c39f1e2d118e2368463101d35c627a8d709fef02d405d861b23bd3e062b081e2822f014408b4f2d88a211d41eb84b49db70dec7fb4ebf84324ca25a4c37d04be0e945a3c62f0f392d0635293489677189c12f861324552ca619781cd06652c6610c8817131d2ae626a927a906f3b8c40a8836951b10dc20c4a1b8e3e20aa4c7c6a71d7d17ae2f58b288d6f08ac1b045eb8bd64efc9848b468bd717ac58c898f16821adc2bf93bf168e135c9b3498fa7922a344c78ab916762d249df8b470c4e1a8c1c88a1b04be1e9a06bc45901ae12ea2f5cb3b169217ac3fe93c9151a2ae44c785e987361a9426a837702fa151c9a485e8980309848088f811cbd2cee9df90dd168d0d5e26a86eb105e0d5c9764aff8dd61bd44258843257e4e52571c5790c163b6c7cc4a598afe15f42eb49df87361e763ce89df0cf230024efcec90ce61e72426cf2d045d17ae55c85eb2782263c9e48a8d15720de42f5884d1f322cec2ad8e7115c517ae50d85eb14361e949e48a8d06ea216c57f8a59072e4d6494d867f261a2d2497489df02ea263a57fc7a527922a344158b4907363fe4895898e8bd7)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4140834d068a1dd410b830b054e408c1878347025215fc46d8a9714ca201c1cb80d106ee229490c880c914b2eb462a831d077e2efc0d58e0c901b160c2be80ad068a1dd410b830b0bde1804153834711b6201c1878691019d0346348857f01a231123bac0ad05020d341a281290bfe15f42f7857f0eea203418688a50bae4d24220847f1196289c54b8aef06ea2dbc61e8467187d232e2ff85ef08fe232c5fc8b6f187a30fc2338a0504f60ce460d48cb86f20e0c4fb48a596fe300c622827f144e0de44fb480d8eea0a047c247c38882175a3bac0ad069a0d1434886010afa17bc2bf82a9061a1f0c30085ef054a0bec14082a9015a0c349f882770252300c6098bf3175a418c0fc87750eca1cfc10d880d063a4efc62a839d072e26fc8b58bec901b1a2419a8bbf077e06ac8c7434d869202b217bc80d0b150a0605681290d120a041d592711eda0c3417b8f4b015a04a4348857d0afe2fb412c834d0f8726642eb434d869a42e217bc5f70afa17bc2bf807b05fe3eb407b80fb17da19b436b91e2850302b4094857d0afe0a0413b82f700f61f0c44bc34923c51f0e2fb85ef17da471c082866a85ef09dc300927f05ee0d141858edd08163a14779868906c61b0a205cb6517ae09ec5e942f78c020da47428b6517b609f45eb428185ee0dcc14042f7881602b430085ef05ee24343e182a685ef04a45f686010bde243417b82a6881702b430085ef05020dcc1c28a2705520a9c18787c31742068c5b24281815a18042be85ef0b060a043e1840b04a2085c18582a68f8705ac344860104aa3cac76e83ad1de61b0e0db8334881718042f782a5112e4b1c0f7428197b60e2c0568337025215f42bf8a211446289c1a4860b0d32289434f8fd10d8502b630085ef015a0a0420583130f86232c1528393277a4b1c5ec8bd7078a22945ef890d13560d8c5e18177142d232e140840b0f8602b4189803911a22f0c465827707264b1c8208bd705d243fc4da817714ad266622080ce91a345148998316919702b4140840b062604a430088d1072647241b8904113da232c5eb8b87064e0ac45ea48d1815a451418b88d11672262446cc5591659234601c88d1134a1544095919515dd234601c85530a9e257c0959194914b4f145e947c3850204a44688cdb114a27243e19142914b23443448331129a02b418b88a505020c4c8a2812911960e4c53793f302ea44cc5e148d1929a02b418b82810816451430085ef11b227245e98bd711a22f0c89982a516ca09ec4ff48d9914a4514056831702263b444a68ac708160c4c30085ef1dea0e4c15280af0ab62a72469c24d045d23460bb8ab291971a242bf85830662336c1d5822f0f8709345f645bd888e29622ddc2491db916e6211918888170a0409483c997da0bde3308bee850315fc2c1828127ea040c0af82f7049208bc17d83c9072641041e7c1b703d50f2605683128673198462342f785024fd40af86890b7a0cba140c2810d120bdc198815f03de3e340fa92c700f601e42dd42f7864e07bc69a914285031a24197833302e307040f7413d80f601e452c4109847a09045fa40ad815a00f48a281290d1215f42c18109062a04f417293f5049e05740898217100e3b4417d83031dba0cbc19c814b077e405c8268093081605c4140894d0aa62aca140cbed17b60e149b3417194ca27ac7c38b0a827b04240568203228a04a4300857d0b0623349e6825323060dbc09e93db27c104f62be8abf158e29bc2c587c310924e9c7cc4109815a17dc2be85ef0b064f7c08493cd26e904269ef80ad025208441c593db17da084418886910afe2964068d219019f111c27640ad807a1a242be857f0b060bdc37186e10baa4f3433080ad019e0c441c5829d01a24f3c0f793d7045d034609491450afa05c40a0813d1da2034404983ce81a317dc2ff8601013a4f949e482dc819f04b418a40ad8d120bdc37086e30cc215f42c193cd0baa174c140803d228a15fc93d80cf0662336c8a1822f05a6034418a812b0159034614e81ef0211033e34482f70dc600f48a2927b0dc219842be8583279a17542e9828107920c441c5829d0b723b442dd8109019e034476e93988b7745149e783271e5d16e6094857d023205140f783cf879e305c4cc8a93228e27921e7c1ef1f2626921e4c03d062a044c05642f7850245142fb85ef05ee19ac9fa81630a7e201a17bc03d228a1a242fb857d0bde160c2e985d5279a1b548a6866d01063e9c9fa4281867a0bdc140433d8d121b8c32f86e0850304a45f681cd8cbe2fba094c57f0b720f3c09482810792232c0e693ee85ef00f422191450d1204140b68083048e4f1a0e6c6bd0b6a1a2437186df0cca0bdc01e8443228a16ec19e8277039a0c4414e909717b22f5c5d08b6502ae03bc19f8795034a3ee219ec6890afa160c19e42f788861a242be857f0b062b0c2dd82f7067b085c755807911a10bde01e91450afe160c13b821105ee336c8a1822f055a430c5ec8bd7067a3dc417842f78886058c7ab808317b22f5c07382f70679234603e832f06661ce48b0914891971a242da83cf02521b8c1e48281062e425c75248c597ea161c61048c388ea0fda3bdc69109dd0f2614081290d1216d41e786e3228a17dc2f7866b27ea058c1e488070ef6139c18b48c187064a3a403c57d0b0600f41278f47042d) (ReplayFast.packedGroup 6 0x30841628b8f036603140658b73090e12248308c5b17f64eac11f8c6285e7092c76e82ad0636312c2be858304762fec10b830b04ee30f41e182f289930c6c6258321176a092c76e85f70c0226d48c78c2105be06bc11d824318c22f845e48bfb18c603dc7cd803d18b63a748348c5e803317dc30087670032092c190831b136a3b745da8c4b0473463c4f482df035e31845f08bc901ee48ba10fc2590db64d220a4c57d0afe31742178f7b18be1b6c8f140199816171400c8c6080c3072c7e94019863a312c3c086910d1a15f42bf8581003201840ac8be118be05240e191b118b6008c10f8c630db6111c8f1421f8da616645c7822101ee426200cc31d18961e04019857d0b06201c11c801918c613244d5821f03f22fec01e8251042e0c2c7f78c3d118e2e3c07580e9112d231e026857f0b023f645e483510a3a166462d84ab0a32107210fd0b1043e086c5c78599055a076407184ab18b50066403831d1896058402680470f0209644638bfb03f242c410d8b8f055a0abc0ec80dd1842006404591eb16e6107c46a8736918f09642be8583007a0d240419349083e317439b80f101e6225e5b99061184108e611a82391842231c631480782c2013403d8897046608d45fd88071841225e073807b008e15f42bf87370992225c63145c59816011c3c0876700661a24346857f176a0544086918f027213cc4ed8c21046a27a44f2807b01ce234482d8737171e316c15883fb0b8927a60a8810d027213cc344868d0afe01fc0b7905b18be41a462d48d18d121a342bf807b01ce03ec82d88d10e6d27960d581f317c1276e0d5831f17c126d612a831b1dba0c841628c4b176a2e3c0d9918e9357011c11c87369333011c0228c0b06422ed246bc21911ae040c19b8689278d235e19b917091ab03c40748c5d171e012c74148d198ba108c62d44c9883e132421388cd8e72316a465d3df0629231e3308c64918b022c89048a78f6a3b8a452c5f70c024f249f5480d849a4d2219cc339009e17dc30083b11e860ce23e1cbaf035a2e1a3d8c03b0b0616040498115005d19ee95c89db11e518ae89980691d51162e2c58c668aef15dc5f1458b98ee1664606457797aa16645f644c9885a10cc62f43398316495a17bc53b17d9062e0c4818b1da10afe0ea836e84ff071474240cf8dae09643448bb105ed02b605680cf0e4604a2068c4470699033e13f80cf05522fb406880cf05520ce42bb8bef015a451432f917b0afa160c9e685ff0bde2f945eb858b143e102c17480bb2392297418b847b099204b415f458b8d1215cc5f38be9088e296403e824d0a8614241994577815a45ec2be8583279a15fc3ba867b22ad0f2612c9348869b095c52c4339819e09fc15483c884ff09fc19c8665019e0aa45f74339815a45ec13f80cf05520d345f2857f0afa4ca42ff85ef0ae62f9c2bb855709020ce22bbc5ff0bde49cc85b847b1786066c2738ba0869b15f42bf9064867315f42bf8aeb15d10a062be858327b909fe2bf80ad04fe0a048bd88c7019e03442be932905520e045b28bdb08160c440d28ba0850317bc05680cf0bee16d4335827f0dfa45ec2be857f265202ec754847505020aa67a581f502be07bc03e914285032f0c29d819b06222e8213fc57d167e15fc9f39328819f0344056917b0bee15f42f7857f0b0601ec03c82170bae033c13f866b0202133c082828108162882140c57d0b0201ec1fb858322f601e410b857f118e2bac462828116ce028499442818b0e2d4213fc07b0afe15f403c8583015a45ec10b85ff0bde03fc083827f0502446c57582a90b0e11945ff42a996e611a462e42818bfe15f42f7858109020fda13fc57f0afa01e408382ff1dba03e407f810305ca160c056917b042e15dc5a68a2114be09743158b5b17a62d945c38bd504fe0ad41e693650f62118c57440cf80f615fc2be80790bae033c03d857f0afa01e42eb85f70bde19ac0828bec84f32f5c13c8bda825317bc37c40d1957a44fc4a640cf82062fb2056c0ad069215f42bf80ad019e096434885d70eea111c27440cf819e2b1c06880cf015a0cdc094857d0afe2afc5618349158a3f3441d883510221cbc2c58f9904060dcc18c40d1815a0c340948c45019e02b430085ef061e2b1c60180d116fe0aa413f89fe81a3229c300913306de4e9c53740cf869a1c9406781291919033e1a680cf01a202b4348857d0afe09642eb8775088e0a0433084ed11b644cc186860106de4d5c623428184b24d2440640cf81a202b409480cf069215f42bf87c304b2175c9a4830d00de0a0419c880d8bee17bc9d447c3861a31141c2888905031804899836f26ad033e06880ad0bee15f42c080cf069a1dd4140880d07ee1f0c12a9376901b17dc2f7843d0cd60a641f992728f8702b4067834d0eea0a041b980d100720cdc34485f70d2215f42c083f709d64ddc0b782e501fe3cf47a088d5072a3db23bac57d0afe09643e142f78bee17bc33586d70cd9033e0568349019e0a0406880ad119a03fc14c937d24fe41041c9428181a202b42fb857d0bde160c1a4831920c24dd2067c0ad019e1b6c8b340cf815a096406740d1815a15fc1a683450eea0c3c0689219019d034606880ad05020d343ba830b04060cdc094857f188a0de446b851d05ee2a52067c6910afa15fc06785d681a317bc30085830afa)) (q (ReplayFast.packedGroup 6 0x139c5f38573085e27dc22e874d096a2f8c24484c10faa3dac05f817715e91d3607680bd0bee17fc2bf85a31d72121c25b84c10a321f543e1874c93ef230c5f280bd0bee17fc2be858107ee01ec21a80bb096a2f8c8bd89f694472f0c0cf8b6492af00644ab8a22944b01ac0fa4a239442420451149f7891227da511c5ff0afa17bc2c083f7090204147d4869109d617bc2ff857d0b020fdc1e18480944300fc348857d0b0201fc03e806b00ee05b49a583f6940b15342644957817a00642fb85ff0afa15fc2c080fd1186255c2d184351d7212dc1fb8561229628840f64957827e006407e8fa912ad27fe5028af50aa62c024abc5ff118617dc05e84b512ae03f44ff81f5144300fc348807d00d64d2a502c5590a9a2be24ffc0fd017645ec4fbc9f7159e154c56449f78aa2156c57c49e59f5244d24abc95711862f340cd916f174d255e2bf84870b4603f42448bcb033645cc5d248c38afa160421e88c2827f02f400c85f70bfe15fc09f895713ca27dc0468e07096e168c4f5868913ee276c348857f003217dc2ff80bd011a381c25b85a30a4a3c448bd89ff227a05b434489db0d221494788917b01fa2ea463481a718824df49498c27017a17dc300857f18a20b7c1598a490aa6290a4ffc5f70bfe02f425b8af10aa62bca4fbc0190bfe1a442be85ef0b024f041fb84eb212e12024f6cba9034a2dea4f5cc73091231a24f4c15f206927964ab8be893b7013408c80a291a315f42c0843d07ee11d44684957827e0064348857d0b02255c21e83f709d611d446b81bd2185255e7908956936b1a2412b834d0cc22ec40358f2a92af04fc00c857d0b022e845f280ed12ae10fc8a591cb07ee3a8c5f18baf08ba12240a8810d13321f6426149998eba04924abc13f2269235e5d088d1834a2d9209fc0bd003200fc34485f70bfe15f42f7858109ce045409f88d712ae2f9c5f288d11da244cc9338b6507ee06a42348441086a2f6c5f684b517c60c342448bd90dc61afc56648d197ca2f9c05e85f70bfe013402888d1175e12d46168be292af17fc2be85ef0b0205940de895707ee3a24240495782ca06f480348d7827e04542738043017a17dc2ff857d0afe160463d8be918e612dc2b9842f01da168c634848911ae0fdc898844116f6321401884690352130462087d9061a474461948d7822a17fc2f7848124ce18ac0ca818f03763fba09fc4e70afa15fc2c0843d07ee11d409f85a311ae0f0c5f448d788ba010c46a895717ce2d945f184f30062021407481a9084a2f6c188830d17a62f6411e815b0e76019c3a387f311ad255e02188d517ce2d945f1808501d206a45ed812d11aa0c345ec815b084a00c48dd8311175e2f4c27a823d20e21cec3f8874711af14c48da86bf17ae198c5f648d582ca06f479d413f8afa160421e813e91a31a24348804d00a2148245cc8b91176152c46448cd809640523c6c2b30f19231e0b491ee912f044c76847b18696225c3d848c58afa15fc4ab48978a9a154457248078bd6152c2a689a08f630d2c4c8854912b900665f08c6100322e8c01d81651e4207bc0fa81c7039201ec03c806901fa040c797918a8f23071c0f74555930e15544a946c38aae156456d44c9961a25c42ac8b12878705947a842f380961ec211cc57f0b022a320e5c1bf231900665f0801916e600f607e82a88033072c01e819717922f8400c81bb03dd006600c81cb007a08e40cb8bc917c245e434493d922be402211ccbe102060aa20e5c019185e0484120823d1842232c5fd403d8472317400c8c2f02ae00f45da810d0246072c07993f51841072e086804518ba00646178157006615fc2c087590ebe1d9439e841f0846316c8de8418807b0064090803d062d028e2c1858100724f0a01ec23918ba132401983c3003230bc0ab81cb171e010c39b874505e61d7c02681210bee15f42f785830b0200f4465812302160034087802f179202345b980a304ee4f3433541cb85e61d7c0268019185e055c0e58bfb007a3f648db8bc883970bcc3af81cb184208e462e84c90786013400c8c2f02ae00cc91881231792001c0098fd90e6e00e43bb8b7304f608120e5c019185e48c45e481cb27c642d2264c019185e039c07980ed01e230845c78b7317c2235c04581bf18160b1406e42f3847231743bc84c901e603b41798c21171e302c2e2c249058a3b72264c23918ba0f0c00c8c2f02ae00cc2fb85ef0e7a0124023804318b6302c5c784c9010210ec76e82c50cd51326019823918ba0f0c00c8c2f02ae1cf40218b8f0092316c2bf8581082e12ac63043c3883e10bc21188cd18bd08e65f08149820a0aa200ccbe11ea60062038c2c9239900665f08f4b0786308411c8c0b00e200643bb82f30e8a1a2407e80f716e62e3c26480850146065c5e486c303dd01c6090814900e201a407e80f727d207ba0a4c16b0472302c1e18c21046a00643bb82f3008e0524019929303d62f240e081c5176a2e3c0a8900f23ad13262be858304ee09ec5ca8bfa87873d345f042f398ba15f42c180f301da03c46108b8f16e641844628bfb04ee418a11cc14918ba092c76e823901e603b461082c5171d052620f814884730bcc1908bb502a2092c76e831b1896266401985f70c021cf43b589b504710bce1258edd055a0c6c6258321176a15f42c184c90eda1dac3c8875305e6) (ReplayFast.packedGroup 6 0x139c3a58481173a012c67c808b037e06e483544c1807e1a248bf80ad079f04fc370816b019e0d3603481f4827f17dc2f7834d0cd902b62fb85ef0ccd01f600c813f00fa02b400c82358bfe15f42f78581029208d40b2917f07ee45b424042358d2213ac2ff85ef0afa160421f83f720f2120210dc1511a8102b62bf84870b461a24348857d0b022f8c2448be517d210f446183f716ca117401880e9196a1d1c3ae87ef015a139c5f3842504362ebc29084f5241e05544bb82310a6216fc35e8a5917d9086e3c18b6501d200c402180bd0a5e2fb433188a517ae2f54158823504361cec0fc8bd9061e2f4a056c6890bee1a445d084eb1bde2ebc0b185092396150c5e18df10ace15a40ab81db17b21b6438b407d827e006403e83cf17c613042be8581086a0fdc22e857f0b46014405e85f70bfe1a445f284b722962f9c21780ad09d644cc2b9874d178513062be858109822f8a1e7c0190afa16041e7843d020a230c1fb845d09862dd43eb8d56898715f42c084c1887a0fdc2bf84c70b450f3e00c84c30afa160426080ad8bfe17bc240407d827e02f400c803f0d1217dc2ff857d0bde15fc1fc80ad0da601f41e784b518ee162c273896912ce21c42db896b0dc619ac8bf88248b1701f41e785ff07f217dc05e84b50c0215fc5d3874f189e1d5c3bf858b181a0b8c15a8a468eff0c845dc81b31c191d5e6278ba7006631dc21380bd008630c412281570eaa308c8be82b3078a3f1a3aac8cb062d1d3e2ff85f7017a12d42bf85830e860b0c2c589688e8717dc2f7866a879f1a442be8581087a04141fb845d079e355c0d5874325a613aa3a1c165079e15f42c0843d07ee11746ab81ab1e750f3e4618105008602f45bf84270e9e2dac07582430e861d540af83ce8eab230c5b0875516be05449b5475591862d8421e83f90bee17fc2738b79229e13d44b088d509751d0e075843d118600fc5b1875516c206b48ea87510eba1da43a1475596c6022412180eb084e041402180bd009a3d5c0af8fb30216044c5af918902ae2db474b825116d22d9c15881f9019242743c287548e9f230c5bf843d017a00fc3a78b6301121d5c3bf805b018e1d443ae87690e862d840268fb3104a044c5b6815716bd1dfe4618105007e1dfc15685bb16d2166415a8b7122c62d8c3ab80bd0d121a44346857f16f607244478f2b02ca3eda3a7c8c30e9e06f45bd477f918602f401f8b630eae022406687510eba1da43a18b61009a3ecc085811302462d7a3abc105036206b45b8916316c101f61fc807d01d203ac3ab88c30cc62daa03ec57d0b0211041fb845d07f201f43a38751196a1d5c08288c30cc62dac3bf80cb0faf06ac4ab477f855a0ac49f58b688eaf110405e85f70bfe1d5a03ec57d0b0211041fb845d07f202f42fb85ff00fa06ac6ab877f0eaf12d45bb8a2110e2471412b824d0eae308c1588c0c8eff230c32f8b808e8737bc0888b5f23721f5a03ec3f9017a1d0c3bf807d010a1d5c3a7c10512ad01f605e83f90efe1d0c2be858108820fdc22e86890afe03243a78745014a1d5c082865f1d0a07cc03e8f550bad1f5e2738b788eaf11042fb85ff0c0212d45bb8871144224543ab91c48eff110401f89b48e87110401f82ad27d61d0c60682b1136a308a3a1c2ad27d6230c331874300622da41588b6a8e871d0c08282ad27d6010c603877f1812090439d92d3181d1dfe0828e848e87041402182b10cc61d0c7428c188e8708dc39d92d318491cee21291c08da715f42c08be5087a230c1fb8b6508ba00c404280e9014a1d1c3a18f6b01920ab436993eb17aa0ac43318bd68da71d740218bed084e14bc5f384e7174237bc5d786d317b2055c122873a8da70c845ea82b5063a2f7a297c4270f06010c348852723a213ac5ec830f17a608fc9078baf063a0c845ef86d317a913068bf83f6815b0fe4211813f003202b429784c08e971a442be858123260fda297c5ff07f217dc05e84bd096a00642be85ef0b0214bc24083f7129e10fc2348b790ae62592297c019098728848b644c18bfe17dc05e84bd096a03b42be8581178613044ed8baf10e244cc5d09135087e0fdc22e8def0ebe1f6c26144c181da12f42ff857d0bde16042408b6507ee021423480a5087e1d2c5f387df0ae61302056c5ff07f217dc05e84bd096a14bc056854b12c502b62ff83f90bee02f425e84b512c614bc2a480890bfe0fe42fb80bd097a12d421180ed0bde15fc4b4896d22f61be437e88fd06e6130c3ea871f1ed602b449e8c1d01920ba44534757849a0b72297c5ff01120fe42fb80bd097a12d421180ed0a5e11a43bf91d90eae1f7c262477f88ba1dfc0d5857d0b020fdc03f807b12da45ec05d81eb16c91dfe2a789628a5f17fc0b983f90bee02f425e84b5084603b430084c10faa3dac05f8c1d0a5e0dcc1b789290302258a2afc0fd209914be076808909821f547b587d70e8a02948ea877f0fb21fbc3ae85ff0bee02f425e84b50abe14bc5ed8b6f176630e407e91628a5f17fc2f7852f0902253a297c1ab0a5e03f44abca2103d514be0d580bd0f862f9c9018ba1248e0c342798bd902b614ba2afc1ab0bfe15f42f7858109ce10fc1fb84810abe05fc4fb87c317be2e84091831d12ad27de07e92d292af055c5ec413f817a00642fb85ff027e255c5e18a2311862f94076819b1742))) (q (q (ReplayFast.packedGroup 6 0x9f405181ed009e01445c380eb17ae418433182f70aee22fa13ec00f022a09f2140c00f04fb0f8c3bd407181ce03b40798b8717ae01c414041f38d22144200ccbe501da03cc5c38bd7011617140f6906117aa047c5e990a100322fb20f6c0390b061604466401383e609f400980ef01d22e345eb80e7226a05940f681c7184d004e9fa81f301d2039c00985c51e962e1a009d3f507ee198c13e8235047207cc074805b00be0174073800f079e13045f38bd50aee2f8c1e984f5080e1ef43e5801323551306742866522d62e721e7d3f503e603a40738689175e0f3c5c242358d121a4411a852087ef07cc07780e901e2039c5f28b9318464fd42e28689079f09fc19a427d83e609f40788be501de4444611427d81ce3ea40f980ef17ae19945f7423f801e0f8c8ab4235886e453a0f9cb7b16ca07cc3c88b5c83e707cc5b280e701d62dac0fa816b0ea907ce5b2816782ca039c0fa4019866a095c04580390d121a442bf85810592037400c81dd242e3a4c0b4851e82b31ddc3ca833a828f3cf49fa413f87a6100a093c4270e79044e2be8583185641845f940cf81f201c2055c33d14b102a60268896803317dc2ff916501ba0774258400f803208d4007407d82221faa007c0ab00fa00643488b87001e02a43308113019e04fc27541138dae1dd2067c019015601f45c380a9001e11040678a590daa44d2067cbd917ae2e840ab85810afa11041fb804b007e17fc2f78583049a094c5ea8bd30902022c017810b024a46bc3b040a98afa1604007844107ee012c01f85ff0bde160c0548481011604ac01740a98cbe003e0898665087a03ec46180cf17a61a4420580a9174213ac468800e8153230c5b28bd701de033c2058bed0afe07cc5f18427009215f42c0843d07ee117407d8bd3047e00fc27382f317ce02a45e18bd9033e021c0b38e8d014a3a5c0aa874717aa15dc5d7878303f20874156921117d1044e3a1812717ca012c01f85830b02051c0788b65011600bc08993f5024e012c2c08583007e2f940a380f116ca022c0178113175e139c5f385730b8a03e434486910afe0954757843517c615dc29084f5162d051e0678bd30b8a2f540fc80f9024e139c5f382f317da2f94218823f006a012c01f85830b02051c5b2808b005e042c0898baf02aa426a0a3cbd5008e139c5f38bed17ca10c45e9823f006a051c39e87f102b22f642b9912c82b32fb45e98bd5006a051c0fc82551d5e10d48d68be2828f139c5f3815b17b2095475784350aee0fcc5e1857f08d2067c4ac412797da2f942188ba1024e2d940788743028e055c0ac8bd926f62f9a0a3c0cf17a617145ea81f9008e2fb411f8035007e1cdc3ad81471be22f0a0a3c5c517aa03e402585830b02024c7ec802f175e042c84d4127974217dc2f7812702ae05645ec8be726f619aa093c04b0b02160c01f808b005e042c5d08be517da033c5e9869104fa03cc5eb85c517aa07e40a382ad05920a047ec8bc30336048c3ac873f213a049c5f142818b8a1a2419a41478b8a012c2c08583007e022c01780f50d121a448b280dd028e047c8e68334828f17dc2ff857f03b2051c954427d97da033c5e9823f006a2f94218827d0e6e1d6c02585810b0600fc045802f021604945d0427d8d2201240228be3175e049e21a873909d5033e5f685f70bde033c093827d119619aa13ec12717b22fb40678be50d1217fc2be85ef0b06139c5f386e30d7e1d0c83093df16ca12045ed81a908d2256a093cbed019e09441879135009600fc2ff857d0bde160421f816f07ee4fb424040cf809600fc348857d0b0210f407d83f7019e0944041816f2695033e2bf81f317c6109c4618b65006215f45ec80cf04ee0a047558bd717aa03bc13e8bdb06222e844688157024e1d6c4d540cf97b209142bf81f317c6109c024857d0b0210f41fb845d11862d9405484e71742232c468815717ae03bc74640a98afa160421e83f708ba230c5b286910afe2f9c275843302b61afc1798bc3033e021c05487470fde14c42798be91d72127c5f1856909ea07645d740ab80fa033c5f7400f89ce15f42c083f708ba2d9401f83cf0ebe1d243bc80ab015203bc0078bd7245a4dec5ec43cf9742012c30085ef0afe37bc9198baf17b21ce40b18f911d2e15dc483421f84b23aba09fc8c3087a198c09f8b6517ae03bc2be858107ee1174273821f17422f64468815701561d1c3ae8126827f15f42c18277279a102a067c019007e1a24067813f098202b422083ce8983006434880cf027e13ac4618b9d05e62e040cf8bd0827f139c3a584c3027e230c2608957038e27b2261c5ff0bde445a260cb83034a2d72067c019019e05b47a8813e83e7126c2d1413f89ce1d2c01f85ff0bde120407e816d0b0616045ce804b011600bc0f68691037e06e408f40cf803207cc2618691098215f42c0844107ee00fc344813f0dc2033c78c88708987130c05644c1878613aa0f9c4c103e6130e0828691225d07ce260810512ae130401f857f090e168c21e8ea709ce04140f9816d0356130c93d804d00962e147068b82898713042bf84870b461a2434891f309862e720f9c16d020a1a242fb85ef0cd2149479e86df23e607cc5ce45258afe012c0278b9117362e2c2cc88b883e71a2434881f30987071c0df85248983121c01f85ff0d2217bc2c185810982) (ReplayFast.packedGroup 6 0xd7c4ea86dd10b63b8c5828f8f13c90d7e4f6835f13aa1b7442d87a50b9240e452647a586be1b7442d8b1f0e090d7e4ea86dd10b63b8c3d28851119227b453084dd06be279a4f6c85b2051275636e885b207a152c7718b5314421c1c317862d13a91b7642d87070c5e1c143528ef700ea40f4771854d13d9130e2e48ebb221616cc36f86dd088605bc2614a2382fa3b6a4f6c9ed1335288642d903893ef18bc2e48a4d10a23e3c99f49ed92d625e477c891e93cb4cfc38349d59642298c77c8b0693770e5c1bc8afe936b091c95245cb8dda18cc7784227844e172c97c49778fde1a4a4abc3b7029640da4a7c6e926d10f863f783e091ab17343334815907e20547df461f8c3e099c1c5927d042a39c48cb47cf822a074c0c6448d8d4e1004314844f09aa1f3c24640a98f621084595403b807602a2468c03b1e7d0ce601d8338831700ec0c548cd80764f4208bc03b022d232e01d934a918700ec80d48b980764a5a457c03b258922a601d92c687df00ec1f748a780763d5a452c03b1fd9225e01d8fea912b00ec7da489380763eda447c03b1f6521c601d8ed2909b00ec7b2482580762092404c03b1dc91fc601d8ed68fdf00ec77647eb80763a5a3efc03b1d3900be01d802e810700ec04147db8de20642155c03b0c360aaa3ebc6ef2625137601d84dc8f9b20ac42647cb99ea06cc6a847c982a604d23e1c6b327711efe3728ae28f7b0e8c600459b8d2e166a3dac3971eb51e0637493948d8718dc3c044278092109a292c6f11fe900661d480188157111405544218a9a1b0a13fc0f704fd08a63218228827f108409f445988b214923cec3831c0908ce11987be88a7160422940c581d203123bac4d70ee9001e02280068f231864876478188a24b0a3a3c63720cd126e37492b0814b00dc8f240118076111c12b8f64800b119c8838747014a0014008849a8eff0a5485b473f8772190c8104229877609ac114873f05c5046e19a832f0236492a3bdc55910fd1de62f685f309691dd6028804d0a6e1ab429047578ae6377a3aac44107ea175a3a7d36f1f3e131c30c84510c6e16042bf800f242e0f8c25a92e3223646143a6c2fb239114f601d936f1f3e095c263863708a23e9425892eb01f210ec74986910d12296429e8fa70a3d1d2e9b78f9f04ae131c30c863708a24b9423d80ff07c6003c7658f0506091d2625784a70c111d0e0b091a71df91cfe94686b503b20cd239dc62d09aa113c39cc4f70ae61232071cfaf01c6037c26880950c7241da39bc03b240114be35d901c884f109c29744038ea61f24063801108050fa61e9842107d11b4e01880e90e591afe38c856a8cbb487405a829b23bd195e20087dc8cab036c32283b11fa916fe34e86a3166116ee1dc939a8b5b009c01581948b57375c1e28dc28b4703ec82f458b88560f92297c035208504de0aa81368a4b09bc06c809c898700ec0838e831e7a1b7a260cdbd19d212246dd44ad8c2a4382161c33105860cca252c03b009a31aa24dc03708ce10a47ed44358c0e11fa206cf970b921abc39088af1f290fde69081a5193d0f6e98682e90f690f3e174839f0f6a4c32154c61705510b1672d930c85531c8c37d421d874a087213ec2671de508e63529100846b18cc793421d84c22d1a0f9c37d0f39068e7408e59074e104a03ac617270901ce13683ab215100fe7c58d2480773dfc039803b007e01d427890c509dd059e30a8594818306b46a740578d1613ba02ac7211055014e6bd87111b0101066bd8ced1a91002e027804b0c0e17ec1714007800e18640038d6b0c2a002c02a8d6d008e356402980070c2a3aac6a980411936119c44988a904f6161c6ae86571add01560238d5900a6001c30a8eab1aa6010464d8d6b086e197432a93531aba35bc6b4827b0b0e2252029c61b000d0106003861b0086472466e400b9ad2002621a9352800f010c66e80471ab235ac5de8bbb000e01ec00482cf05aa035406086088013002c0218cdd000e03ec07c807900f6011c6ac8d6b177a2eec25283bd045e16ac004400b8086337400380f901f601e40238d591ad617f40ff822f001316a43354007808e35646b58bbd008633745dd816703e612940ff8239046a16a410e84ad1cba126c33580071ace07146a74007808e35646b585ad0086337402083950012346c977827705160a2464d80071ac500267578330800f014c0058009000e001402a81a300ae202211cc0471ab2089c11acd6b008e35640b38bbd008633740f98bbb094a07fc256849b045e0924126866a843b0204206822e83e703840138025012a025c75692ab082d059e0218cdd008e35646b58bbd17760b3c16282d5094a18248d9866b20ea124a0a3c18924ad03068d9907507b5028e07d84370936469420b40718062010c8ae4039803228ec1cc8a3080330e9c1d08a28802f138c349401380262ebc07382a88027005c00980e713c9005e0b380138026039c00786890d2215f42c18071003201c45e1811103e62f0c009803901ce15f42c181ed170e03ac0448bd720c2198c5e980a3002e014411c8437028e08d2051c5830afa418400783e30cc60bdc5e181ed0f8615fc2dd82c32082077c4dd88eb02fa275200bc00f17c60f4c5f6805500ba00dc5ea857703f2005c39387cd0f02473c060821c80e3004c00783e30afa15fc2c1807117ca)) (q (ReplayFast.packedGroup 6 0xe0c49b4bad8c4a0a443044bab918e139c23e4adb95b6360a44bc89720a52ea60cb81991975272e4e5855b139615444ec4ba782d2484a164c2c91dbd0d061a08db6974b01bc035854297471be42f69222973f23a45cec8e70a92238a5cdc30d0dbd2e6614c9272972b35d467381ad1a852e4e1b88392884302a42104b6985022da25c8cee903212e3e2a588e6971b37446a581af1af92e2e2289234886b17d421a49cf834206a464e49cb939e154c4e549f586ee0e141c089f4970b17bc2ff847a970717bc2ff848295d71fc457583e08aab0d8c1c944218f6215544bf40a9884202a42ad855315a901260228048960f3a7c948403f807e2c1c96d8d1c810302048444b81834a32a25bfcbdb03422f0a5bed14b15812dee05780b11c2d2de6145829b0c112dd62f78601054d2dce08a819496e317cc8064b6f8bda4c825b6cb6d034e06a464a4b6d994606946924b6b8dde4a4220dc43908352da6270847c96cf02348f046c98c4a1202363c6c70ce61b225b1c1a5195d2d866d983c51ba92d7e40484b48fdb0ebc198429f853e1fb25aec5f325590f861f0802e8a631b54909415782ae4622024c0490a6122c645880f301de32a25adc2f708161d3a5acc4391e652d5e8c3856522c92d562fa93a4969f36bc6de83c71b8d115e259845708312c160228b4e808301045828ce1036634fa5a9c23b048236625a8c0350b0e10b48a046d38da63dac6994b4f8092011c6aa4249809e0924041421b89ea086a3e5c7cb1bad2d262fa826b04c648322d3c4290b4d29360258a4c93d3013c04148b1993e03c46d7484d99ce03a464f46d78dae03c40768c8e8daf32a40748cee8c7f360c67a81ad1aa103d602580f5010517561f98082884f335466f842719b116ce2f8860309010d061a08dcc8b3318fc2d94341878e370a16ec26f1f760b72177c34105dd14c60218cd88a1f03ac0778c8e8a1b043409c44ed87ba13ba258c5830bde483418b41278092049a219c43323010536287814c869b152c2ac8988837f18649b94007800e2faa064c4390a1a019e0b18542800f45fc64586ed0dde1c942fc8b49037e16642f8866b0baa172436b86bd18ea1a3c3018c7d185230d421780f30482056c064815f02ca001c5de8bab09da00cc75c806709622e7c3f984f50a6103266148c35048203cc37786030bf21bc41a68083238a03dc5be84b7173200c4042841b00861cb45cf8f6b0912476406481ab055a0acc1df8c528b331bbc34386030bf21bb408187250cc21b8c0b587eb104a3e5c026804b00a212dc5cf8c1118fa321c5de859909ea22c20dfcc8b02da21340df8f2b168d213637786ed0a7e1c920dfcc8b16921a1c83d86d9037e3d7c4268b46837f322c36c8c350daa321c12281ab16921a1c5a789e9037e07045e78b9918a60224197824918520f143c64b4f99161b643439159168d2d363438330969307bc0a58c8b0d0e1a3c28f9111168f1bbc2fc85f10dda1c9436a866a964744443354b218dde15aa4a7c7110e4905c6590894f02e22fa41958016964305c45f5494f82e2253a58fc489017e42ac09f4b0b8fb62a5a3d4c047008633923b0cdc1046e368a204c477016d0fa683e83e8871313d48dc908f08110d460cc91b706a21d843d48388961333ac6bc81ad1a8d2c1e0cc819d19292c1602081b1035e334a57fc92511c206044a040c19b02030467941c5838a413a57cc1551a312bce579846908ca3312579ce4f08d63322577cd050912388a002c42900092bb649d854912812bae1f6802e95d318a486f4ae3835232c256dc19b1a61206e358881a959f06043fa8e81200a397a566c57f219d130e35584c28e6f05ac082873683e7097c0f9494f8ae6379215cc7890f16253c1418d5705712b263088b48958f04548244ac58e3e489a468c04b11a101f6217807c958717e430184b4958317fc2fb84b4957f122460e90ab0809163e2c7908b22b50006022903f018e00043964ab381ee071c8d184ab24c52a5e2979246888303ec025816f0e6d0b1e0fd82c7009e11042c78eab26821fc48f44a95a7aa17a2549c69d1fe52a3679a83ca94cb19149c14a6399de367c1588dae94c319ec4df4a5f83be078c06d8566949b03e40414a49949223a499d89b89493292489c892e949305d40c0897e948f067c0d28d1e9477114431e84b483d3444c0f481e301ee020a518c04f049a020a0c9c6ad032528a601b8035006232ca513c44b244928668f591ed0329283e1688faf0c1124169e683128b270e342c9474f920a286229ec53d0e9e4ce2482c905141d0b161cf82c494431c347558f7c93ef3aac81249ed84c20e941ae49058a9a24124f3c69309d227961f1800e93bf160420e8c4c93ab04540c748518706097c4ef42f981aa0be49a14411845a10423ffd34d09d51f4e24c85668f671aec35c8eb88f4b185c31a871f0ccd1dce080828f07cf477c1f3473b808a48542128fb08dbb03dc7cd4187822206b40c3467d914a3bca2f0c1c91e55104631e83610822036c1db82e304de09ac017814525411376127831286bf06d43f487d308021cea0dac54b036a275436e885b0f4906d64f6835f0dba216c77187b31192298428e8ac11dee1c143838b050cfa1a6c58f85e109ba49c482083ab13ce0dcc0b9854707961ffc19b877303691e9638287070d4a27da1afc85b1dee) (ReplayFast.packedGroup 6 0x35324fed3712241006e11f801a93eb0d2481289ef9d563da2428c4c701c1201e57685570a9a2a623abc349204a1abc997401ba612006a2f3cc610bcd1ce630888508d57438c4c545e98c1e39ba1bec37d070f27d45d8437d86fa27f44f7838714d90df649288f906fa252a267cbf91b65133626784cd0105126e132802e86bf37a42b98de284e31d5c6f24063a5fe2aec4fd83871285006e2f486ab0842018c62f801b18d609c4378835f0aa628342368a4f04da1ce21afcc6b084225cc48186a50c220d7c39285eb0e9630fa1afc42106be434c4b2898b0c5a1a6488042718de2099c39c401b98be108458d8b2b16961a94403825b04ce09b41388273187a287452d83f507da0ba49868b3d005e21642bc860d0036126c89092e51601201e21086f10e73421c2b38dca8d57018c2f48c5f08421aac3788383070a240c4bf899312e61a94403927d09aa25940b98701889e1fdc38046ab88421bc458d8b2b15762d2c4c884d50d4a0e040d08a1d100e3fbc4ff8395089e1fdc9a2406380c631942f48dcb0ace0d7e31b86f1084206fc8438ecb07da0fcc45286c323ce279a031c5e906be152c2ac8063128237b42b585590a960e0c625890080c70d7c2ac854b12820d7c2ac854b084225c41af83830e4a17a430c85590a960d3448086a51fde018c1ca8963108a18b442c88570fa21f94355898325762052355d27d0de21aac11a863321d62c1c1fc84d308921ce21afcb1318d217a444b842106be17a43788987070206a450a8267100e159c6f28cad0ae6377c3268476989749f40ea8fee86bf0d7c2f488979bda159c3a5842086bf15344d287250bd21534210806312da0d7c1ca839f1cce43fa1afc44f0d4a13540da87fd06be151c4ce81730d56225a031c6f1037e421c40383ed07e6229403186c2900f186c0df908725ca0fb41f9828f04d231f418c45e998c617a44038a850a9a312a403c5e9100e31da589cb130a9a25ea63bcdcb0ace10842638c759b9215cc6e348078bd2318c6348377130e17a4631880718d20ddc4d28c7506ee0e6c210928918ee02c463d4c7d825604b40178c2b1fcd31ee95b9033025a42e263bc6a525ca25b41af8c671339201e634880718eb0ddc4bd48078e4a31a41bb880718e714ac6f44c69956215344a54c6398c617a2633c5c9256d318e2a58559125a15642a589890a96319c63184c907360de42ac854b108a108442a90d30e5e3e644c04c678e4a318c1bc8dcc98c715642a589408bd3318c62f8c67163617a45474c6798d631a46334c6b98d62cb2634cc6918c6317c6398b0d08420e6c42288550e5e3e648698b2498e7154c4b9855318be0e6c42288550e5e3e642108c6da1a6262a2f4cb2b0bd22d2a635c553132531861bc8c6098d3318c63245e9a7aa17a44c84c6794fa154c4974c658e4a3732631d31918bd31861bb899098bb0e1462e4c5f95522aec2a9894298bb0de449748ed91d623bc2db88ec986b193461a4c5b8be617ec3364bfd801e2d440528bfc98ab4d847548bce890b17c4242929098a30b247ba866c989f2aa42a98aba832f364c66581971a792bae0578aea989b11dc3364c4b926e311e2a5892c984302c42678c20940728342a88a02988b2b9c2a88b2c988334b465681971b0130e63198c38987f264c4b2862d1322240c98e8992900f201c4c24c3d8c32181c1398b550906133c7434c3998624e4261bc4810c9a18225bbc00f08d611945bb42b989360ae2071c0fb01c530d632c8608881304042044c339c960f1471a4a6f888e110c33544bb94de411c31b84ba9863111c221866e977710fc5dd4c218c323082617c3a11ba930b62258b3a85ff164451042fd85fa0bfc0414c2b86020c0c04149ad87360e7c4d64c298c72034c8104c279f3e1b54612c61925f9308e1cb9358984312143364c1d87c606fa60dc04d03c1305e68882af056633fa414c76910512afe2118abe8be317c4301847e880720a4201876a96174afc5858f808a1b37bc3ac87650a1930561c6819098171d2404a832c800b03c400248cd84d623324efc57f13bd130e30b84c28f9f024c3e7427586f23c9204ac09504e92df65be8c0a8a1b054428647ed8d6a1fb22c7c2530b1d172e2bf85ca94df18dc9ad43a38c724e3201cc29d0401006601c801907460e745374c03a3be300a609c39926fd04660f39265023200ba608cc0f147e15445274c0f8aae153451e4c0d8b5636da605c5ff0bee12da604cc99034a345a603cc8f034a333a0c3c089030d30164a0854b1295300e5d68e8698032d0c2a98b2697ff1914995920487af014401787ef07ae13ba5a9cb531b2e08f46d24275859e09d2515c39f073628aa5fdc29d1d1e01e410b4bf99b820f1c6e54b6196c237025fac5810afe17fc2fb938897e72fa45ef8beb215911a62348cc308ca331a234c46908d639325f0cdb301e6377a52ac5590a9a29525efcd81033e32b25e8cddf08d232b25d9cbd11766068468e4bd1976634925e7cd81033634b25e6cb85002e17c4301847a9797244c86c891a97932f2464e81a51a392f260cf819b192919f633e90ea97032e046954b73811a2dca5dfc393177b0a7418b4bb5976a34c25b1c0ed01e63412426cb631a5d143e287884c9777110c23e49fd86f60dfc94489fc977320ac1174bb5834e37325d9c1a7033635e25d8d28911ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293469340d781ae13bc013877905c202041db83910609035e01484ef004e1de465a861705c22e9465786f90cca035c972925d022a14c206bc617004e1be4330864f0cca32d43768caf035611a424380d703a6472c36b8b7d212a4cc48f0810b022a1ffc6938b81109a150c32a8431029e0ab426287d90faa1d743b48f6b024a032c09a8ccc81af16b401486170dda009c65780d717ea195499881151a4d11a62d686ed0ace47dc9b084e7022a11a40ca93311596024c4f58b9681af036c08c93250192035a3bcc4ef0c2e009c1708caf112e07540e887790c6e3e945378d950a8605a49b0477989de185c01382e1195e29cc36683910ef129ce01382e1112e07541b98173195e36549ae936109ce11a45738a73076e39ec608489789de185c376802705c232bc44b86cd050214c431b92e508a2300a298c5670a624d8244bc4ef0c2e009c1708caf1b2a225c31b8a6f0a8605bc0b483f71a4e1b3c526c3c51a45225e1708d950ace4d749b084e7061a11a45b08a9a8cab327464844ef804e32bc05c8725112d11d62b38bce84eb159c5ef40b9804e32bc39286750caa1c9430d80b9176a231c273816904ea484c2f9847a8173186c392808104ea02e47388b6726fa1b342778475187219b213ac72502e60b846ca8f81118e139c5798ffd15ce2a6c5398ae504ea2b7a3bcc56718a91b3646384e702d232a423d46558726373217ec16916b10ae693e806281732eac7c0409984c20e5c7324027950201d40138991132625cc35280990356150429f8b471206184405c856712fe195448d862f04ba250c031930d05d20ae205cc099004e15045a38991120614fc43c8993125e159c4bf8ac90a9e246c4aa82fd184d009e6698ccb0de2026401386190ace18dc61392e50d8644848a591de804f334c6658a4d013232bc36692bf2392487405d92730172159c265866f004e333c3bc46cd8d9a4c1c5e484e3115243aa669cccb149a09f2665c075195e293404c8567168e332a667c5c9270d332e1c98bb309ce06fc2104b478132159c210853f0a822d1c6134c9d993a4bc497a4cc98c720bec9274cc78d4a1a8c58b46cf8d9e2aa2662ca2f149e2a545254cc394e6154453e4a3795522a945358e79146d179642a85530e5e179260dc37f15750d6e1cd835b0e0d19567638655009e0bf2526c0992396075485e446d949e11b4506471598be1e7c1cd8b1b165628745a08a228ceb4c0c55d837f14d517967cc8b2486032c342a98b1a85570dcc1bd837720e627ea04cc715195e0264155897312fe17942a0853f00ea264c352887912860b940d5899106020bf4481806312361844986825d0c5e0ae61cf8859220219d415c45e582e60aac4b9897f09aa264c35288791286026417281ab0a8214fc61582fd1206246c986825d0c5e0e7c42c88551db2151c03a85db0bca018c15c42ab80ea0aaa180c3011856293460d4cb5a6fa03fc8778d9499673c648b442ab8a7e15041558099195e32cc0318bdf239207941d683931b952d1e78c8c2a855714fc2a08b47013232bc65980630556372a659cc2b117a22de2a988b6968f026433286d9195e2d1c9b084e708fa10825a3d37d216e0a5418946ab8726083418b4531a2f63aa217fd0451cda27b204cccaf168e026211ac6ab179d026617f8caf0a82149c36c85310132264c4a18973132225fc5b086a509aa0e5438288570a9e1f944aa84f7184a0fe44b282350802263204cc6cd195e02645e78beb0d572fa400b418b9f32262a04cccaf168e32bc6f68099128632bc36c818b00c62d842aa8dca83171b3436c8099132221e44a1899302e632bc355892f0de2062c5b08363002e0c52355c2750d5502666578099168f1c8c6f648ad8e46489a155c2ab1eb11b3e2a88a9a85571b3c155409981320bfe6578dec813332bc36680990556018c6e542ab8aaa0e4c93286f10316138400b82fe81331b3436c8caf01320aac3788315002e22b40c542ab8b5a2d1c08a8195003e02341554b4796da0a040468b67032a13bc6c38e07168d026630d838b196604541888195013202341524cb38db232bc5df93609963472401f4cafa222420c0b68fa9212e32a488c8075084132a662d8531096d328e15982b51bf532765358abd074a28da64dc7ef21e117ce2f985fb0ccd32567868f089923297455e83971521202640483e0991f44ac9a84c8d965a05f454844eda70e3ae4276405780ae0cc25d8cbb11ba9321e6a28d43078a3522553c24101d6055a296c52d0a522a9a642c7ef09d53206452837098fb4db42754b7596ea1a4a63dc2510659279e34889e698ef35fc6e981af1a99174634486e28b9f17442e7808298d707f49ee4087810e022464844b399ce0f14674445788ae12cc90344b78be617ec33544578c6e12dc90385c908ad31a62e488d298cb1abc34944af895e41523b8d2691ba5082e2fa85fd0cd5061e0c3877123a90806105820098c727842a989d2896710ec2594c3f98d62d2a61ecca3033e35e240cc20d062519763508b1c820f041c32e472d82aa30f2000d03f00021cb43a8800310312fe60808bf9243930f60ad8d448cbb19745bc8bf99fd211da5d8cd81035e353a531cb1314c615cc67882b11b41002600492e71d712c4e6d785731b611b2e3658692960f04046ca4aed9ba615cc6e84a6d9bc215cc6f34a1582a6) (ReplayFast.packedGroup 6 0xce413681470762114c9c59257210e112422a800b02e60fec1f78b1b06fe2caa1f7c6110602154c57a862d1f7e39bc2f285eb0b9a0fba141c3fb189e0a0c2a9846c83a3009c1ea8fef1896187c93e839502e607443828fa510aa3b6462f8461070a1792230cb1b16562ae4580445f89b2400222cc0a1221210821fdca1d0aa628321eac69d198e319c2f5437f89aa151c3fe885b1f7e3c7c91d8afc85570e7c78a4283879e296a06bc377152902e619b8f68814302e401380a1152229ec14190ef00ea17ac155917b13e64324544869714f6035c26288590a3a204440b85b7276a162460e8a76855743bc1b98a6b15221a945178655261a2174399917b1e2a27ca141c0a11985035e44f8f1f1f7e14742088a76814302e401384590bd602846468b2d188a43bc8bd8a1f21922cfc2bc860d01ae13145a285b706fe06fc75c86c281af097c55e83770caa297451182e90f461e243c08283275e2c0a050c0b9055611642f580d701720284877802721920e4422f845d0de613141ea839b154a2aa44fd8ab5156e05f434b85b7268e20544058aa1183a16221eac3d502fa0fec5118f291682217497d43fb93f62a5450543d5961a28345928b270aba097c30686970c4e16dc401930b0e0641b43db880b07aa0fec1f2858888bf195451b8cc50c5e098467b87a71e2a2832050c0b90c2e11642f580d70dda009c8bd85d90c720edc26286cf0736280c050817d144615445a08ad28143097c56a8b2701423b8c59d885508c2117c735800f06ba4b040cd8cbd194a0f0c64b45d98caa304431782610d9e1c0c3d38a030f0e4a0c56a44ef949e292c522817d1571131635c81f120ea1664208843b1e62105222cc0b9004e115e391902686ff2c7459684d51606113c41f8bc10a8d050634489e6817302e454780d38aa629f205cc67502822c6c05c83b71696034c1bf8abb0e4a0e6c62b8c591c720e4c79c83a305f639c491f821523ea2d721bfc22d05b62cac0be871481a70edc45e8b1b004e1abc81392b71f1e3e7432f85b50b9a42e43308b43102a034c6148b0108ae0e4c4fa40b9969619d452d83a50d4a411442a8e6b0171050661f8141076e11620a0c459028217ac06b837f0bba1764308860f0c16317c3d380e086ff0dfc2f580d7098a1a5460086271fc2317a262c695259208b492482db106a1cbc7cc86f50c221d3a0a0c459004e42f43869027256e01340a085cd21721984614839313ed11661bf90c7043a2b24307860b07ff154c070ca0d15aa39c459240b993da05f4595402781723c0c07080b912e6009c2f5852713220eec545856512ca25fc26a854f12aa0ffc22c898c87ff18a42008729115643444c542b98d6a09d6454867c81c3038478180b881c302e401382e1010232bc13a82b9076a18d489283710bea09b4139853101c229bc03381de857302e41dd82750172009c1708ba5010232bc33a912507fe0e4c277854324263f741c986350dde2a2c35a82b9098a00fc5bf8016898b2f6c28342b988860c1415c8a6f041613142f7809089df058c0b48cb103bd0ffe01380b90c3618d454586b509de3ce417d81d914de0ffc2a144ef995e009c05c827508b21ad4545861b0cea18d437782e1174a020415c8163098a150c537829917b6005c5d942b983be467415c44c583b2051444780171791116635a8fdd0a86058c1ffc16f0661024605d8e8717f211e430c809108f50d060168615041e18246ad845a84eb09d401380b9076a0b8454586b523960cc40b792a30a863aa45dd842084eb02e41dd85ad0172009c17085eb0c6a4b8489286b50682472c8fb82750d3e1a8458b43418172009c0b986350b5a00a433a82e1010232bc29392e1224a1ad40e991cb23ee0d041c9827506020ffc5958b0116861354227840109ee3f2c2a343ff8aa62bd459384011b890d0679c8275057308bc19a427586c2384c3ef83308173009c2f585270356035c05c897304ea185c4bf89431ff6264c26a892f073640f442b885510ba1f944028e6b0e663c3c15c8183030a1bf427b83f910ee21d41b98391151a240c09a825f0ece0d6433c83070d821c9c2da83ff07fa263495e896485730e6c5a08ff922f6240a13ac0b912e6264c01382e10bd632bc4c8827512861c9421082b9125e495c3a583ad1dea159c9af42b987364064422898b1ce22154481872f0f3909d605c80270bd605cc13a89731326035c4bf84d508424b94380896484eb05cc01385eb0172264434a89731326035c1708caf0a4e36544bf93471066210c36085b51eee262c7cc837312860d0427785e6817309d498482750172009c65782b884eb32bc01380b9098a1974366827505c22e940408391060a11645e484e702d20c440958117248a2022366c6170dda2e6405982991ede024433289fd13ca11ea32ec65d05c2020414c839324ae0c1223ac61705c22e9423a44c58172009c65784c50c2e1b3413a863714de150c0b48bc88d9b131430b86ed05c22e943bc847581763a1c7f4802500461b3414088c308e91de68bd84c58e4a30c42a1816909890ae63928dcd057219d232ec725257d13163928ada81af1a7432e40b9804e0b8404080d7017213141b4853184da4cf2277c02705c23aa41458368898b009c06b8caf26120d063928c5f18623f3c1a040b981ae4c2405c40d789de0e3406b446987ee)) (q (ReplayFast.packedGroup 6 0x202630d8f2107163e041888115054a18142fe933090070e2c0c847fb814a2f8a3d3c6170c6a1e9c96047d99b9e31bc6e847d58c321bc4626866d04ce2fe23dbc63518991e9e31a861917f2430433647878cda493c30c92508ef3054c0ad8d4c8e9b35140d78d768e7729bc03347298c6e182424a866c8e4f35dc67481ad1a891c5639285e995c6373204dc09b031d156e88a835f20fe17ac2ad89cd13c217a44f14703892a30d2380c7c9192517a631785e88deb301c69381b31811156e51f855b14b51b960be89c28d9f186c31a9277020245321ecc4d323be0f62353c70b0e1e2daa33fc66d0cde18cc2eb41a59a52069465345d59ef202c42ea467d8e5a28546df4675841616949a8465d8d760cca31dcd7f033e32aa20bcea1082d11b6140846c85370a6c07f8b2124ee402c5bc4623893a2fe22f3cc630a9a15644ec4491912a0dc2245c491091517966c39294857f0afc73443bd877a16622ecc5d91c49177660b8e1f1bfa0ad468245d99c4634147108b1f1b15142e28591648b9f17d47c145738ae636fa2cfc74d22c916662d488d288e715345318a3487b311cc1ec45899b6a365c5a88daa87cf04041f3457b8b9e3dda2aec64d17f1124615784908aa337fc70582b11a11142e16c82db239114066d68c9f1b4a36c46a18d751b3a00c411b872d0e7513be02182b31f8d134e14882a10c1100e623e8b55007211f43f88b7a898b273c61e44c38c46188492844c18a161402259c14b032512461598cfa8917447c680447987860594759866c88db11e4278446180d2289222cd2811d65115e391902a81af2b6406b8a7488a7155c2a68a70889b155c2a68ad0883b097c375857a88371c8c31984c288234e8c78d43ff825e0cb21fdc6b90b6a384a180c41b06010fbe373862f04ba20821edc5590a9a2cd21eac5570a9a2b721dac69521ed0ec62ac854d15610dfe30a88d48003012417288b106fe12cc64384c100010d6e1ad83c51af6067c652437f9a4e0c346dc437b9aea067c64f435b9aee067c6504357986638aa19cc02d08310c06798841c85ff18a420087d1102e124475f898e85c72d047fc42bb86ee0dec4fc42b9a04e42f429392d682f718b41bb844f02fa05ea0f3ccc1034a34ea0a2c1e703ca051494a4283837606dc88241f38d2a1b020e8c6b90b3210420bdd3d527620d6a05ec69d2089009e3579027002e40ca005c00b224a02644b289730016009c4bf844f02f6263422784d5076a1ad454580bd03a105ee1da897f09aa21e42bf86b11036264417f854f12aa4d8c4c58f9910861fd42a38173190243aa013c09912ca25cc005892f004e263478183bb1f2a17ac4c8894318c225fc2a7895502f61844305934f120505ee22784d50d2a46fc42488430fea0d5c2a3402780163c0c04c800b13220eec04c800b1286009c7ca85eb12fe1a542a7895526c6262c30589bb03e5038612090be81a744741da86b511523bd48758f6d0fdd026604c8f030015026607080d31686026400583b516362cac26a8635224a1ad472a8b0103a2113c05ec173039e151c19c8334813319d406980e11686002c5478b2b02fa2c6c35388bd0c6a0eec8928f951602026423085eb089e100431487fb0fa2205c248859f276a02f410c8b3d119a0b8a069c00b0d6a002c06983b505fe0c042a9817a83a33db413a417b8016034c1da8f6d1dea22a47ca85eb1dd6317c07086350dde2c9c57a90eb02f61fbc452884b0682205c9da8b2482f739847cc879d07fd034e06985531619034e069800b0cea03840bd9125077618d472a86a10aa62c9c57a84010c5210840e883370662433409781d90432496c79c84d307264c6c86d40d3801619d4070817b224a317c1dd86ef06021a840698283066e0cc4866812f0432154c5938af5149e1004314839724b6277c2698692850710842a981d1964e2bd4200906f0b6e16d40e8417b950217aa070c00b01c21ac42bf86ef224a1a4c26c817b247619d404c40e180161ac42bf80e121d605ee77a83b50c761ac415c40e180162a042f586750d6215fc31a86ef0356449434984d30d2a034c26c923b01c21bd47308f990c220ffa070c69510962124421884f0fca1fd474087330aa613bc58688b3116a2aa457a839718461a8494d8a8d0d020c1c184817b0ab60a0c308860b01c10a0e31882610dca203c22687270ece04d427e8e0f05050ae615c82bb0fdd0ce658c87fa85ff3fbc03142bba11a08ac0e7833485071bd44218e8110921f94425878b04c2154c15d868126b22c3457a880f0cfe122c27e41d19eee2c9204ccb1b151e2cac52d8abb160205f426a844f0131002e0e89109001507ce262891a8017002c4b9802713260744497897f0d4a250c1cd870522f6115c2f5890325aa216440b887907b6246c262898d185a255445c898b0b6e209c8c883f90d850746005897f03a2264c4b986a5128607cc48180630506210c72c9347261a05cc92b891a850726447cc879d0f62262c86985ea83e7002c0e88879004e49f47f7838b0376006a0e8c00b132207444818611125e21e44c98943073607cc56486270c5a246c4c6841112c90746005892f132225cc4c9897f128631841cd88450a9e21544aa872f028f39c40c540a1874a0bfa005c0a100160e348778458801730fc050845921fa116401383d501421bc40e880630506) (ReplayFast.packedGroup 6 0x32041c940598072000c8e4800107b61c941c686f717920c342b581d903ba302c2b34049877e1aec32e92450ada3ac402782cd1185000e297800107b6000c1c6894f0e4a1c2c8758c81009a4cdc2b480411e32272a001c3db00720e4c38f804901320f6c01c83930dee0004042855d0d9a159c23a863719664b048ef866b08a2432478990870d863cb428d800309ca32140fe826b062e01645768a630a9a11cc516839b14ad02161ed8049013200e41c986f700022f24188812d0256024c0ef93370196020417080c905ea150c042864f060a49145af8566812700041ed803907262f2409680490dee024c04c80cb8ace4b9431d83d5089a155c403852b01ad024e04082e10a863d24042c3df14dd01261ed803907261c7c2b5400d86f60d6c285863a800314bc1ed80010126074c7488c1500720e4c392870b21d5000e9a88675242e082a000c1a5071a0f6c37b86a708da00e40008ea905c22dcc2754001834a0e341ed86f70d4e11b400084e909d60c341888115025a46ec2b581ab03aa026402493310c8e41fc3278aed162600241b28b1314da1b5c576867d001a000c15985731a0d01263269330801b143c0068b53009236fc6d28ce91b3214b401a84ee80930a2419d8db11a86365c1488db4801b36a40428db8800306941c683db0dee1a9c01c81910356075404c800d022a04b417a92130a86107c99884e717560bf4188830d23960dcc32786390196321c2ab800102a636e46d28a2b148100065a986d7009228a43ec858922460002065cbab02e6155c5338a9d1cf628ca006c1d503560b8404091cb0d4e11b460380430ffe150c0a7816f1a46003433086650c9e0c1442686d7170242541568245086206542b3810b090e032c36987510eba1da4092870088db0474261400d801a348a234c9e313720e6c4e241a587b61c9424e81cf007215540d2830d08650d9687983c50ae506961ed87250c6a00e41c98365034a494475482e108d9069601c839307b61c9424e856506ca11a460384f11fbe06940548619186e11bc5c0848913fd11a601c83db0e4a1c2c24e81cf0aaa10cc0b791ef16d202a2006c4690019127601c839306ca15a484380a888671ad419843db80720f6c8e4855a87b71274280814b07b6437426443db893a14041ed80390ace188c21992be82c7058c06491ef0969188e0b180c923de484c647450187b6127431181df00723dbc28046238a5e127401c855b017648741ec4501875a0e4a0bac17702ea29a225cd0a720fa12e224ec501093a00e43d3855b87b64afa285c9c7138214ac4e24501893a13261ed8039205a0e4a24ec52f0ad50f6e2978501093a2e8c1ed449d8a020f6c7b7849c8987159c31b9330893b0e3404c81d507aa114c403839b1bad0f6e280849d0072026426180a90a9a13241ed8bab18e5140660a856b093a04b48dd830d00721fb41c944c39d5249b41ec449d893a1be42618f80893b00e41c98f8126fa4944754926d00f21f5433786330eaa3de222dc1df239218ec502852b07b510ce04c85670c460d7a213c64b271d0fde27f85428007090c02480850ef220e415987930f32109c3b28135000610cc0938d1287bf18dc2b343d98ab602621d8c6b9254a0c5a17ac4ff118d0a468d48798810b1de4144400d980e349c1fb82b3010a0904006878c81c32c142808b8d18ee10bc39680e10e9a36e2144c24105ea3dc419d409b8a121cea042c3f70482349c28786f5180e0bd43c6878f010a1da43e48c9880730e4404d894f0e4a18d430d86ef0e1600e40f781c3052218241448345a6020cc2144c61b05120c448ba82a485130d141498288868b4a7c5ae429188c20994134897680730e4404d87250e161bbc4a7849d053200e41868017068a158c04c83b107b62814295877080730e4404d87250c6a1c2c24e82910dde134c14c861b07ce45548ef838b16d6253c32a8565266e0f645de869307be116c058803903be142c3ef846c807342bc19080388cab0e4404d87250c6a186c1c5870b16d61274377894f215a2efc3a185d58082179a24ec39101361c9431a861b07161c2c5b586ef17920c4424e82a50cca139423e80a8893b0e4404d87250dde1c2c31a861b07162dac5e48693061a253c1328269068a4cdc3f74345952e0cc2150c3b118bd026e04d82a105320a441a286ef0f6e1b3a1a2c39101360e2c1a280fd260207d40b28bbe868b2fc4297839101360a641508291068a17545f880990ace02a42288bad093a0d7c2738b7a8bab2fc4394856c88f30e2c5b9434581360e2c56d9295023a2fc473a839117e20e2c04d8adb177e4a5423c80990ace19542288021175a12741a283470ba919566ca8b070ab70b841af447990062b6a04dc4790526026c7598f4d02ca0c5a04dc38b01363e0495f81e7822a079a23cc09b08f24ba40f74479a57e0e4404d8f81061a200c0ea8563013230341d841e78dde18d430d933081370e2c1c8847905f6026c0f342899e9a0c5a0f3d2bf03de3acc0e4816503cd026e790847905120bec30d839107160dcc7c0830d0f9e045404d81d5039e156c2fd8651090202a22adcb4d2661026e7908f81022a1f6c1df856b1616026c99687cb09fe156a23cc3910716202c40481c703923ce40f3861b06223d8c23c41e783ce19542a6855914722a12404c809257d202e40481ef257d))) (q (q (ReplayFast.packedGroup 6 0x38689a8349062202b4064803d010a1af400780370c0217bc152812b03da035e5c380430e7a1e6419f8bd881972f4c17b82790e9d03265f280f317ad02b6064810904762fda042c0cb17cd00f60078429085631c201dc03b05020f0c140803d007608fc0568fa90db207bc03480f702560a0c447403d807a00ee11f800f07c61a242fb85ff0d221a342be85ef0afe160c2c0808508860a0406b80e100760454179853701f21b6436a866506262dd4906806d00f200bc8d08c7923961d5a07cc0d70bd2038606b828116fe44cc3ba828101ae08fc0428b7f0202365422e89db002644cc027800f0afe16049c38bef0db21b5402c81130ff5035e007823f0502021406b831107c617bc300857d17de1b5433282a516b5035e14080d708f218aa06bc23f0d121a3411a8bef0e4608fc5f780850a6e1c842b384c70841021600783e30bfe17bc070847f010a1bf42104085810a038400783e30bfe17bc23f80d70d122e6c39180a881c3021407c80e116fd03e600783e3022a03e2070c5ef0bee035c11f80850cd6003c1f18689179a2e62042cbe9047e14dc46b80e1047e1a242fb857d0b06021404681d303aa2df42b387170db20c54085cbfb062d03e65c29130810b038411f86890afa021405686d9062e0a744f740e197d208fc29b80ad0e4215aa056c0ad01af08fc00783e30bde1b5437c8b850841034e12983128197056c5ec40c982123062042cbdb178606645d0403b97b62d940ce8bc2804b00040018085004a00ec06481db1ddd00ee0e7803b21f100960008085220618d43778003009a45dc26280c90ac602645d990db0d6a005c065861b23be1fbc7f3820d24860db4190802481972fe41be8c7481931bbc54b87430629000e0658003010a032400086350dde15942b1809901a618648ef80d72242167c1458bb325ba0f9c7858ba706bd035e0018085000203242b180d30c321bbc06b804b16ae47247f3923f0fe204ac5d940d7810a000c06492dd25d1034e31a86ef23ea3fdc96e810107b1032e00180850c6a1bbc06580ff1fee18648ef91210a5e0a6a065c0850dde000c85680c90002440c297856901961c442ea40cb9f3e02a2064c001019243e4385871121d63fbc7348ea900d2229201dc6ef0e161c446c3803a8193023431a86ef16e6179418c870b0efe1e1c9368e990ee5021604d8084804b03fc1898315052a04b4890857b004a418204ec29521d1021604280030a5e00045d9809d0036139c17085670c6e06fc7fb409d9966159a04dc6ed0e4a2fc2047cbc503422f72042c0030002026c04281d5057e312c04785fd24da42dc3c3800121de1c92042c00301362b1c00083150de2023474880848137000c5b9800101274c243928bb4810b13ac3ff816f07ed000e0008003098900e61988313065a1ae497b40038002000c5b68039010a158c04c809321ba1bbc35a92e9002e034c353837d0cb231d2049cc4b03cd02160008b6d022a00e401dc1911b1239a201cc00100061c442f44003a6121c52000c00325b2000c85980010d120d1400080031e4200e434490b3061a0cc201cc6890d221a340f78461038e224a001c0030002021401c86cd071a45ec34485ff0c0245dc7c9830d007602742e281d901f24f8c197830524220efc12b87a4810b000c00086010072021414c937d01662e4c01181db236208fa042c093000100e60018001047e17dc2f7809a8007000401c800300021a24042871f129e0cc204ac06f00da2962042c0010d1215fc2c182c30109024e00783e30bde17fc24180a8810b00042fb85ef0cd219b44068cda8007000400783e30bfe17bc0018085061a2fbc332847b1732235a042c00127ea000e000800300730c3414040038002000c392838d0bee00e49c080850d12450c1268332810b1a24348857d06620ccc1df82d30a3609345608a590ade111c29040398002000c392917b071a197c01c80010cbe0164344868d0afa450c1998bed1d56050411880790026452c0408bb70ac24d7422e8bfc80b32f640a98bae80731a2419886890d1a15f41df9145066608947558141001e0f8c258857d088605a4041810116b5000e2fb85ef0cd219b440683c919b5000601c80030a5e0002004c33107620cb2000c00103de07242308f210072002497490db0e3e0212004c00100b23d2c0828f4d26020c3418581ef0392071c8bf83730126159c19b80990c6e4b949c091e302ce00245ff844d181e0f5440386a50589024e0f790830392071c0e1917f0c664b9c35c9381066a16a42b38a3b18f9016600081ef0392071c0e18d3522fe00e42198331065a1a6c35c805906220f0c0b28eb3012618e479b93810c0e159c2eb8a651d72059a049c219013208bc0ff8567210e303c2ab83d50a9a201c3848a0080b300040f781c903860cc43458001210613aa024c6bb0d26144c198400d998237dc13d8e1e800300e400080038dda3d12000c3db001a0004385901c8003003401c8003239200041ed8725071a1bdc5e4830d0622012476291c91792012454b90e68093077454b8048801b0f6c02c87110e1600e400191c900022f2400b800d0132076438f845a801b0f6c02c870b000200e400191c917921a4c00b8311061a1c44049838d0dee47245e48a9709ca28a42b484ab093e129c3a484af116202541bd800d06b60382049c04b010b) (ReplayFast.packedGroup 6 0x71c7128b6308ee357c0de8d050356388c2ec847b0846100c1d14483888610fc21c85d888e70ad47738898833711dc6af8111026e1d9c3ad81730786066c239447b95de071c71544799a6a36da0cdcd8b033634da191c3230f8d11de0f781c31c55072e0af81ca824f09140934475a33e3f7c6828b63090e47520eed1f503ba4722239cdef1a6d11be24c8fde8747139c69b4215842a0e8a236c10d20e21b42235c1430d7614e428f432d92b6153456c40ff8c32114431b8f9f04ae0cb4890409d81fe027204ac09512720e941cb894c88cb3e9c17a43b5876a1e72152c4d70549116e2b1800a888f4abc189443388920aca109c213095910c67408e5906970de49e9417b9ce22552042c3f70ac630fc2b0817b15ea2c04550808512c905ee26b817b0d7a158c161872506960004624837718350d2e9158857100a1a744c8897f128640641a58fe3131505ee2b085630d2a0fdc5808b2b16962aec0bd899088572b4c2268950885306ec93e43a7800202a2072cff1074e0392213c6ad0449102e3198f5d1d8219a2009c911123243ec48d854b1242102c20f89231236243c2a5892100262454376839b036a1fa416189170a921f7448983f922f61b0a009c91b0026245c2a583f71241102e391891e8027243c20f89230736246c243854b124213cc2b3801321de0dcc205441fa17643fc487891925d2237220bc4d5159d102e487917b21ae23d4432925521ba22e448a8923123a113c316860d19ad102654c839b15b9101e1e687af0f5a39ac72c841287ef1bb416140a9a61202a21f8c1c9038642f21f5c6a51d9e135477040d781ae25f435089a285af06ac16b8bce87cf186419d879087bf09a424d40f98cf624e407c8a8687b726d419943c987360f220ccc61b03310f6666482891f5e3ce21e4c3a514690ec61bc821c874f025c0b3438986e61bea16bd247018105f67ba82d705e501260bb817d13790016002804886f70014381436d800a109a1b2c00507cd000e0028002804b0014012435f800a1ca21adc00509810d1600284d2868700142ae4341800a326a19fc005068102460028090804f0014013433d800a3192083c005020d0cee00289fc865f0014365432d800a2de2185c00518690c0e002848485fb001420442f7800a30da17ac00523f50a7e002829e829b00140a642dd800a0b72179c005141d0b1e00282c685df001454b42cd800a4cc2162c0050e850b0e002852e8583001429242b3800a4e2a071c00501c50a9600287d6802f001400b429d800a3fda14dc0051ce90a660028f048523001484a4289800a48fa143c00524110a0600284e484f30014843426b800a1d1a12bc00523bd094e00291c284930014160423f800a417211ac0050a290896002901c842f001485741ff800a43aa0f6c0052159079e002909e83bb001480f41db800a436a0eac0050c91074e00284e0839b001464141b1800a11da0d4c0051cb9069600285068343001475a419d800a13fa0ccc0051d3d059e002860882b700143494153803a002a0a4c00520a102160be80848283001487a413d8bea17f433341298c724d5208dc3f1042d04660bb928b1509044e0ba86e5136d04264cd881512d503e60bb8a6081c30c9c9a183be81af1a742f140d19baa36040d88cf28197032460983a712490326470839b11bd02b600291f8815700148784095873e0e94492408586f21e7a02cc303184100f6345811a80770a1c635403782320792009cc111795003e2128388800b08fc00790970009003e007823f00760012007c23f000a02147d44005800a003c1f1857d0afe160c009806d009e014404a857717da22ec45f853b042e45ec3bd88c88027003c1f180ab170a2e0c080823f0886117400285ff0bde15fc2c080c917da10b41408169118e020c2798013037e105c5f183d307ca1ee43e284070aee091c124803c802708fc00783e301562e142218b8302020a040b480830462001446380c917da10b422e80370bfe15f42f7857f0b020c4429d83eb0f821eec2e180ad10fa06fc20b8be917c615dc28483d30fd6004c02c8fda8193003c1f180ab039a2e12056c00501c102ae0568281001e0f8c2be80d101962d9423580c9015615340d48bdb062214ec56b40d1815a00140688b7701562d940d48be900022f6a068c5b50bee17bc210917b24e619aa056c0ad17d9032e065921c815b02b432f8129084102b65f6823f015a094c2be80050afe111c8f1800f17ca119406886010bde035c20582a511f60c4c070c00117d1035e04280bb019745ec21040c9800a17ac2be857f15be16dc57040ad800a16f2055c8c5000a256a042c0050279011e481894306ea24ba01ec6010bde0a8c00783e30afa032a008c39b126900160088461000900460028149047e0044002803b8bee17bc5914011847e00142fb85ef0daa00443364005800a14dc00783e317de1c8401d81bf0ace2fa201dcbef0e461082002c00500760d242e880d3015500ee1a485d10d121b843308005069217442be8583120a0d2400293e100762f641208bd6807709dc064803d069202142e886bd001e00dc5ec8bd706860bbc3cc82ad0e7a4fac0238bd4800b0d2419e868906921b842e88661069244d418880850076003c05680d716ca00145f240d7869244d40708311015a032401e80850d7a003c01b91c901ad)) (q (ReplayFast.packedGroup 6 0x73c19f8229066a01a420f8219045601b403586a1009a013c49e404d80de18c4026859d130107ae00188a503fd063e00190f9221a1c2c0f78f2104e9063600188a504f2002c2b4406f8d42443c3fc87e5100a195c3ee804d07f24b442da8f1b03e60fba036c52b00d726142a589a080d325c42a5897a809f23f44b6896912ce16dc1da404d933a152c4c14041800607fc31a86ef0f860104248404b85423012020c4df0522063a010c0170629000e02080030ab222da00fc0990441000e025804d003e11840018021087e2242010c0030082118400f88a30096013493281e102e6008446d83ad06c20edc02788a11192227446783770d3e0282010ca8b00070104230804d009e000a00fc0410042442400f806d031a01a403581eb0096013403a8003018208842a6888a80db0104884861700d601a4025804d00da01bc50c80750dfa000421a44478c6a059a21ac46103c10e3e7298d711ca108ce1fb856a832b36141194051847e0c4a020c06b00d207d40208435110e43bc43788730a9221e2020c86b00820e5421a888706e601440ca886907760edc44480130c5e098467b83910556218a0cac3ad008101460208021003e3a2c42f8435110e012c026819511020e3c223886910be0dcc020805111120efc0f8887f0d46189c7e48872871f010421a8887071e0eac431886b00d2012c026806d00260c141748b94809f013c026844b8d5e0d2419944478e3a18fa0cac04d10be012c0608041032a2224388863e832b10d4443885f071a21a41b98041072a40f442a8e6b1f8221ca020c4470042007c230819500960134020933710bd111e21a8fbd110d10fe7d080c086c30144027863306c110d643c854b10e5104e3168738881f02041708304816f040405b44038a92355a1f4c45107d10fbe34b899687d318940b343d384c60bec8118cf91e6d0ce60f78dca85c71e8c42c8412833707bc617402388aa008c1ef80af05ed03964a68941247a249206fc0e505ba037a023c2e3244e066c497890304be011c4a183f7026e0e64005897305c63dbc4bf8a49144e25520cdc3f700160b8c19c819b13250ce6171913712860fdc4bf82e300161bfc2b5844b2076240c3098973026e0e8472586a519120fbc1d5891a810b021419c42e38dda0b8c1d1c2c300150ce600e892e85c71c7c11082d912fe0b8c984430f829225ca171c99306e648f42c9892e85b344240c8414d8a82053216bcbf305ad0ad606082ef1a59088611089e3056a23a435a82e2856b07bc474802505b20aa415a42d98442278c0f788e9004a1c8431a82d9205e26e216cc1ef11d2009416c834f00ea0e4a171d1270bcd0b6611089e305b22b144f042d993a6154c474422191d2088416c88ad0bcd0b6611088e905b226e415a89c503de0ddc0128391032229246c642d98c3e27742f5869d11d2271494289b3261a215439782d926f2278216cc60b070a46fa110c2d911d2179c2f589a9138a088418782e313650c3e34e88e9111a4c3442c88b90f124a0c4e64221844226e44e289a911d20e0434e89dd0c1a0b8c4d9825d05d24c344208859066e0e343c4844685c7088495989b885b308844dc8457056b179c474423589ae07fa110c8e90bce0d3c4d486ff0dda271423482c31492274c17189d083370ebc38c4137801623a2066c2350a4503161f48122817f254c493818111c501f66db807d03dd02262d084a9210901f66db81ab08ee357c71581bd038e07246c58d051c3e044405f8dfd056a01f43a887690f061f248c782331c1234dc1878df280fb06ac23b8d5f1c56071c0de8d8b0392387c03e80bf1bfa04dc714816d1a0a0ad416c84f3011211e48cc80c5019a039c5b18cb9022e3894711844323de100490f8f97113504de68282b509e6055427a8cd11c461db43b587850ea6466402e8b63044238942cb921a817f02fc09b83391c5102fe05f82ad00fa11dc6af8e2b037a362c08881c71a0a06ac0cd8e2902aa13d471184371c4a2d8c910419b80f63ea205fce2b0392387c0e38d05037a362c23c81371c5202fc11785970672110c21f843903350ce60b6807d09e638ac0e48477067102fe09b8e2902da01f427984771abe38ac0de8d8b0222071c68281c9008a06ac01681f703f637cc01a822b270e388c05f8339a17a150a05fc089088610fc7128e21017e0f4c7e1419b9c46389471083d3157d04de71581bd1b1611dc6af811103560554192807d09e611dc6af84f51c4638ac0de8d8b038e11e40d58753033645fc0e481370f9a159a0cdcd05090e12646718b631c4904de016822b0831031e21d85990b520ce203ece2b037a362c0e38d05011211dc6af81110392387c0d583a31c5204dc3b58753033638945b180bf23b646640638e231bfa0ab4243807d08060ef40cd866e880710ec2078e2d136a46a46f9407d9c5606f46c581ab08ee357c08883a31c5204dc3b3819b1c4a01f40e38d050ed61d4c0448b63018e12fc24380bf1c461d0423a917f1c4238a420a83d10b15066e71581ab037a362c1d1819b1c510e8e71581bd0392387c0e38d0508f206ac0b684830746041404189e91bfa0b6423943a3835638ac0de81c70906362c0e484771abe11e471283a300a2141490f84a31972100c710846708561b2421a8f6f06e22e4c1be8e188807141423a84e70ea220a469b43a39c56) (ReplayFast.packedGroup 6 0x1c469c816d035a021c83c8ba8835b05ec6b280711a7204340a88045035606b40d78d0b1c72461c0e285e104fe32ec5d484ab00fa38bc0788e3d048216e20decf211b9903f61568dcd01fa05ec6b280711a7204340a8823d1a1607bc0d581bd1b1e088c8cc423d838e47fa07ec0fd1b99062e019885281fb029c71f80e701da4b4c0e38d0a814f425c6e6408780e234e40bd8e0d1ac901c66e6818b047a37340bd8d650492363c14480e7020603dc07e807d1a1632ec0d680871c82055421782c7090e122471e8fdf1c760a5c3b3876b0e8a1d4c03880a705ce466214bc2491b1e0a246e680f71a16021c720817b1aca055414b42c782f62be46b240878492363c6e6828901ee03f40438cbb1a1612f411e817b1aca139c71d8af32122067c24384890b4e38f41e891f6852f04440d68134851345cc6e642499b9a3c84721423d98920b0a11ac46f1c7505ee0bd8e42844726643a841fd9752363a0c5c3c31c7d05ee96c8dcc823738bc11e811b1be9051e8fa91c90c4a11c414582530492459209bc06b2569046e7178c49046e09041228e011c323914163812b0629030e14b858d279902f60fe828d27990216016811a80c713cc00f405589c602b2023c42b010a250c031801312fe011c02a85eb017a264c54988551cd61cbc4239285125d02f60318013008e02140d586ef051202f41d992611e720f6404b928d009e1c2c0ff40bd8dde01544a1842b125e3174161814680ab018c00980bd00aa264a05ec97f1286021421580bd125e317491e40bd861e011c03180130c720664224842b12fe02144a1826324b2135442a854f1db21cbc4aa854721a605cc4c5939f06dd011e4bf8943010a011c215890325fe030c4c981370bd602f44b992590a9e21544aa90d30e5e062a05ec0bd029224ba09bc2230f39030e0318013017a24bc1368903128610ac1d98f9506e217ac0b9879d10861fd4061817b12e5030e4bf8063002610ac2a7910f0866255205ec943008e4bfc481897f010a10ac1a7839903020e4c40f8f29109e1e742f5808503560d3c0c8897f030248f46c787211325018e0318137125e250c042839d046a264c317842b0bd61a5434e92f31206099c30d80bd10b21f4402387250de20ab40d5897f0a9e255413c89650ada030c2478e4b1a2a12f48f8907f18a1018e09b892f046a264c31780850de2250c0d581ef008e10ac4bf925310aa153c213872f12aa15ac30c90d313163e641b98063248249f476a8341000637b211ac42b026e24bc02089550a9e25fa0bdc6b3046904de09b82a5128610ac1bc8085132648f44bf4137928610ac09b89930c5e0ec439c860b0c1e240c0bd898a826f250c2158379069e02140d58047028e1aa439086ef204e0d242068fa308ca008400b83330d562ee2042c943026e24bc0428221074a116c4c9897f08563174218854f108625547cc8c6c826f088400e8136810b088409b83a5010a17aa1d2c137044200741d28013125e12a44c981370442250c1cd83b718a60b0a1d2c3a50bd604dc2598220874b12a44c9892f074a25fc09b8221008e10ac35e86950d3a02f426b8ac90d7611ac0a588571206147c40285270a6a1b042a783610b6a255414d85f926ed12a65458220875f076c1d7818d1cd110ae0238990882f41d423b43dda0ea25621c8cacd20ea07c44ab81d107ba48e20a3c023026e17ac4a18695028e240c12f8fe510863a04791897e828f250c1cc897f0a9e105c4aa8843028d008e25a839112fa24fc495842b0026008c4b0912501922b1447f87b5030225c2215c391143625f21c8c39100ea12d21c8c979096a12bc21590ef09520e4447f44b580d225ca258c56b03de37b2257c9710a9225ca254c971127e1b9c8778373071a24ac1cd82e304be177c81e881110aa39ac1ac867903e625d4306838912c218b496543898c6e131c2288b8b0d9a1e42011c6350e3e185c56288ff071212a49118022895324fc17487bd12e1129e1c6926e893b15ac6f643ed87da0f7a24dc2fb04c64c7a0a0c3af028108ce86e8232892344640fa448585d224320a0c3ef02810dae1c6836a8907382c3888e1485831144160447b8d0613e223cca2d0026153451742239d862a4a100c223040111de28e839b128d04865f98bcf02420ad2234c34f00324b342344475803226b423442f98c8a0be2239c31b062511a600c89af1391119e1238c7a88af173c21a92ec835319e4339837521c9068e0d193ac81df36cc0778cac81f717f42fa80fb0351053629b814c8193032422b4461a0660bbc85e40c984422e7401188f308c243f406486ed044201d40f988ef0586239481e88570fca201447387dd1e360fe42da932311d911865cf81f311d61a5c86a88ee88af23c45c7822088ab0fbc0ff443f85d24a6478b4023844243745c788f08007000c01143df80060f7a21ac0030e6d107e0018c848683000c1a043ef800632021f0c00315d5006e001801a86ef000c2664361800630aa19fc00324b90a8600183e0843f000c10f4275800642e2114c003119507ce00188b883d7000c457418f800647120c6c0031149020e001887080df000c412406b80061fc2027c0030fdd00be001802e809b000c0414041800643e4390910d031e009437787110e1607fc30c8041031a3fbc38f863503d609e40b383710ad2112422a887102e6)))) (q (q (q (ReplayFast.packedGroup 6 0xab41588cf322ca3094823415b9bd6161c2168beb061a08243be88010b86165c808835b09d905460a88ddf01e232b20a8c15101da459431b815a81db377c0768cf282b705445f080e717d6377c0768cf322ca022c93f828b07d202d20a8cbe101ce377c07680f117d633cc65682cb05f6021a09fc16f0db6484a09ec503053503fe545872481a707bc7de81bb0b25033e731922a813b0fc40f7403f8c8e194c0b34027810a009c2e786f121f20b0c0d6403b809a087c06940278de2009c01f86f1033a027401d803f02d2054404286f105c2484c2718531022e17cc0ad8e69019e4d446f682bf0e2615ba028c4e300a1027601f803b010a1bc41b790a50c0e09cc09e816924260d6c0b6403f8de243e4161801a807743e418c831500763bbc93e836f027e09b404e803f063a18fc07f403b863202140d78fef1cd2399c94085fd027a00ec1bf81eb2426006a0d7c1af200606bc378819d833a37b20d7c367035b37b415f856a81870c749238314810b02141d781490186006a042c10507863d2c18a402f810a00ba0c5cca319fa0abc6814085810a48320bdd0270cbe39fa061c0c32066110c061831502de1bc4161854281871bc406182c3118d05b609584e70541056612582470625030e35780c282a3095426e413f849e416209dc62f0c4e004c1c88946827308ac0274125872600ca091c6ed0745046613782dd050e0b7a00cc01908d226fa07fc3ad019103f60648191018102e6377844680f3027c03c890d21ba02e203cc0790e9e03f40f9890a81fb01e43a783f5037e23f486989090d3a4d8c4838f770b6a1a54915881510ae23fc40284d71fc501e604f807900ea02e6485854b008d01e6484858501fe23f40df925525ca1b0c1f1807911ee1ecc07e890b21de1b3447c8c25073616d428d8517017208ca07ed01911f101e607f88fd037e0fcc36192e50c6e11442c286190de2059c07e8087031a03a403c8c250bae16940ad40ff808e18b44848697013e24cc42b87e5100a152c48586ed01fe0b0c47f40ff8fba195c78d83f907f6241a07ec0ff25c9027e480861901fa114426392e51e02027c4c08123131204644c28075130e1a644a08fe51182210c0098e591d020b041a5892c8233240407e84c708a23c044c0860d128204641b9838321de261a08cc4c708a23c044c08619024a24b47fd81191cde261a092c69720320e6c4c382e321de20441c440fd9202258c09189890c5a03f44c390ef00ea011c1b9898512821a74915885710aa1f944028e6b07ee25c4295838d03e624b44c0825f073606a406383591e36260c34185b50d7238c427b40fd920218444b18123131218b44a08413070624b437880fd1cde261207ed0d3084e260407e897082471bbc86e898702460b0c4b84123808e250448086f30706048c0198721130a1a543ce86a10a5621241da88050b6a1b147bb833713020c4c2db8eab25f2260a091c0410725046e35981fe82331bc431786270c5a004c4c189630c323a6a057c45f0c4a3f9c057826907be04ac20f40af8c4a3f9c15182a7042202bc058804f0451044e89280c8820718b420083ea80f701ec03c8105020619fa083c6af020d043611f8314820f409c00b8a2081fb1a6411c40fb9c0638741588d0e81971bfc06540e98cb60cea071c11315fd031e34b8eb6818b1bfc23a40c389c607fa053c2650401024635789f48087010c55340898a7e150402640879fd20242038cd3502ca0022024c1190091019625082f301f6094a024c04913b1018e1299164808b08dc0fc8159103900ce6e6803301ce31240228d0b01da03a40758e3f19763864328829d08e2041a022cc49008a07b40e38e42808b00cc6248cbb01e238fc72181c7093e3bec071403382f635940388d39021a054409280871c8205ec6b280c709ea38f427980631c7e390c21780711a720544019804518921d7c39e80651c5e11b411b8241048a37d47008e191c8a07ec2d485990112030c72b82bd02cd01960bd8d65008a01c469c803302a2021c72080631c7e10bc3af873d0eb21d9406384f51c7a13cc7218dcd1e9a01f41218e4501fa463a031cdcd00c6029c0328e3d086e021c720817b1aca01c469c810d02a20414268845d018e13cc2948fdf082a38ec1e883e50f561d8c0924065814e021c720817b1aca01c469c810d02a20114212818b1b9a04140328e3b018a02a422e84b8818b021c720817b1aca13d421280711a7204340a8876f2146031422e85c126663912053c17b010e39046b2811b1c7a13d424380711a72029c6e68105021a0544022818b00ca38ec191813e8237126472140a780c6021c0538e4080cb10f403240a78a52031a032c231023605ac0264063810e39040bd8d6500ca031c72184f51c7a018c6e680711a7235cc36e81fc80c705ec7218dcd1a16359405380c700c60192063c17b1aca01c469c810d02a204ec09c406580ca05ec6b280710a1a34e2032c0871c8205ec6b280711a7204340a8804509e6390c27a8e3d02461d7c03291d3233608d471f406582f635940388d39021a054409187630fe6021c72084f51c7a390c2798c4900ca14cc6e68e0d02da38bc98b8241046e10ec70c8e010946031c15e836c82db06ac07e8e4504860c7c70c40fd82f6359421d8ab31a16029e0d990b31c71021e72181bd1b9a363c07e80a71c7e) (ReplayFast.packedGroup 6 0xc607686ed0dfe00c402380f10a9224ec310917b1ff643bc1b980e5019223e4492813b0d4a1c1442a8e6b04be0d7437381f3128a18342a293108063010c02380f10a9245ec1d68031014a097406240a580f223ea018c03106e64c22018c07501da03c402381b50a921a9438288590f1200c402181ab10ba1ccc42a8e6b10ae20143c587e90e6245ec05280bf06b21a0401a8909076e004c3178781087d02fe03a80470a921b9c8bd8935124e1f741fc86c31252113c31681f3104615e449840a5808e03c42a4917b014a23dc493860d03e624c2052c0ed008e03c40da80750a921a9438288590f1200c402181ab10ba1ccc42a8e6b10ae20143f4873122f60d6401a832d121207cc3068994806b1354546852b0fba3c3c06683cd01e615d2018d17b10da21843108ffb261207cc433837310f6097c306803500620a14430404381da1a94023870510ba1ccc07881b50a921fa439886ff09e60294293852903de15ac6f680c9008e1bb4138801b06e61bdc7ff83cd079636040bf806519e6010c15a406580ca05f2052c6ff008e1a940f784f30ad637b405f800f0192135478784f709f637942ba81310266108c06f86d90daa37046f5824502ae029469684e71bb1037e0f7895b21de3ffc2c980ee817f13cc2b581ef008e45ec37686bd0a563c3c6f28617025e02041708ffb077e064407e86391b02416416982d1017e09e406f40f181da1a9402386ff09e645ec48089410e0a216c39880f1130a14ac09a801305d2051c0f7856b021a04946f24147928245ec48084f301da011c352870510b61cc407889850a5604d400982e910ba1ccc1e6917b120225041ba83ad125904d61db8111a2f6011c37f86ed03de15ac6f2857505c212f404f81a517a2254a078c6ff0e4603c41db84b081e345ec4a082a906e624041e7801281db03b44c480f1077607bc38f8dec81e303b44c4804709e61c440788075130a14ac1dc917b250204947598de881e31c444a0917b120201f417480f081db011c279917b21ba253448680ed00260ba403a89a30a5604442b3856b0392051c6d880470c6e45ec37682e1010e04d20a3c567008e45ec376867101d204d697281278a92257a088c94d22f6243400982e902224a040928eb31bc904968bd840e8223389c8418db2821b07bc2b58db281db03b486e83b7075603e2076d0dd008e1524279895f21de03ec49c836306d607bc07640fb808e15244af90ef06e645ec486894d09aa3fe412f87a11cca1f94227896f00ea1b0c9dd89a281eb201c02340f19436004a077c0c9130a3af449a40838106275408640ed8ad63602075c64107d1039e0f7856d1ba9033633c83091e361b1409a81270ed503161db8012816f25bc4cf840112f90066062801880bf1ad47b992e90dde076c1a49027081a017c27183db062d02ce29b92b6814716d42db93a081171ae4295869d03a218f4009862f12660fac42b83f91fad018e0c880e31b0101862da85b700c100f61c88acd03e208b4066803c80c341d4556405f8d5e0c74232883101590176213856a80b70df4092405189161542022c18b01f500561778316801f003c07680a317c2005414a91c8802b028c00780ed01162f84059831302a2003e0078da30146039c5f580611b6603ac679808b002a02dc02e8850802b01846d980eb19e6003c6d180a317d647d423884c703ce4592007c00f19e603ac0308db2801f003c00a90110146022c2d186390146022c00a800f2022168c2cb849317d60772007c0a300b62fac077800f1b82017c8b2849700a236cc0318277053e0d140228d9a80c7459424b808b0b4612ea02fc0ef0146022c0738beb00be03bc0518beb0c0e0772007c00f00a3028c5f58146801f028c0458219002a039c6d980631baa03c48b291870b46473424381ab03ae376c6c08d4f0222003c6f2816f11a209440288d9a81e303bc051808b01ce2fac168805e80c736cc051808b043200545f5839500a2366c128806305b63c1c6d38b4880c7022c74c91650b46018c24b828f097503be0518beb0bda17f431c8062816b10dc82540a381de32b40788ddf00c319946f6405d81160b5416782fc802b005402e8db301de03ac8e48cf2802b028c00a8cf301d6198c6d9401584ee028c222805b01ce2fac02e80ef016a45942508497053e0d146cd8dcb01ea0054030821f034e34b207acdb3049a09646d18dc1008b133c022406197d6017407780a3016a45942508497068a022c2d18ddb230e06ac13b844501ce03d40308d4f002a110410f8de5043634b200ac05d01de028c05a916509422fac24b829f068a09dc2438d9b0116168c6ed8dcb002a36cc02d8e951b8102d65f580a300ba03bc13180b508e2075205ac05d01de039c894405f836202d202ec6630145005602f805d0f261e543e28777040a418c0fb80151b4610142cb88d281472f843308dec80c3372c02d80e703ae01840b0815d1baa36046e08d2d07820d42028c0eb19e60b94077808b17c201447038dd880a3368c0758cf305ca03bc02880a304ee4722051cdeb032a081a028cdeb0b0e10b46d1823b05ca0ab41588cf302b6081c3be88010b86165c80880a317c2368c1578dd51bd600d4216815b040e1ddc4d5815500a237920aac155063a353a0adc27b02da32b2028cda30476080c5f5815b00a20c620b6c27705ca)) (q (ReplayFast.packedGroup 6 0x7cc03a8123057618b4915885910ae215442d8789102e2014735873100c201f44fc874f1412101c34b852b1e364ed417285750b6a284425e820b096e172a030c39b07922aac551869700c23c6a03ec25f001a07bc0f98031024645ec15d869d0d7a3b6c0b9807d19ae18345878aab0a560f3c06f83b714a101f600685db089212441a3812d062e291c99a4075801a07bc01ac6ed006a01ce161809880af00c435e800d000243bc054403180ea17ac00680310ce21c7c2a68b36806301d42f58031006a2aba018c057001a1bb41c08031035607bc0128c2f1b96017e7ff81208063003402b838100be00c40398a83094e294c317839f05561eb472c870680e700c400680570702017c376807314a601f43138391166101f601880570bd600341c0807314a60e6c12f805f0c2e45ec3768cf7079a0f2c175833707224a742df8b3116223b2442b88550fca39ac7fc83590aae05e434186fd15b21e6c000925509fa100457b40738736097c3178cf7055500c6018800c80bf17ac006854d13ad015e02b80750bd5015e8bd803500ea284a021c82b00bd00d62a6800c806315342f5402b8c1a031c20e8832801b00341fb91090045004629586a10fce20ec20884f6801b0044338800d0e462522006c03121ba00444a689410dd200341ca804322f623e40f9802b128a24f42bc860d089e18b40674031802203d2015d0dd002225344a0800d008e13cc8bd86ed03e6131c8778279128a2d541c686c30d2e032c0458eb88023185c0158011006200341ca84f322f601f402b80130c7219b43348073088a30346f6813f04b2159c2658499006901ce03e83c5072a13cc8bf8d35114e425c21a8e3306ae1f4c6b04057873e1212015c00d002213cc974802a806b12946ee402b872a07bc35f8dec802300341ca84f300561c7c00881ef0ad60324617872313450046391871f005600c400689a3073e0e6c30b8013126a00440398ec70b6a0422015c6170e3e0034023852b0d7a00c41ca84f30dda00d42da865f0c8e442404a8c130026032408c803d2612015c06d930517fe497c75c92170a3600ac2ca831107ad015e27980571312267c4b780b709aa18a44554057801a0e6c23b892d020624a201ac031001a0e5401a838d1cd202141054035801a011c295803122f61bb404a80130c7241d433584bd068600d44c4899f091a25bc6128126806b14ac1cd8417125a040c494854925ca249a018c00d0ce2437430b87230cc200d4008c9a30062004201ac00d21ba19c433286610dda45ec074864f0c2e0e54023852b26120e3404a801320ea00d44c4899f024e4b94240909312de112417f87e70cad00d600690dd0ce2198404a801320ea1994376917b01d2185c023839b08ee24b40818929250e15244934031930a268c26a839f002641d414c9041133611240b987f71e3d003602384f322f61bb401880351202250402b89890d4a1c1442e86170e66021c72585670c6e028c295898505523dbc1b993151e3a18dc334835f23fa02f400640a3806a250402b84f30062021c72585670c6e185c72480a30cda01f43349097027e16aa051c087006239248888dd6810f00d402b89890d4a011c4a084f30e0a216c398917b120200c439189850a56028c05282e5024a04442538087125902968bd89011282262404f895305c202ec38288590dce029400982e904ba18bc60f8463196d0296841894113121c1442d873110aa39ac8bd8617120218e408884a714de24b40338ff902e6297a051c03522f6250402b89890e462614023852b0d4a13cc38288551cd6215c3f289010062391c2b3856b090e028c70d82ed05d2004c25380db125a34341ba825f06b23fe40c3847a8147015c01a917b1282262448082e5010e442449640878d4a1c1442e873306ea0f3202bc031017d00d6023803109e6033406b852b006a39248418dd6806b035c051871f008e14ac0668617018a00c4279917b0dda4c241b980df0ace15ac24386370356039407382e1010e4b9402b8661024a152435084d50dd20294436895f07ba097c0da87050c4e1cc43f4885719ee06a44028035105d015e8bd86170cd629bc909813f00ce04b418b858f00ad039e0d5804722f61bb457681c70a9234346ab8cbf04ae482a072c71f09e6011c01880cd01ae14ac06f856b0356159c243917b0dda0d0c24f837b092a096c0728d0d080632fa072c637019a4c241b980a3006213cc841816303be05cc07d8b4106b9037e72390831ba9035e06680a3018a011c374803109e645ec484837504be02fc06b89a30bbe0b8c3828549102221544ad8e6b06b219e47b781f3132a183406f896b089e4e7206fd17b0dda4b9431b84c708a20f9a066c0310e4645ec3768f590b9a041a051c4d5008e00c406680a3126a1c8c20d8f950a3a24e435181b50fd20ae2051c0c5008e14ac35080a3002603348bd88f700624374984893906e606d438488410fd2086419b83ff1e1d028e066804700ea24d435090dd12721c1442b8549100a249c0f989310d2e028c78d40cd80623ef2062c031018a3ef449240c5808e00c42a4893b017e25340da87e90d4a010c8bd88f90dd21bb406287230e0a252442c87dd07f243bc0f986c306e62514073893d0bbe183409d92ca818b011c2a48f6f127502fe38f9326808745ec47c825f04ba2494009838d1ccd) (ReplayFast.packedGroup 6 0x4c01e83b703de2fc4161849c807b01f402d803d07360d3201ec05b011a019c009808118b200f410a80e680b71bbc04081db00b6004c32183b9249a186c17d8119009d016e0ed86ef010201f41bc826109b613641ef854b014e189473880eb1302258c318805a80cf01f4040806701ca0de410e854b0c162602033ce71014d016e3df84490171006e357801a80a302bc00d808b006600c4009807d072e020404282e900a2029c7bb866109050146009801b011600cc377804700fa014475584730632005c152802300da38dc1cb804a80a300c400d808b0066014402d87110671016e377871b219a0b1419a4051802600cc31a804725c20eec96f83350386076402886650cb6019c63a401b81e61c8402d80550116034c1a49033204a02cc75587570e1a0efc04881c11ece006c621801681a703cc02d808b0e4201f40408f8f00ea017c042807307363b8c42a90251cd63fe40598eab0e1a0edc07440b3a0660d242c884e701ad016e079807d00b6034c03a872100be0e6c0668349010e48f40648f67043202cc2da85c9106e01ca069c0750e42011c06683490a6e4adc0bd866101ea0dcc5a78b13078e15ca02dc04700fa016c1bc804a80b703cc023872100fa438c066853701a603242a589810346016a07ac01f03dd02ce05980cc81e700c4078cfab007d03be0c880991af101f603e804681db0a94011407d988e01f2074c09901910116005804504fa495c22c8357009501160228eef061a4c040cb404582d645fc69a81f51e9a07a407b904100260c84022409f845e1772040c09f014d019e04082e100ce0c1453740e78c72186c1318cc906ca126a072c05f069a011a06fc32f0119036e29b80d281af173473f405b80b62622069c6ad029612cc95b83491d9a19742b085d3253a0ef200fc14b003e12ca067c4291fdd033601f808c819700046f6405b91b2016a063cc69041500ce0468032813f011c2a5809e818b022c02a8dca801b003407f4049801a0122025c00d009501b6006806c817f00342f340bd801a281205dc00d14a902de0068bbe816b00345c940af801a0e1a053c00d084102960068554814700344a740a1801a1ec204cc00d251502560068882811b0034392408b801a0e4a044c00d1341021e0068986810b0034485407f801a25ea03ec00d126d01d6006894a80e700344ce4069801a25b2031c00d12b90186006888480bf00344d2405b801a2ce202cc00d132d015e0068725004d00fe02c807f00ae0d2402d8315051a083487186af0a823d547a783490d5e00fc371405980ae0d2402d8315051a083487186af00b2409c37185d31e9e00fe19e803f09b601ac8f484f080b3003402b82110d5e022402f86d5105a074c02c842080bf003402b82110692016c18a8293041a1abc30d86df00be0cf426c804f0006108202fc00d0bf219ac1bb842080b7015c10886af0c360c44096805b002e14fc04485f90c0a20b41b086d50e6a0404335405b801a015c18883490d5e409c3718661015e108202bc00d06921abc02b86e3204e198418b812d04ea017c302805a80bf00341a486af00ae1b8c18b812d04ea04ac8138661067a13641ef805ba63e02c4210405786920c5c0b480570a7e0d8202bc00d06920c5c0b486af002e17e4302882d0daa015c30d9155263e29bc080804d0256029c1f0842080af10e41b09155263e040408b82270602106405a921b1f4a415a02ac00d06f900de327865b052100d60068a0500d100c6006805a8053085c935401f839242f2006d0dd0c2e1bf400f805f001a00c434e803500ae185c3768373071a00dc0b983f7001637b40149361022a0b342fe85fb0c720bdc60780a108a500de02f83f70016003402f803500ae45ec3768bdf1bda2f3c8e4834303c2079402a8270805316b4014917b0dda4724928808d252a2dcc01b811d047e432c085405f806a015c02f910900c5017e00f803500ae018411083a1001a1bb46ea805f001a45ec6e590ef0702280a030c2d9001a01842a6803500ae00348bd86ed0242269a030c0310d7a007c01a80571bda1a74006917b0dda0e041e7854d17be04841a189b107ee09c417081a4803f0fdc30b8ffb00ae00d400f8061001a45ec376807500e637b40b9819f179e32b48e48145068607840b88dde80eb007c89f800c80e7015c01a801f00c200c4006917b0dda15341ea8a87142e2c5492a81f30f6a14ac57d8b2f14ae166c1c88b3280c3064407c8d80803f00d402b800d22f62af45968a1f07020fdc005801f02ee372c60a8d80806b003437681ef00e600d402b800d22fe00c435e861722f61bb42a683d50ce2495416181f315f6420c58a8b2f08be14ac2cd8415166618cc35c8acd0d6e16bc26d804f0cbe095c19f4035801a00d4069806100ea15345344075801a07bc01a806100621a7406986ed058601d41c083cf08f20e4428e8f1f10ae201403e852b0a9a29e203ec00d01a600c42a680c708a607cc53f4075801a45ec2a689f080c3048c0f7403583de018401a800c80c30184018869d00ae00340f7917b0576048c03e8557100e01d45008409079e14ac72383b7147901f635e86ed0586420a03ac00d0dda0b0c2264061806200340f78075024645ec15d869d00ae1af492a83f700c2281c54f8af107360f3c2958a43076e037a030c3f7001a015c8bd81ef0062))) (q (q (ReplayFast.packedGroup 6 0x6c30a800d0d5e0d243868213095a17340d081fb005d006e01c80070026054c00d8083075a0e2c37886af1442005c03c827080370eb400380010692441405581cf07dd004e003808b001a036c01f400d800e000401c8082800f001c8198013000e0c54819917f00de00341b4804f011a115a006c007062a3d2c0828347063209448bf818f00de40cc00d800d008602340e180a901461c3c19a86190cd607ec0148b710d9100a603093cc8037014401840138072024a003c0070072004c01580568027001c01c80130052180c343809b0692409402080a91ed205640fd801b02d20ddc0478b730901006e81283491cfe035c00d93cc8083001c01c802901360d240208e7f00360312020c007007200a404d882d204a0d2434386d5011e2ca427380db1cee00fc755403980420eec0254029800e00a401280828053001c3578349002e39fc06b801b0122031200dc349007e206494e8c691ecd001e00380138c3202a2003c3c302ca006c00981c3000e07048bf8d351d66063c0148043050211f4053401b82ca3acc8bf8d35031e0f0c01c85cf06d2006a01cc34902ca45fc69a818f0786010c04680a90dde0a0423e40298b9e39a400d4013862645fc69a804d01ee3acc0c78013254e083c357804300f5004e189801307760edc1d6801b011a010c19989b518d2384200dc66d16de00c2009c3310072010c64a40118052019404380470082017c008805b0036004c1d481b50ffa02042b580690a924954031401b80220104014856b0036004402d80650082017c1d5819b00e901a6032808700d2113c008804100fe15c403b910e8053052400d401180ca0044032808700ca01d4020805f00e6004c1cf862f01020214023939710b21e2c15b8219003a0eb4386808d005215242b3874b00c501ce032804100be1bc492b8173003a0e4403f80731e3e21540508ed90566112488740418082006a040c065006e004203bc173001d0196032801a80830104053406d8c720bec0708f3880cf00c4052802680cb00dc04040358322003a014c08d1c95003e014800f00d601940f782ef00b600d4068831d0586030c05b8c40806b00a40f78bf28053006c007c06b00ca003c01480ad08a900a60f780431bd9003e345806500d6003c0f681ef05de135c0c682f50052410403b80dd1882025c0238271061637b2007c1ef00d6019402d80d100ce0cac193831d0f5202b426b82f5005204846c0800f1bca1d840a78047021e4624294803480d707bc5f54065811201b402d81ef013a030405380af0dde07b431a8619039a019406280bb00d608345ae40bb88fe0fb40b340af80b6030404e83bf01060b4c225408980b607bc05780a724f2020c37880c103da027430c806501120b5c24082c9008e12dc62d86d504e102be26b81930236020e0468dec806f099c1c580370e6a4e4c041831524fa099c1c58e690de2204c11f4083806e0e2c133873527262b1c93e4037815e0e2c93e86f10c9e00dc0cc8eff04ce0e2c734927d0de248dc04140af815e033c0f740b98c3619fa057c38b004d02765d881e300b50266000805b0d0e1a3c590856d0a6e14842558b88812b01b41f040438d6a010a044c6f104f209ac29e818d01be3092005c01d002602ec005404f809e01041d3407d813a000200ac6f1002901e61a4817a80db136c288406783560ad2030cd5b041e0fd430e8303026e17c426d8217023d016e05f80c880b301ac15940538d5e42f4813813d08c900260048467062d014622b8734809f1ad49db404b804a4c3a021c6af011900f604680ca80431c840214003814e0084001803d00820234025939303de1aec24e404b808202347f783ad03fe07bc26b849c807b0e0c1c280788043000c1c2837300420324015c6f106d2063419e402180061bc41b981ab248249c435783492066008473f82ef18d20cca001c3850005008e2af83150abe02da00dc0030096011a008c0750007019c0768047004600f4029806900ce006c044807d00a201642bc869700b616d404380470a5600ac03992d107f216c430d86b10d421bbc375844f09aa1f7400887e3014e1e2c76c86850b76076c115910f06aa004c02784d90c62000c205405b807a006c044804700a2016434b857900a601a4350852b00c2025403e86eb0d8220d4419883d1db21f843998087089e13543ee910f1e1e4ecc34283fd030606141a9830706aa1cac546832480a300f400d808900a601a4011852b005601cc2e3901280571a842cd8059202616d441f8ae9102e19dc9674023807a014c03480670dde006c044807d010a011c31a805b010e113c35a83bb25be0144011852b072201cc32b848d00561f9c05384bd00b20bfc1fa8b5480b7022c057803d00fa03240f780ee80a7019c089803d00fa019c0d581ef0732016c04381ab00a5016e0d5805a80cf011c01e801b00be01f41cd808d00ce0ab403686bb044a316464583bf03922fc2036c01b007a022402f869d00ce4c3442b880510b21e2c317808d006201f41cd80230c3601b42da901300b216dc03986b9081501b6295869d1e361b1c33c8697066e31fc02c83731f89019e009803d00360234018807d00be0e6c0448cc9097a01b401186bb044a31641db806680db14ac81e885b0e6215d2029c1810322014a033c0c900b70264818403d808e006c02d808d00ce) (ReplayFast.packedGroup 4 0x1de45e28016801700240029023249a001c00784ab012a47d2004c00520464104003800b001233e2005c2fb0e7e01b2004c007001e00140e580d91bf203540948025206604b413a4005800a00dc00380010069001601f8007071606440078537004215b495b85d300f207bc00283bf001202642134009864e050c17c8274800b0d24873870d000a050c0538a31016216ca003c007001a01f4005808b00120eec009808d003e0332009c01b001a001c03e800b011600240dd80f1011634d48bf801d02ca3acc0c78012803b065c98080b680370034003807d0016022c00481bb077604141e190971e9601e405b808d032d002600d8d3522fe42f4545808d003a04141e18f4b0662002418b86b90429007685e8cc9003a004c7598f4d00e1004e30d8012803b4c04038818e8037186c69a917f0296229c0af803f1d66063c54580cd0027173c73e80b88017003469a917f000e033c1d6800b069244143868f9d0506229c75980b524ae4f2c063400b801a3bd41d6800700fa443400e808d008a06dc0098007001a01f400e83ad221a023402281890372033c69a801b0052002c22c809e80530164053401b801a001c03e801d075a44340468045036e45fc83d8153005a10641c780bc80271bc435c8acd02720cd2006c013075a3bd4003838b0de2)) (q (ReplayFast.packedGroup 3 0x2400381ef000606446c480671cd1002600381ef011a18d40128b90800b001c0f786af000a005c3ed808e800b001c00282ef248e057437787db00d6002c0538519256e15b42638ac30ba6035401d4005800602cc3ab4003806e001c0c88007001e000c0f780210049000e0029275000a00240058007077e118401980050012001c00583bf08c20064001808d1b21000e00380028017001c37886ef00320efc5e38c3b0007038c00180488013001c007800500120f4c1dc856c8013002431c800520460bec8208263055a09dc003805b00163cdc9a1831b06520c54011872716122e541e3824102ea0bc43c787971d2a) (q (ReplayFast.packedGroup 2 0x6002800703de000c0058001001e00246f6400b81161bc41a4800b014a42f40298a21029a035a005c6f1001e109c0a0856a800b000c003800501160c4418686f1002a1fb4005910506c60174007400b80060014186808b000e0c4400a87ed03de00f2002c00703de0014005800d804a003a005c005022a) (ReplayFast.packedGroup 1 0x1100020014819800703de003400080030012002c914803080170024000800703de000c019802700a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29029 : (runProg 6 (evenMask 217) (s29029,get4 s29029 0) p29029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s29029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3743,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z859 u89 89),(R Z5130 u109 109),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1782,Z6382,Z1782,Z1782⟩,⟨(R u117 Z2748 117),(R Z7596 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4040 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,(R Z5561 u109 109),Z1098,Z1098⟩,⟨(R Z1974 u110 110),(R Z6686 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z4760 u78 78) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1221 120),(R Z5736 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2217,Z6972,Z2217,Z2217⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z615,(R (R Z4877 u78 78) u109 109),Z615,Z615⟩,⟨Z1514,(R Z6026 u64 64),Z1514,Z1514⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7304 u16 16) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),Z5182,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1822 4),Z6462,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),(R Z7666 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z248,Z4416,Z248,Z248⟩,⟨Z1122,(R (R Z5601 u96 96) u112 112),Z1122,Z1122⟩,⟨Z2013,(R Z6782 u16 16),Z2013,Z2013⟩,(R u57 Z3002 57)⟩,⟨⟨Z440,(R Z4782 u78 78),Z440,Z440⟩,⟨(R u91 Z1375 91),Z5814,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,(R Z7070 u16 16),Z2239,Z2239⟩,(R u120 Z3295 120)⟩,⟨⟨(R u46 Z662 46),(R Z4901 u78 78),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1563,(R Z6110 u16 16),Z1563,Z1563⟩,⟨Z2645,(R Z7418 u16 16),Z2645,Z2645⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u4 Z987 4),Z5257,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z6558 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),(R Z7762 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z291,Z4689,Z291,Z291⟩,⟨Z1158,(R Z5645 u96 96),Z1158,Z1158⟩,⟨Z2052,(R Z6855 u64 64),Z2052,Z2052⟩,(R Z3073 u64 64)⟩,⟨⟨(R u91 Z525 91),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1419 u27 27),(R Z5844 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u106 Z2284 106),(R Z7189 u16 16),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3359⟩,⟨⟨Z737,(R Z4982 u96 96),Z737,Z737⟩,⟨Z1607,(R Z6232 u64 64),Z1607,Z1607⟩,⟨Z2681,(R (R Z7441 u16 16) u47 47),Z2681,Z2681⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3977 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5305,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1929 46),(R Z6618 u47 47),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u120 Z2903 120)⟩,⟨⟨Z330,(R (R Z4738 u78 78) u96 96),Z330,Z330⟩,⟨Z1180,(R Z5688 u112 112),Z1180,Z1180⟩,⟨(R u106 Z2164 106),(R Z6917 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u68 Z580 68),(R Z4850 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,Z5962,Z1475,Z1475⟩,⟨Z2445,(R Z7247 u64 64),Z2445,Z2445⟩,Z3418⟩,⟨⟨Z753,(R Z5040 u112 112),Z753,Z753⟩,⟨Z1706,(R Z6318 u16 16),Z1706,Z1706⟩,⟨(R u53 Z2728 53),(R Z7477 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z888 u26 26),(R Z5157 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1790,Z6406,Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R Z7642 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4048 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,(R Z5566 u112 112),Z1104,Z1104⟩,⟨Z1984,(R (R Z6705 u47 47) u64 64),Z1984,Z1984⟩,(R u121 Z2936 121)⟩,⟨⟨Z384,(R Z4765 u78 78),Z384,Z384⟩,⟨(R u57 Z1254 57),Z5751,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,Z6992,Z2222,Z2222⟩,(R Z3237 u47 47)⟩,⟨⟨Z637,(R (R Z4882 u78 78) u109 109),Z637,Z637⟩,⟨(R Z1521 u26 26),(R Z6044 u16 16),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2581,Z7337,Z2581,Z2581⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z5222 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),(R Z6484 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R Z7681 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z253,Z4491,Z253,Z253⟩,⟨Z1127,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1127,Z1127⟩,⟨Z2020,(R Z6787 u16 16),Z2020,Z2020⟩,(R u121 Z3026 121)⟩,⟨⟨(R u90 Z469 90),(R Z4815 u78 78),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u91 Z1385 91),(R (R Z5820 u109 109) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2247,(R Z7075 u16 16),Z2247,Z2247⟩,Z3321⟩,⟨⟨(R u46 Z672 46),(R Z4914 u112 112),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1573,(R Z6158 u47 47),Z1573,Z1573⟩,⟨Z2649,(R Z7425 u16 16),Z2649,Z2649⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z5266,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z6568 u64 64),Z1871,Z1871⟩,⟨(R u120 Z2891 120),(R Z7790 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z304,Z4704,Z304,Z304⟩,⟨Z1163,(R Z5655 u109 109),Z1163,Z1163⟩,⟨(R u120 Z2062 120),(R Z6873 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u91 Z535 91),(R (R Z4835 u78 78) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5851 u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u46 Z2350 46),(R Z7193 u16 16),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3376⟩,⟨⟨Z741,(R Z4990 u96 96),Z741,Z741⟩,⟨(R Z1628 u64 64),Z6262,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u120 Z2697 120),(R Z7448 u16 16),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3996 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R (R Z5513 u96 96) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1939 46),(R Z6642 u47 47),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u4 Z335 4),(R (R Z4744 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1184,Z5697,Z1184,Z1184⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6935 u16 16),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4854 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1495 u89 89),Z5978,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7269 u47 47),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3425⟩,⟨⟨Z757,Z5055,Z757,Z757⟩,⟨(R Z1736 u42 42),(R (R Z6338 u16 16) u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),(R (R Z7482 u16 16) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z901 90),(R Z5167 u109 109),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1803,(R Z6440 u47 47),Z1803,Z1803⟩,⟨(R u53 Z2762 53),Z7646,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4116,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R Z5571 u112 112),Z1110,Z1110⟩,⟨(R Z2003 u47 47),(R Z6730 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4771 u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1331 90),(R Z5793 u109 109),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2226,(R Z7008 u64 64),Z2226,Z2226⟩,Z3247⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4887 u78 78) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u90 Z1544 90),Z6074,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2607 u122 122),(R Z7369 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z5234,Z970,Z970⟩,⟨(R u4 Z1837 4),Z6510,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z7717 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z270,Z4604,Z270,Z270⟩,⟨Z1135,(R (R Z5630 u96 96) u109 109),Z1135,Z1135⟩,⟨Z2024,(R (R Z6792 u16 16) u64 64),Z2024,Z2024⟩,(R u121 Z3036 121)⟩,⟨⟨Z500,(R Z4820 u78 78),Z500,Z500⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5829 u109 109),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2266 u42 42),(R (R Z7081 u16 16) u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3337⟩,⟨⟨Z719,(R Z4929 u109 109),Z719,Z719⟩,⟨Z1593,(R Z6176 u16 16),Z1593,Z1593⟩,⟨Z2661,(R Z7429 u16 16),Z2661,Z2661⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5286 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z6590 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2895 120),(R (R Z7831 u47 47) u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z310,Z4726,Z310,Z310⟩,⟨Z1169,(R Z5672 u109 109),Z1169,Z1169⟩,⟨(R Z2078 u112 112),Z6896,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3087⟩,⟨⟨(R u4 Z548 4),(R Z4840 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,Z5862,Z1450,Z1450⟩,⟨(R u46 Z2357 46),(R (R Z7201 u16 16) u64 64),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3385⟩,⟨⟨Z745,(R Z5022 u112 112),Z745,Z745⟩,⟨Z1659,(R Z6290 u64 64),Z1659,Z1659⟩,⟨(R u120 Z2705 120),(R Z7455 u16 16),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4008 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5524 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6654,Z1954,Z1954⟩,(R u120 Z2911 120)⟩,⟨⟨(R u4 Z347 4),(R Z4749 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1204 u56 56),(R Z5717 u109 109),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6941 u16 16),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z595,(R (R Z4868 u78 78) u109 109),Z595,Z595⟩,⟨(R Z1499 u89 89),Z5994,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2453 u109 109),(R (R Z7291 u47 47) u64 64),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3446⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5107 u109 109),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1746 106),(R (R Z6348 u16 16) u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2739 117),Z7506,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5172 u112 112),Z917,Z917⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7651 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4220,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,(R (R Z5590 u96 96) u109 109),Z1116,Z1116⟩,⟨Z2008,(R Z6749 u16 16),Z2008,Z2008⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4776 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z5799 u112 112),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2233,Z7041,Z2233,Z2233⟩,Z3260⟩,⟨⟨Z658,(R Z4893 u78 78),Z658,Z658⟩,⟨Z1556,(R Z6092 u47 47),Z1556,Z1556⟩,⟨Z2623,(R Z7400 u16 16),Z2623,Z2623⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z5245 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6534,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7740 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4632 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1153,(R (R Z5635 u96 96) u112 112),Z1153,Z1153⟩,⟨Z2028,(R Z6828 u64 64),Z2028,Z2028⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z517 u27 27),(R Z4825 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1413,(R Z5837 u109 109),Z1413,Z1413⟩,⟨(R u106 Z2272 106),(R Z7136 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3352⟩,⟨⟨Z733,(R Z4972 u112 112),Z733,Z733⟩,⟨(R u91 Z1597 91),Z6210,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2669,(R Z7435 u16 16),Z2669,Z2669⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3884,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1016 68),(R Z5295 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R Z6600 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2899 120)⟩,⟨⟨Z323,Z4731,Z323,Z323⟩,⟨Z1176,(R Z5684 u109 109),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6910,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3097⟩,⟨⟨(R u4 Z561 4),(R Z4844 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z5872,Z1469,Z1469⟩,⟨(R u46 Z2364 46),(R Z7224 u47 47),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3412⟩,⟨⟨Z749,(R Z5034 u109 109),Z749,Z749⟩,⟨(R u65 Z1692 65),(R Z6306 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2721 53),(R (R Z7465 u16 16) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4024 u78 78) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R Z5551 u109 109),Z1087,Z1087⟩,⟨Z1969,(R Z6672 u64 64),Z1969,Z1969⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z4755 u78 78) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R Z5730 u109 109),Z1211,Z1211⟩,⟨(R Z2212 u47 47),Z6959,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z605,(R Z4873 u78 78),Z605,Z605⟩,⟨Z1504,Z6010,Z1504,Z1504⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7297 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩,⟨⟨(R u1 Z814 1),(R (R Z5119 u96 96) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u117 Z2743 117),Z7568,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5131 u112 112),Z864,Z864⟩,⟨Z1787,Z6394,Z1787,Z1787⟩,⟨(R u117 Z2749 117),(R Z7602 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4041 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,(R Z5563 u109 109),Z1100,Z1100⟩,⟨(R Z1975 u110 110),(R Z6688 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4761 u78 78) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1224 120),(R Z5737 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2219,(R Z6979 u47 47),Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨Z618,(R (R Z4878 u78 78) u109 109),Z618,Z618⟩,⟨Z1515,Z6030,Z1515,Z1515⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7306 u16 16) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z945 91),Z5186,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1825 4),Z6470,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R Z7672 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z249,(R Z4464 u96 96),Z249,Z249⟩,⟨Z1124,(R (R Z5617 u96 96) u109 109),Z1124,Z1124⟩,⟨Z2014,(R Z6783 u16 16),Z2014,Z2014⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z462 u42 42),(R Z4783 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1376 91),Z5815,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2240,(R Z7071 u16 16),Z2240,Z2240⟩,(R u120 Z3301 120)⟩,⟨⟨Z669,(R Z4902 u78 78),Z669,Z669⟩,⟨Z1567,Z6138,Z1567,Z1567⟩,⟨Z2646,(R (R Z7420 u16 16) u47 47),Z2646,Z2646⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z5260 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z6560 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R (R Z7767 u47 47) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z301,Z4690,Z301,Z301⟩,⟨Z1160,(R Z5646 u96 96),Z1160,Z1160⟩,⟨(R Z2053 u56 56),(R Z6860 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1420 u26 26),(R Z5845 u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2293 u112 112),(R Z7190 u16 16),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3372⟩,⟨⟨Z738,(R (R Z4983 u96 96) u109 109),Z738,Z738⟩,⟨Z1608,(R Z6234 u16 16),Z1608,Z1608⟩,⟨(R Z2689 u56 56),(R (R Z7443 u16 16) u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3980 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),Z5310,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1933 46),Z6622,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u120 Z2904 120)⟩,⟨⟨Z332,(R Z4739 u78 78),Z332,Z332⟩,⟨Z1181,(R Z5690 u112 112),Z1181,Z1181⟩,⟨(R u106 Z2166 106),Z6920,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u68 Z581 68),(R (R Z4851 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨Z2446,(R Z7254 u47 47),Z2446,Z2446⟩,Z3420⟩,⟨⟨Z754,(R Z5041 u112 112),Z754,Z754⟩,⟨Z1712,(R Z6322 u16 16),Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R (R Z7478 u16 16) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z891,(R Z5158 u112 112),Z891,Z891⟩,⟨Z1796,Z6418,Z1796,Z1796⟩,⟨(R u53 Z2758 53),Z7643,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4092 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R Z5567 u112 112),Z1105,Z1105⟩,⟨Z1990,(R (R Z6708 u47 47) u64 64),Z1990,Z1990⟩,(R u121 Z2937 121)⟩,⟨⟨Z387,(R Z4766 u78 78),Z387,Z387⟩,⟨(R u90 Z1325 90),Z5752,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2223,(R Z7000 u64 64),Z2223,Z2223⟩,Z3243⟩,⟨⟨Z639,(R (R Z4883 u78 78) u112 112),Z639,Z639⟩,⟨(R u90 Z1531 90),Z6050,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2582,(R Z7342 u64 64),Z2582,Z2582⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),Z5223,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z6486,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z254,Z4520,Z254,Z254⟩,⟨Z1128,(R (R Z5626 u96 96) u109 109),Z1128,Z1128⟩,⟨Z2021,(R Z6788 u16 16),Z2021,Z2021⟩,(R u121 Z3027 121)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4817 u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u91 Z1386 91),(R (R Z5821 u109 109) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,(R Z7076 u16 16),Z2248,Z2248⟩,Z3323⟩,⟨⟨Z705,Z4920,Z705,Z705⟩,⟨(R u91 Z1590 91),(R Z6160 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,(R Z7426 u16 16),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5278 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6570,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2892 120),(R (R Z7795 u47 47) u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z306,Z4706,Z306,Z306⟩,⟨Z1165,(R Z5656 u112 112),Z1165,Z1165⟩,⟨(R u120 Z2066 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3083⟩,⟨⟨(R u91 Z538 91),(R (R Z4836 u78 78) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1429 91),(R Z5852 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2351 46),(R Z7196 u16 16),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3380⟩,⟨⟨Z742,(R Z4994 u109 109),Z742,Z742⟩,⟨(R (R Z1629 u16 16) u64 64),Z6266,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2699 120),(R (R Z7450 u16 16) u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4000 u78 78) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R (R Z5514 u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1942 46),(R Z6644 u47 47),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u4 Z340 4),(R Z4745 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1193,Z5701,Z1193,Z1193⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6936 u16 16),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z4856 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1496 u89 89),Z5982,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7275 u47 47),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3427⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5056,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1738 u42 42),(R (R Z6340 u16 16) u47 47),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2736 53),(R (R Z7486 u16 16) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z905 90),(R Z5169 u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1808,Z6442,Z1808,Z1808⟩,⟨(R u53 Z2763 53),Z7647,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4143,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,Z5576,Z1113,Z1113⟩,⟨Z2004,Z6731,Z2004,Z2004⟩,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4772 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5794 u109 109),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2228,Z7017,Z2228,Z2228⟩,Z3256⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4888 u78 78) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6078,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2608 u122 122),(R (R Z7396 u47 47) u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z5235 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z6522 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7726 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4621 u109 109) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,(R (R Z5631 u96 96) u109 109),Z1137,Z1137⟩,⟨Z2025,Z6798,Z2025,Z2025⟩,(R u121 Z3037 121)⟩,⟨⟨Z506,(R Z4821 u78 78),Z506,Z506⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5831 u109 109),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2268 u42 42),Z7102,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3339⟩,⟨⟨Z722,(R Z4930 u112 112),Z722,Z722⟩,⟨Z1594,Z6194,Z1594,Z1594⟩,⟨Z2665,(R (R Z7431 u16 16) u47 47),Z2665,Z2665⟩,Z3618⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3881,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1012 68),(R Z5289 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z6592 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2896 120),(R (R Z7847 u47 47) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z315,Z4728,Z315,Z315⟩,⟨Z1172,(R Z5673 u112 112),Z1172,Z1172⟩,⟨Z2083,(R Z6902 u16 16),Z2083,Z2083⟩,Z3088⟩,⟨⟨(R u4 Z554 4),(R (R Z4841 u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1453,Z5866,Z1453,Z1453⟩,⟨(R u46 Z2358 46),(R Z7212 u47 47),(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3386⟩,⟨⟨Z746,(R (R Z5029 u109 109) u112 112),Z746,Z746⟩,⟨(R u1 Z1663 1),(R Z6294 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2709 120),(R Z7456 u16 16),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4020 u78 78) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5525 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,(R Z6662 u47 47),Z1957,Z1957⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z353 4),(R Z4750 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1206 u56 56),Z5723,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2189,(R (R Z6943 u16 16) u47 47),Z2189,Z2189⟩,Z3158⟩,⟨⟨Z599,(R (R Z4869 u78 78) u112 112),Z599,Z599⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R u46 Z2465 46),(R Z7294 u16 16),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3467⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5108 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u106 Z1749 106),Z6350,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2740 117),(R Z7511 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R Z5175 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1816,Z6454,Z1816,Z1816⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7655,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4236,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,(R (R Z5591 u96 96) u112 112),Z1118,Z1118⟩,⟨Z2010,(R Z6761 u47 47),Z2010,Z2010⟩,Z2999⟩,⟨⟨(R u65 Z428 65),(R (R Z4777 u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R Z5800 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,(R Z7050 u47 47),Z2235,Z2235⟩,Z3263⟩,⟨⟨(R u46 Z659 46),(R Z4895 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1557,Z6094,Z1557,Z1557⟩,⟨Z2634,(R (R Z7408 u16 16) u47 47),Z2634,Z2634⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z5246 u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6536,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),(R Z7747 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4656 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1155,(R (R Z5636 u96 96) u112 112),Z1155,Z1155⟩,⟨Z2029,(R Z6847 u64 64),Z2029,Z2029⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z518 u27 27),(R (R Z4826 u78 78) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5840 u112 112),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2276,(R Z7144 u64 64),Z2276,Z2276⟩,Z3353⟩,⟨⟨Z734,Z4973,Z734,Z734⟩,⟨(R u91 Z1598 91),(R Z6222 u47 47),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2670,(R Z7437 u16 16),Z2670,Z2670⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,(R Z5296 u112 112),Z1023,Z1023⟩,⟨(R Z1919 u109 109),Z6602,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u120 Z2900 120)⟩,⟨⟨Z327,Z4732,Z327,Z327⟩,⟨Z1177,(R Z5685 u109 109),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6912,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3098⟩,⟨⟨(R u4 Z566 4),(R Z4846 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,(R Z5895 u16 16),Z1470,Z1470⟩,⟨(R u46 Z2368 46),Z7228,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3413⟩,⟨⟨Z750,(R Z5035 u109 109),Z750,Z750⟩,⟨(R u65 Z1698 65),(R Z6310 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),(R (R Z7471 u16 16) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4025 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z5552 u112 112),Z1088,Z1088⟩,⟨(R Z1971 u110 110),(R Z6678 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z367 68),(R Z4756 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1212 120),(R Z5731 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2213,Z6961,Z2213,Z2213⟩,(R Z3206 u122 122)⟩,⟨⟨Z607,(R Z4874 u78 78),Z607,Z607⟩,⟨Z1508,(R Z6018 u47 47),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7298 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩,⟨⟨(R u65 Z840 65),(R (R Z5120 u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,⟨(R u117 Z2744 117),(R Z7575 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z885 u26 26),Z5137,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1788,(R Z6398 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2750 117),(R Z7604 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4043 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1101,(R Z5564 u109 109),Z1101,Z1101⟩,⟨(R Z1976 u110 110),(R Z6702 u47 47),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z378 68),(R Z4762 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),Z5745,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2220,(R Z6981 u64 64),Z2220,Z2220⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z619,(R (R Z4880 u78 78) u109 109),Z619,Z619⟩,⟨Z1516,Z6034,Z1516,Z1516⟩,⟨Z2560,Z7307,Z2560,Z2560⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z948 91),Z5191,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),Z6474,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2789 117),(R Z7677 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z250,(R Z4466 u96 96),Z250,Z250⟩,⟨Z1125,(R (R Z5618 u96 96) u112 112),Z1125,Z1125⟩,⟨Z2016,(R Z6784 u16 16),Z2016,Z2016⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4813 u78 78) u96 96),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u91 Z1377 91),(R (R Z5817 u109 109) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2241,(R Z7072 u16 16),Z2241,Z2241⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u46 Z670 46),(R Z4903 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1568,Z6142,Z1568,Z1568⟩,⟨Z2647,(R Z7423 u16 16),Z2647,Z2647⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z5261 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6562,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),(R Z7768 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z302,Z4691,Z302,Z302⟩,⟨Z1161,(R Z5651 u96 96),Z1161,Z1161⟩,⟨(R Z2055 u56 56),(R Z6862 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u91 Z531 91),(R (R Z4832 u78 78) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5846 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u46 Z2304 46),(R Z7191 u16 16),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3373⟩,⟨⟨Z739,(R (R Z4984 u96 96) u112 112),Z739,Z739⟩,⟨Z1611,(R Z6236 u16 16),Z1611,Z1611⟩,⟨(R Z2691 u56 56),(R Z7446 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3984 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z5312,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1935 46),(R Z6626 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u120 Z2905 120)⟩,⟨⟨Z333,(R Z4742 u78 78),Z333,Z333⟩,⟨Z1182,(R Z5691 u112 112),Z1182,Z1182⟩,⟨(R u106 Z2171 106),(R Z6933 u16 16),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z4852 u78 78) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,(R Z5970 u16 16),Z1481,Z1481⟩,⟨Z2447,(R Z7256 u64 64),Z2447,Z2447⟩,Z3422⟩,⟨⟨Z755,Z5046,Z755,Z755⟩,⟨(R Z1734 u42 42),(R Z6326 u16 16),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R (R Z7480 u16 16) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R (R Z5165 u109 109) u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1797,Z6426,Z1797,Z1797⟩,⟨(R u53 Z2760 53),Z7644,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4096 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,(R Z5569 u112 112),Z1107,Z1107⟩,⟨(R Z1998 u47 47),(R Z6710 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),(R Z4767 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1326 90),(R (R Z5789 u109 109) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2224,Z7004,Z2224,Z2224⟩,Z3244⟩,⟨⟨(R Z646 u78 78),(R (R Z4884 u78 78) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u90 Z1533 90),Z6054,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2599,(R Z7359 u47 47),Z2599,Z2599⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R Z5227 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),(R Z6492 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),(R Z7687 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z257,(R Z4528 u112 112),Z257,Z257⟩,⟨Z1129,(R (R Z5627 u96 96) u109 109),Z1129,Z1129⟩,⟨Z2022,(R (R Z6790 u16 16) u47 47),Z2022,Z2022⟩,(R u121 Z3028 121)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4818 u78 78) u109 109),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5822 u109 109) u112 112),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2259,(R (R Z7079 u16 16) u47 47),Z2259,Z2259⟩,Z3327⟩,⟨⟨Z716,Z4923,Z716,Z716⟩,⟨(R u91 Z1591 91),Z6162,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2659,(R Z7427 u16 16),Z2659,Z2659⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z5283,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),Z6574,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u120 Z2893 120),(R Z7805 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z307,Z4708,Z307,Z307⟩,⟨Z1166,Z5660,Z1166,Z1166⟩,⟨(R u120 Z2068 120),Z6884,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3084⟩,⟨⟨Z541,(R (R Z4837 u78 78) u96 96),Z541,Z541⟩,⟨(R u91 Z1430 91),Z5856,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2352 46),(R Z7197 u16 16),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3382⟩,⟨⟨Z743,(R Z4995 u112 112),Z743,Z743⟩,⟨(R (R Z1630 u16 16) u64 64),Z6270,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u120 Z2703 120),(R (R Z7452 u16 16) u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4001 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z5519 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1944 46),(R Z6650 u64 64),(R u46 Z1944 46),(R u46 Z1944 46)⟩,(R u120 Z2909 120)⟩,⟨⟨(R u4 Z341 4),(R Z4746 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1196,Z5706,Z1196,Z1196⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6937 u16 16),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z590 68),(R Z4857 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z5986,Z1497,Z1497⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7280 u47 47),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3428⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5072,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u106 Z1743 106),(R Z6342 u16 16),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2737 117),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R Z5170 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1813,(R Z6446 u64 64),Z1813,Z1813⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7649 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4167,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,Z5585,Z1114,Z1114⟩,⟨Z2005,(R Z6733 u16 16),Z2005,Z2005⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R Z4773 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5795 u109 109),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2230,(R (R Z7035 u47 47) u64 64),Z2230,Z2230⟩,Z3258⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4891 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R Z2611 u122 122),(R Z7398 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5239 u96 96) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z6524 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7731 u47 47) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4623 u109 109) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R (R Z5632 u96 96) u112 112),Z1146,Z1146⟩,⟨Z2026,Z6819,Z2026,Z2026⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z514 u27 27),(R Z4823 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5835 u109 109),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u106 Z2270 106),Z7108,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3341⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4936,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1595,Z6202,Z1595,Z1595⟩,⟨Z2666,(R Z7432 u16 16),Z2666,Z2666⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z5290 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z6594,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 Z2897 120)⟩,⟨⟨Z317,Z4729,Z317,Z317⟩,⟨Z1174,(R (R Z5680 u109 109) u112 112),Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z6903,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3095⟩,⟨⟨(R u4 Z555 4),(R (R Z4842 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1459,Z5867,Z1459,Z1459⟩,⟨(R u46 Z2362 46),Z7220,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3388⟩,⟨⟨Z747,(R Z5030 u109 109),Z747,Z747⟩,⟨(R u1 Z1672 1),(R Z6298 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2710 120),(R (R Z7458 u16 16) u47 47),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4021 u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1070,Z5529,Z1070,Z1070⟩,⟨Z1963,(R Z6664 u47 47),Z1963,Z1963⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z361 68),(R Z4751 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u56 56),(R (R Z5725 u109 109) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,(R (R Z6945 u16 16) u64 64),Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨Z602,(R Z4870 u78 78),Z602,Z602⟩,⟨Z1502,Z6002,Z1502,Z1502⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z7295 u16 16),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,Z3488⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5113,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1755 106),Z6354,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2741 117),(R Z7530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5176 u112 112),Z940,Z940⟩,⟨Z1817,Z6456,Z1817,Z1817⟩,⟨(R u117 Z2785 117),(R Z7657 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z225,Z4248,Z225,Z225⟩,⟨Z1119,(R Z5597 u96 96),Z1119,Z1119⟩,⟨Z2011,(R Z6764 u16 16),Z2011,Z2011⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z431 65),(R Z4778 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),(R Z5801 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2237,(R Z7053 u16 16),Z2237,Z2237⟩,Z3291⟩,⟨⟨Z660,(R Z4896 u78 78),Z660,Z660⟩,⟨Z1561,(R Z6098 u64 64),Z1561,Z1561⟩,⟨Z2635,(R Z7411 u16 16),Z2635,Z2635⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3864,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z5250 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6538,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),(R Z7753 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4668 u112 112),Z281,Z281⟩,⟨Z1156,(R (R Z5637 u96 96) u112 112),Z1156,Z1156⟩,⟨Z2030,Z6850,Z2030,Z2030⟩,Z3052⟩,⟨⟨(R u91 Z522 91),(R (R Z4827 u78 78) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1416 u26 26) u27 27),(R Z5841 u112 112),(R (R Z1416 u26 26) u27 27),(R (R Z1416 u26 26) u27 27)⟩,⟨Z2278,(R (R Z7171 u47 47) u64 64),Z2278,Z2278⟩,Z3355⟩,⟨⟨Z735,Z4977,Z735,Z735⟩,⟨Z1599,(R Z6224 u47 47),Z1599,Z1599⟩,⟨Z2674,(R Z7438 u16 16),Z2674,Z2674⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z5297 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,(R u120 Z2901 120)⟩,⟨⟨Z328,(R Z4734 u78 78),Z328,Z328⟩,⟨Z1178,(R Z5686 u109 109),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6914 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3099 u122 122)⟩,⟨⟨(R u68 Z574 68),(R Z4847 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,Z5954,Z1471,Z1471⟩,⟨(R u46 (R Z2369 u42 42) 46),(R Z7235 u47 47),(R u46 (R Z2369 u42 42) 46),(R u46 (R Z2369 u42 42) 46)⟩,Z3415⟩,⟨⟨Z751,(R Z5036 u112 112),Z751,Z751⟩,⟨(R u65 Z1700 65),(R Z6312 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),(R (R Z7473 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4027 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5559 u109 109) u112 112),Z1090,Z1090⟩,⟨(R Z1972 u110 110),(R Z6680 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z371 68),(R Z4757 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1215 120),(R Z5733 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2215 u47 47),(R Z6968 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z609,(R Z4875 u78 78),Z609,Z609⟩,⟨Z1509,(R Z6020 u47 47),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7301 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3496⟩,⟨⟨(R u65 Z843 65),(R Z5125 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1776,Z6374,Z1776,Z1776⟩,⟨(R u117 Z2745 117),(R Z7577 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,(R Z5140 u109 109),Z887,Z887⟩,⟨Z1789,Z6402,Z1789,Z1789⟩,⟨(R u117 Z2751 117),Z7633,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4044 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,(R Z5565 u109 109),Z1103,Z1103⟩,⟨Z1977,(R Z6704 u47 47),Z1977,Z1977⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z379 68),(R Z4763 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),Z5750,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2221,Z6986,Z2221,Z2221⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z621,(R (R Z4881 u78 78) u109 109),Z621,Z621⟩,⟨Z1520,(R Z6042 u16 16),Z1520,Z1520⟩,⟨Z2576,Z7333,Z2576,Z2576⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z952 91),Z5192,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),(R Z6482 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R Z7679 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z251,(R Z4468 u96 96),Z251,Z251⟩,⟨Z1126,(R Z5622 u96 96),Z1126,Z1126⟩,⟨Z2018,(R Z6786 u16 16),Z2018,Z2018⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4814 u78 78),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u91 Z1384 91),(R (R Z5818 u109 109) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,(R Z7073 u16 16),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u46 Z671 46),(R Z4913 u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1569,Z6146,Z1569,Z1569⟩,⟨Z2648,(R Z7424 u16 16),Z2648,Z2648⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z5263,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z6566 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2890 120),(R Z7788 u47 47),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z303,Z4692,Z303,Z303⟩,⟨Z1162,(R Z5652 u96 96),Z1162,Z1162⟩,⟨(R u120 Z2059 120),(R Z6871 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3077 u64 64)⟩,⟨⟨Z532,(R (R Z4833 u78 78) u96 96),Z532,Z532⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5850 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R Z2321 u47 47),(R Z7192 u16 16),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3375⟩,⟨⟨Z740,(R Z4988 u96 96),Z740,Z740⟩,⟨Z1617,Z6260,Z1617,Z1617⟩,⟨(R u120 Z2693 120),(R Z7447 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3993 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z5509 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6630,Z1937,Z1937⟩,(R u120 Z2906 120)⟩,⟨⟨Z334,(R (R Z4743 u78 78) u109 109),Z334,Z334⟩,⟨Z1183,(R Z5692 u112 112),Z1183,Z1183⟩,⟨(R u106 Z2177 106),(R Z6934 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z586 68),(R Z4853 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z5974,Z1487,Z1487⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7262 u47 47),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3424⟩,⟨⟨Z756,Z5049,Z756,Z756⟩,⟨Z1735,(R Z6330 u16 16),Z1735,Z1735⟩,⟨(R u53 Z2732 53),(R Z7481 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R Z5166 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1799,Z6430,Z1799,Z1799⟩,⟨(R u53 Z2761 53),Z7645,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4104,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R Z5570 u112 112),Z1108,Z1108⟩,⟨(R Z2001 u47 47),(R Z6716 u16 16),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),(R Z4770 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1328 90),(R Z5790 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2225,(R Z7006 u47 47),Z2225,Z2225⟩,Z3245⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4886 u78 78) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1535,Z6070,Z1535,Z1535⟩,⟨Z2602,(R Z7361 u64 64),Z2602,Z2602⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R Z5228 u112 112),Z966,Z966⟩,⟨(R u4 Z1836 4),Z6502,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),(R Z7696 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z264,(R Z4596 u112 112),Z264,Z264⟩,⟨Z1134,(R (R Z5629 u96 96) u109 109),Z1134,Z1134⟩,⟨Z2023,(R Z6791 u16 16),Z2023,Z2023⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z493,(R (R Z4819 u78 78) u112 112),Z493,Z493⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5827 u109 109),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2264 u42 42),(R Z7080 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3331⟩,⟨⟨Z717,(R Z4924 u96 96),Z717,Z717⟩,⟨(R u91 Z1592 91),(R Z6174 u16 16),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,(R Z7428 u16 16),Z2660,Z2660⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5285 u109 109) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z6578,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2894 120),(R Z7807 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z309,Z4724,Z309,Z309⟩,⟨Z1167,Z5661,Z1167,Z1167⟩,⟨(R u120 Z2072 120),(R Z6886 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3086⟩,⟨⟨Z546,(R Z4838 u78 78),Z546,Z546⟩,⟨Z1447,Z5861,Z1447,Z1447⟩,⟨(R u46 Z2356 46),(R (R Z7199 u16 16) u47 47),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3384⟩,⟨⟨Z744,Z5000,Z744,Z744⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6284 u47 47),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u120 Z2704 120),(R Z7454 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4004 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z5520 u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1951,(R Z6652 u64 64),Z1951,Z1951⟩,(R u120 Z2910 120)⟩,⟨⟨(R u4 Z346 4),(R Z4748 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1203,Z5707,Z1203,Z1203⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6940 u16 16),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z592 68),(R Z4858 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1498 u89 89),Z5990,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2452 u112 112),(R Z7290 u47 47),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3430⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5102 u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1744,(R (R Z6346 u16 16) u64 64),Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z7502,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,(R Z5171 u109 109),Z913,Z913⟩,⟨Z1814,(R Z6448 u64 64),Z1814,Z1814⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7650,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4186,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,Z5586,Z1115,Z1115⟩,⟨Z2007,Z6739,Z2007,Z2007⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z422 65),(R Z4775 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5797 u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2232,(R Z7038 u16 16),Z2232,Z2232⟩,Z3259⟩,⟨⟨Z657,(R Z4892 u78 78),Z657,Z657⟩,⟨Z1555,(R Z6090 u47 47),Z1555,Z1555⟩,⟨Z2613,(R Z7399 u16 16),Z2613,Z2613⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5240 u96 96) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z6530 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7736,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z277,(R (R Z4624 u109 109) u112 112),Z277,Z277⟩,⟨Z1151,(R (R Z5633 u96 96) u112 112),Z1151,Z1151⟩,⟨Z2027,Z6820,Z2027,Z2027⟩,(R u121 Z3039 121)⟩,⟨⟨Z515,(R Z4824 u78 78),Z515,Z515⟩,⟨Z1394,(R Z5836 u109 109),Z1394,Z1394⟩,⟨(R u106 Z2271 106),(R Z7117 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3351⟩,⟨⟨Z732,(R Z4966 u96 96),Z732,Z732⟩,⟨(R u91 Z1596 91),Z6206,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2668,(R (R Z7433 u16 16) u64 64),Z2668,Z2668⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R Z5291 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R Z6598 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2898 120)⟩,⟨⟨Z322,Z4730,Z322,Z322⟩,⟨Z1175,(R Z5681 u109 109),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6905,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3096⟩,⟨⟨(R u4 Z560 4),(R Z4843 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1464,Z5868,Z1464,Z1464⟩,⟨(R u46 Z2363 46),Z7222,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3390⟩,⟨⟨Z748,(R Z5033 u109 109),Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z6302 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2716,(R (R Z7460 u16 16) u64 64),Z2716,Z2716⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4023 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R Z5535 u112 112),Z1076,Z1076⟩,⟨Z1966,Z6666,Z1966,Z1966⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z365 68),(R Z4754 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1208 u56 56),(R Z5729 u109 109),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2210 u47 47),Z6946,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3199⟩,⟨⟨Z603,(R Z4871 u78 78),Z603,Z603⟩,⟨Z1503,Z6006,Z1503,Z1503⟩,⟨Z2507,(R Z7296 u16 16),Z2507,Z2507⟩,Z3489⟩,⟨⟨Z811,Z5114,Z811,Z811⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u117 Z2742 117),(R Z7538 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R Z5177 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1818,Z6457,Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R Z7659 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z228,(R Z4396 u112 112),Z228,Z228⟩,⟨Z1121,(R (R Z5600 u96 96) u109 109),Z1121,Z1121⟩,⟨Z2012,(R Z6781 u16 16),Z2012,Z2012⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z436 u89 89),(R Z4781 u78 78),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1374 91),Z5809,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2238,(R Z7065 u47 47),Z2238,Z2238⟩,(R u120 Z3292 120)⟩,⟨⟨(R u46 Z661 46),(R Z4897 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1562,(R Z6100 u64 64),Z1562,Z1562⟩,⟨Z2639,(R Z7417 u16 16),Z2639,Z2639⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z5251 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z6546,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R Z7758 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z290,Z4676,Z290,Z290⟩,⟨Z1157,(R Z5642 u96 96),Z1157,Z1157⟩,⟨Z2032,Z6851,Z2032,Z2032⟩,Z3072⟩,⟨⟨Z523,(R (R Z4829 u78 78) u96 96),Z523,Z523⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5842 u112 112),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u106 Z2282 106),(R Z7173 u16 16),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3357⟩,⟨⟨Z736,Z4978,Z736,Z736⟩,⟨(R Z1603 u96 96),Z6226,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2675,(R Z7439 u16 16),Z2675,Z2675⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3976 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z5302,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1926 46),Z6610,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u120 Z2902 120)⟩,⟨⟨Z329,(R Z4737 u78 78),Z329,Z329⟩,⟨Z1179,(R Z5687 u112 112),Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z6915,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3100 u122 122)⟩,⟨⟨(R u68 Z577 68),(R Z4848 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,Z5958,Z1473,Z1473⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z7237 u64 64),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3417⟩,⟨⟨Z752,(R Z5039 u112 112),Z752,Z752⟩,⟨(R u65 Z1703 65),(R Z6314 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2726 53),(R (R Z7476 u16 16) u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,(R Z5560 u109 109),Z1093,Z1093⟩,⟨Z1973,Z6682,Z1973,Z1973⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z372 68),(R Z4759 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1218 120),(R Z5735 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2216,(R Z6970 u64 64),Z2216,Z2216⟩,Z3211⟩,⟨⟨Z612,(R (R (R Z4876 u78 78) u109 109) u112 112),Z612,Z612⟩,⟨Z1510,Z6022,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7302 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩,⟨⟨(R u65 Z849 65),(R Z5126 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z6378,Z1779,Z1779⟩,⟨(R u117 Z2747 117),Z7588,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29029 ok29029)
