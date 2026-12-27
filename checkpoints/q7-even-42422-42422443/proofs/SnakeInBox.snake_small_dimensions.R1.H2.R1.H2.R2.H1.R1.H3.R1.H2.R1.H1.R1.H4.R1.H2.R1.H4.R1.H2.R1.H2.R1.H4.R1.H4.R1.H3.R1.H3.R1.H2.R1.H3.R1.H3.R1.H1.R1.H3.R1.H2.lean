import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21283 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 119855827861582) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 14630748250) (lf 15637749925) (lf 15637749925)) (node (lf 48933972254741) (lf 675618013457858574) (lf 48933972254741) (lf 48933972254741)) (lf 115457101795695841518534718)) (node (node (lf 10403029131) (lf 837764093925867564) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 126452293746788) (lf 11879686289) (lf 11879686289)) (node (lf 121510733439131) (lf 792714901499150356) (lf 121510733439131) (lf 121510733439131)) (lf 3506491)) (node (node (lf 3691192343) (lf 95665968250926) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 1022431474689376278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129454243913) (lf 7969885235038023893014) (lf 62129454243913) (lf 62129454243913)) (lf 3408249)) (node (node (lf 6375530511) (lf 116555749425206) (lf 6375530511) (lf 6375530511)) (node (lf 7047028807) (lf 1022431477373730878) (lf 7047028807) (lf 7047028807)) (node (lf 974947) (lf 999917870841004064) (lf 974947) (lf 974947)) (lf 98964972961844))) (node (node (node (lf 1597579) (lf 981902375437156438) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 981901273039798350) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587207) (lf 792711602964267022) (lf 48934106587207) (lf 48934106587207)) (lf 3178765)) (node (node (lf 95667109314694) (lf 954857685714108460) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538930286643) (lf 1022395190134030348) (lf 33538930286643) (lf 33538930286643)) (node (lf 6376087639) (lf 7674674278363839266836) (lf 6376087639) (lf 6376087639)) (lf 3260743)) (node (node (lf 5972893717) (lf 837768495059386420) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 124805710135328) (lf 4228341815) (lf 4228341815)) (node (lf 909421) (lf 7674638252865355120666) (lf 909421) (lf 909421)) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1044959922079203408) (lf 15638143177) (lf 15638143177)) (node (lf 2056371) (lf 8560118003799113007142) (lf 2056371) (lf 2056371)) (lf 9060515894))) (node (node (node (lf 319495) (lf 7517011973) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 981901275053113428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 7969786151448175050766) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 14026940557) (lf 810743598894448686) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1022401787338113038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810649) (lf 738672804677025814) (lf 1810649) (lf 1810649)) (lf 3391835)) (node (node (lf 14698111123) (lf 981883682867068980) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 124805576097828) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 936839987327189024) (lf 1958091) (lf 1958091)) (lf 954857684640038917)) (node (node (lf 1368103) (lf 102263037919290) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 747674506507845644) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8191210149419573297200) (lf 2023543) (lf 2023543)) (lf 102263642112058))) (node (node (node (lf 1253511) (lf 9060728956) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 117656200708182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900403601361141784) (lf 8117459183229922230286) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3457327)) (node (node (lf 12013756563) (lf 11677958190) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1022407285298987028) (lf 66524279136309) (lf 66524279136309)) (node (lf 108203214782563847118798918) (lf 7969786155846221561878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342697)) (node (node (lf 2214813719) (lf 102261292744758) (lf 2214813719) (lf 2214813719)) (node (lf 56630151012419) (lf 138000520937520) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584211023) (lf 122052099407904) (lf 7584211023) (lf 7584211023)) (lf 95666572230702)) (node (node (lf 2751782949) (lf 119860995244116) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 855760899175579660) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466033208) (lf 8560226106682844512324) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 15436144742)))) (node (node (node (node (lf 548875) (lf 9060728910) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 983140) (lf 1400875) (lf 1400875)) (node (lf 134705007239381) (lf 7969669057857863204878) (lf 134705007239381) (lf 134705007239381)) (lf 3260675)) (node (node (lf 9887652990688889487364) (lf 119858310889516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 8456700004) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 936830091722489876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244349)) (node (node (lf 84023517546404981246148614) (lf 837768490630168628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078618) (lf 1044959918186889238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454227529) (lf 8191327228716233981974) (lf 62129454227529) (lf 62129454227529)) (lf 3187075)) (node (node (lf 10551960982613844508686) (lf 119855089664054) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5973352521) (lf 1022425980218163268) (lf 5973352521) (lf 5973352521)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059)) (lf 98964502642695))) (node (node (node (lf 7158066364012550996100) (lf 117656804851798) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 119853479051342) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106488855) (lf 891790796242812942) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 3288473615) (lf 981879284283686956) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 1022407284762116108) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364418639) (lf 8560145015501272629268) (lf 69825364418639) (lf 69825364418639)) (lf 3244369)) (node (node (lf 10268893333) (lf 117659824472116) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 15234203680) (lf 4228309039) (lf 4228309039)) (node (lf 909411) (lf 8191291202118238208026) (lf 909411) (lf 909411)) (lf 1105925)) (node (node (lf 55528894341157) (lf 12483166266) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 1022439175968505948) (lf 6107521035) (lf 6107521035)) (node (lf 9224480056518695862450) (lf 8560118009296671146032) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9060712502))) (node (node (node (lf 1368199) (lf 126452897874022) (lf 1368199) (lf 1368199)) (node (lf 26941189349415) (lf 116556554862676) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191327264458147414166) (lf 8560117990604973473806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173)) (node (node (lf 1543675923) (lf 95665967775790) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 1022408384407977998) (lf 31339772796951) (lf 31339772796951)) (node (lf 1859683) (lf 855766396733489174) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 120409073868947) (lf 98964368818228) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 1022435873675477028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 855780690384781344) (lf 1663147) (lf 1663147)) (lf 963864887317676076)) (node (node (lf 88858040197222780681601030) (lf 102263038083130) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513271052884049936) (lf 936825693675978764) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8121147447) (lf 8191345261806441168952) (lf 8121147447) (lf 8121147447)) (lf 14228168788))) (node (node (node (lf 1384581) (lf 98967589650476) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 117656200806486) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 8191327224318187470862) (lf 14564368585) (lf 14564368585)) (lf 3260721)) (node (node (lf 10182836929063844724740) (lf 95665028448302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 1022421578950361108) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135805324288167) (lf 7969822184643240591382) (lf 135805324288167) (lf 135805324288167)) (lf 3285391)) (node (node (lf 2214780943) (lf 639030) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 882806688678707256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 936853181466918944) (lf 7449927727) (lf 7449927727)) (lf 837768495663366196)) (node (node (lf 3288670245) (lf 14228062292) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 8560172032700990390284) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 8191327255104513048646) (lf 1007707) (lf 1007707)) (lf 1106032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944471588290644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 15436021862) (lf 3959808043) (lf 3959808043)) (node (lf 121510330671253) (lf 693632410088325134) (lf 121510330671253) (lf 121510330671253)) (lf 3547567)) (node (node (lf 11611021453) (lf 11543740460) (lf 11611021453) (lf 11611021453)) (node (lf 92484965266054652776169490) (lf 126452159676518) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 191321265094740) (lf 7231862348601457147924) (lf 191321265094740) (lf 191321265094740)) (lf 3547567)) (node (node (lf 117657945956486) (lf 98964368441396) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504365) (lf 1022418280818081818) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642281) (lf 792718200034033690) (lf 66528037642281) (lf 66528037642281)) (lf 3416479)) (node (node (lf 2617548835) (lf 126451891093558) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1044959921273897028) (lf 14027399367) (lf 14027399367)) (node (lf 2056437) (lf 8560118002699601379364) (lf 2056437) (lf 2056437)) (lf 1089590))) (node (node (node (lf 565253) (lf 1035947770123173978) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 126450683117646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 999877188910317582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925)) (node (node (lf 5435957261) (lf 1035922479812231212) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 124803965485068) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070935) (lf 693636808134836246) (lf 14967070935) (lf 14967070935)) (lf 3490135)) (node (node (lf 14563877013) (lf 12080578612) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 124808529051680) (lf 12819325103) (lf 12819325103)) (node (lf 811051) (lf 90163980304416) (lf 811051) (lf 811051)) (lf 119855827861509)) (node (node (lf 95119098552483) (lf 954865381221711930) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535523139599) (lf 6493893502061884063756) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121131093) (lf 936845484885508144) (lf 8121131093) (lf 8121131093)) (lf 12483354682))) (node (node (node (lf 204817) (lf 8926494832) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169870) (lf 116556689178708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 7674701296663068655630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 3422740499) (lf 837765196658720814) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1022421578547707918) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859779) (lf 999881586956828694) (lf 1859779) (lf 1859779)) (lf 3375461)) (node (node (lf 14832328853) (lf 1035926878798266420) (lf 14832328853) (lf 14832328853)) (node (lf 11953868501719538221060) (lf 1022418281623388198) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8389533805) (lf 101159096746016) (lf 8389533805) (lf 8389533805)) (lf 94565516541957)) (node (node (lf 96218610196643) (lf 14630469710) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107603027) (lf 7674584201973245181964) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8191237178713918963774) (lf 7986798679) (lf 7986798679)) (lf 14362402902))) (node (node (node (lf 1384601) (lf 810742499248603180) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 119854821310554) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189267) (lf 675621310113693716) (lf 52233044189267) (lf 52233044189267)) (lf 3408183)) (node (node (lf 12147925139) (lf 981880383795314734) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 1022438071625023508) (lf 12416622761) (lf 12416622761)) (node (lf 8781695141208057757862) (lf 999881586957058070) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457393)) (node (node (lf 6375612431) (lf 819254) (lf 6375612431) (lf 6375612431)) (node (lf 963880284776317062) (lf 1044959920468590648) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911023) (lf 1044939574134423584) (lf 16040911023) (lf 16040911023)) (lf 12080701492)) (node (node (lf 7046832169) (lf 14362116182) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 6493920524759159963662) (lf 14698569875) (lf 14698569875)) (lf 68727329235005) (lf 1106040)))) (node (node (node (node (lf 1204359) (lf 116557159006292) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1032304) (lf 11745468587) (lf 11745468587)) (node (lf 9002984002601856041108) (lf 7674539167076483022862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 5301985295) (lf 94564711514156) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 8456700016) (lf 12550824099) (lf 12550824099)) (node (lf 1810645) (lf 7010555462912068419604) (lf 1810645) (lf 1810645)) (lf 3342661)) (node (node (lf 3825410071) (lf 7822257255745224917044) (lf 3825410071) (lf 3825410071)) (node (lf 1423171021246464044) (lf 1022431474957811738) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 128108541313192) (lf 990876586591125530) (lf 128108541313192) (lf 128108541313192)) (lf 3539325)) (node (node (lf 11208532131) (lf 8456699958) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1044959921408114758) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 8117423166527531106340) (lf 2023651) (lf 2023651)) (lf 116557292929078))) (node (node (node (lf 1613957) (lf 119855828140122) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 8322416718) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881991) (lf 8191102044336818536462) (lf 122610110881991) (lf 122610110881991)) (lf 3162391)) (node (node (lf 9731956877) (lf 94566456721452) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 1022431474018287628) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967054545) (lf 7674539171474529533974) (lf 14967054545) (lf 14967054545)) (lf 3277145)) (node (node (lf 6107127827) (lf 98962758025268) (lf 6107127827) (lf 6107127827)) (node (lf 1564849) (lf 127558583386144) (lf 1564849) (lf 1564849)) (node (lf 1941731) (lf 999889283538255904) (lf 1941731) (lf 1941731)) (lf 94566925910060)) (node (node (lf 774711505958748292) (lf 954865383100809274) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 52232104501263) (lf 6493929530858903093260) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566517) (lf 1044931877553012784) (lf 8389566517) (lf 8389566517)) (lf 102263507681338))) (node (node (node (lf 598041) (lf 8322482183) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 1035945568885309526) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426865737) (lf 8560145012202737745934) (lf 66526426865737) (lf 66526426865737)) (lf 3326247)) (node (node (lf 14161191059) (lf 119858445107246) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1022435872199081998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 107598678076773038304280612) (lf 6789194535126662774806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359079)) (node (node (lf 120956615032972) (lf 98964503199796) (lf 120956615032972) (lf 120956615032972)) (node (lf 116561655931012) (lf 1022431475763118118) (lf 116561655931012) (lf 116561655931012)) (node (lf 8389500973) (lf 999900278654697504) (lf 8389500973) (lf 8389500973)) (lf 94567060717612)) (node (node (lf 1035920284480454790) (lf 983118) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5839151171) (lf 7674638245168773726220) (lf 5839151171) (lf 5839151171)) (node (lf 16577773782) (lf 7674737355146901635140) (lf 16577773782) (lf 16577773782)) (lf 1089636))) (node (node (node (lf 1138699) (lf 954857684640120876) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 119855224160346) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961242) (lf 8191029990041315360788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309881)) (node (node (lf 117110136316053) (lf 95665833934894) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399003) (lf 1022408384944848918) (lf 34638710399003) (lf 34638710399003)) (node (lf 62129454243941) (lf 8117423158830949711894) (lf 62129454243941) (lf 62129454243941)) (lf 3424627)) (node (node (lf 6375563287) (lf 1032246) (lf 6375563287) (lf 6375563287)) (node (lf 1646665) (lf 124808529051708) (lf 1646665) (lf 1646665)) (node (lf 13577312605488510795824) (lf 1044943972181000224) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 981883683739484212)) (node (node (lf 12416524455) (lf 14362329174) (lf 12416524455) (lf 12416524455)) (node (lf 48933972369429) (lf 6051207674188580175886) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544902529118) (lf 1032199))))) (node (node (node (node (node (lf 155655) (lf 126452897726542) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 14630764634) (lf 12416589993) (lf 12416589993)) (node (lf 51132995510293) (lf 7010438366023221690382) (lf 51132995510293) (lf 51132995510293)) (lf 3162371)) (node (node (lf 13624254603) (lf 837764096744439852) (lf 13624254603) (lf 13624254603)) (node (lf 797232803100295312) (lf 8322416740) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9224371956933029675210) (lf 828743699054985236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522875)) (node (node (lf 5838675991) (lf 95665834098734) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124557991190806554) (lf 1022435872735952918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243881) (lf 8191246163922941165590) (lf 62129454243881) (lf 62129454243881)) (lf 3424633)) (node (node (lf 6375858199) (lf 117655797940278) (lf 6375858199) (lf 6375858199)) (node (lf 5436416069) (lf 972881979761164350) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 1044953867785797664) (lf 974931) (lf 974931)) (lf 98965107212340))) (node (node (node (lf 1335443) (lf 981902375571374166) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 981902372551442510) (lf 12550758563) (lf 12550758563)) (node (lf 48934106587159) (lf 828740400520101902) (lf 48934106587159) (lf 48934106587159)) (lf 3195149)) (node (node (lf 1187857) (lf 963864884968865836) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 1022399588180606988) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825364451407) (lf 8560117993903508357140) (lf 69825364451407) (lf 69825364451407)) (lf 3342663)) (node (node (lf 3825475609) (lf 837768495193604148) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705591) (lf 96763667415072) (lf 69823216705591) (lf 69823216705591)) (node (lf 893027) (lf 7969786158045244817434) (lf 893027) (lf 893027)) (lf 3473791)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1022438076188426328) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 8191246172719034187814) (lf 1859795) (lf 1859795)) (lf 126452897726518))) (node (node (node (lf 581639) (lf 7517011975) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 1035944469373681748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 8191147080333092323342) (lf 135804250415255) (lf 135804250415255)) (lf 3244321)) (node (node (lf 14027202705) (lf 11677384750) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 124804099473422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810641) (lf 792716001010778134) (lf 1810641) (lf 1810641)) (lf 3440987)) (node (node (lf 12550627467) (lf 1035926877187637300) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 1022424878559035428) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 1044926379994693664) (lf 1958059) (lf 1958059)) (lf 954857687928700972)) (node (node (lf 30239724216359) (lf 102262903799866) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434513) (lf 792710503452639244) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523817079) (lf 855785088431390776) (lf 8523817079) (lf 8523817079)) (lf 1089614))) (node (node (node (lf 1384583) (lf 6862972516317008347180) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 1035945569556414550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384981) (lf 8191246159524894654478) (lf 14564384981) (lf 14564384981)) (lf 3522863)) (node (node (lf 14161240211) (lf 11677974574) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 1022408384810631188) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798886) (lf 8191147084731138834454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851)) (node (node (lf 2214813711) (lf 102262634922038) (lf 2214813711) (lf 2214813711)) (node (lf 56630687948871) (lf 1022424879364341808) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 127550328635424) (lf 7584210991) (lf 7584210991)) (lf 95666438127662)) (node (node (lf 3288670247) (lf 14227898452) (lf 3288670247) (lf 3288670247)) (node (lf 14698586323) (lf 7674701295563557027852) (lf 14698586323) (lf 14698586323)) (node (lf 13872496542763149099064) (lf 8560262135479863541828) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 917509)))) (node (node (node (node (lf 286739) (lf 963886877550231636) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1015908) (lf 3154485291) (lf 3154485291)) (node (lf 134704738771141) (lf 8117243010447808053262) (lf 134704738771141) (lf 134704738771141)) (lf 3293443)) (node (node (lf 1206973497100812292) (lf 11543543852) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959873587) (lf 8456732772) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 999880487445200916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277117)) (node (node (lf 118207768879251) (lf 12080037940) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998013082) (lf 124804904779802) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62129454227497) (lf 8560262110191096102934) (lf 62129454227497) (lf 62129454227497)) (lf 3219847)) (node (node (lf 10551960982613441822734) (lf 7517012022) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7047094345) (lf 1022431477776384068) (lf 7047094345) (lf 7047094345)) (node (lf 679987) (lf 792723698397610020) (lf 679987) (lf 679987)) (lf 98965107228724))) (node (node (node (lf 106501) (lf 117656804884566) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 119854821228622) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 936826793187606542) (lf 47834326425623) (lf 47834326425623)) (lf 3326221)) (node (node (lf 5435957263) (lf 981879284820557868) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1022408384273760268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054863) (lf 8191246162823429537812) (lf 6376054863) (lf 6376054863)) (lf 3342673)) (node (node (lf 12416393367) (lf 119858847760436) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 124807320944672) (lf 69823216672815) (lf 69823216672815)) (node (lf 909387) (lf 8560289133987883630618) (lf 909387) (lf 909387)) (lf 9060335621)) (node (node (lf 88253503491431971867082756) (lf 12483231802) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 1044959922884509788) (lf 14698504387) (lf 14698504387)) (node (lf 2007157) (lf 855780690384879664) (lf 2007157) (lf 2007157)) (lf 8926511158))) (node (node (node (lf 1630343) (lf 126452897906790) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 1035944470044786772) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002144061571222) (lf 855761998687207438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227941)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1022413881966198798) (lf 34638441930791) (lf 34638441930791)) (node (lf 827491) (lf 936831191234117654) (lf 827491) (lf 827491)) (lf 3277149)) (node (node (lf 120409073868939) (lf 98964503035956) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 1022439172210409508) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 936845484885409824) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 981879285692973100)) (node (node (lf 88859811084653856798556166) (lf 102263038115898) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027391120) (lf 999876089398689804) (lf 14027391120) (lf 14027391120)) (node (lf 8523800679) (lf 936853181466918972) (lf 8523800679) (lf 8523800679)) (lf 14227767303))) (node (node (node (lf 1253521) (lf 810742496161595436) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 117656200904790) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564368537) (lf 8191345238716696985614) (lf 14564368537) (lf 14564368537)) (lf 3309873)) (node (node (lf 10182981044251920580612) (lf 954858786567913518) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750364184) (lf 1022424877485293588) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 128108608413863) (lf 8191183113528157863958) (lf 128108608413863) (lf 128108608413863)) (lf 3375473)) (node (node (lf 4228128791) (lf 14227767350) (lf 4228128791) (lf 4228128791)) (node (lf 98531217821735768226848774) (lf 1022424879901212728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735119) (lf 972881979022753824) (lf 8523735119) (lf 8523735119)) (lf 837768495797583924)) (node (node (lf 3825541157) (lf 14228095060) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 5534689832924518449166) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 8191345269503022563398) (lf 1007675) (lf 1007675)) (lf 983045)))) (node (node (node (node (lf 1138821) (lf 116555749425157) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 15436071014) (lf 3154468875) (lf 3154468875)) (node (lf 9003002018649834406084) (lf 6493947546356924235790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3383707)) (node (node (lf 774698310208405636) (lf 11543756844) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 126452293894246) (lf 12550840499) (lf 12550840499)) (node (lf 14832853205) (lf 8560036929110215540756) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 117657878806662) (lf 98964502659124) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860085) (lf 124804905009178) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807751456828358694338600) (lf 828746997589868570) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3441021)) (node (node (lf 2885984291) (lf 126452293746742) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1022435875957178438) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 855774093315112996) (lf 2007267) (lf 2007267)) (lf 442375))) (node (node (node (lf 1155205) (lf 119855828041818) (lf 1155205) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 7517012046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 103367511432038939215052822) (lf 1044913185855111182) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277077)) (node (node (lf 3288604689) (lf 1035922480751755308) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1022421578413490188) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967062742) (lf 6493947550754970746902) (lf 14967062742) (lf 14967062742)) (lf 3178841)) (node (node (lf 14564139161) (lf 12080611380) (lf 14564139161) (lf 14564139161)) (node (lf 12819316910) (lf 124809065988128) (lf 12819316910) (lf 12819316910)) (node (lf 614443) (lf 855774093314916384) (lf 614443) (lf 614443)) (lf 9060712453)) (node (node (lf 99517413499043) (lf 981886979388588090) (lf 99517413499043) (lf 99517413499043)) (node (lf 52232238784583) (lf 7010402336126691033100) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121131061) (lf 972874282441343024) (lf 8121131061) (lf 8121131061)) (lf 954865384510095418))) (node (node (node (lf 335889) (lf 9060712560) (lf 335889) (lf 335889)) (node (lf 91277957943849737030778894) (lf 116556689244244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 7969849201842958352398) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 10134659219) (lf 11677581358) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1022424877082640398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859747) (lf 1044917583901622294) (lf 1859747) (lf 1859747)) (lf 3391845)) (node (node (lf 14832328845) (lf 98964100481076) (lf 14832328845) (lf 14832328845)) (node (lf 109964384813188) (lf 124805710315558) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584194605) (lf 855785088431357984) (lf 7584194605) (lf 7584194605)) (lf 94565516541959)) (node (node (lf 127005338427555) (lf 819278) (lf 127005338427555) (lf 127005338427555)) (node (lf 5704933443) (lf 8560036924712169029644) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 8191291221909447508030) (lf 7986798647) (lf 7986798647)) (lf 14630821978))) (node (node (node (lf 1646745) (lf 810742499382820908) (lf 1646745) (lf 1646745)) (node (lf 91882494582086001678942224) (lf 119855089746010) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133398278219) (lf 6493929535256949604372) (lf 51133398278219) (lf 51133398278219)) (lf 3424567)) (node (node (lf 14295408787) (lf 981880384332185646) (lf 14295408787) (lf 14295408787)) (node (lf 101716906541208) (lf 1044959918052671508) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076843046387410583718) (lf 7231979443291280621590) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023)) (node (node (lf 6375858209) (lf 917558) (lf 6375858209) (lf 6375858209)) (node (lf 1035937878814244998) (lf 124807320944700) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454063665) (lf 999906875724562464) (lf 62129454063665) (lf 62129454063665)) (lf 98964972617780)) (node (node (lf 7046897705) (lf 14362214486) (lf 7046897705) (lf 7046897705)) (node (lf 1744981) (lf 8191020979543525720078) (lf 1744981) (lf 1744981)) (lf 68726792364093) (lf 1089660)))) (node (node (node (node (lf 1597575) (lf 116557293224020) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1015928) (lf 11611234467) (lf 11611234467)) (node (lf 9003002017000365523092) (lf 8117261024846317568014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 783705509597364358) (lf 94565516820524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 8456732792) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 7231916391796985692180) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 5972893719) (lf 7896044232040197341236) (lf 5972893719) (lf 5972893719)) (node (lf 1423205656064065580) (lf 1044959918455324698) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 128108541313192) (lf 999883785980084250) (lf 128108541313192) (lf 128108541313192)) (lf 3359103)) (node (node (lf 11476967587) (lf 8456732726) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 1022435876628267088) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 6789194543922755797030) (lf 2023635) (lf 2023635)) (lf 117656804573238))) (node (node (node (lf 1105927) (lf 119855828156506) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 8456634446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653084887) (lf 792711603769704462) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 11879456911) (lf 6862999539014284247086) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 1022439170599796748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827033) (lf 8117261029244364079126) (lf 1827033) (lf 1827033)) (lf 3293529)) (node (node (lf 6107127819) (lf 98964368638004) (lf 6107127819) (lf 6107127819)) (node (lf 1515697) (lf 1022408385884373028) (lf 1515697) (lf 1515697)) (node (lf 1941707) (lf 1044925280483049504) (lf 1941707) (lf 1941707)) (lf 837764097616855084)) (node (node (lf 810740302977712260) (lf 963872582355566650) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100949364644900102929465414) (lf 7010438364923710062604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564565) (lf 7674701315354766327856) (lf 7852564565) (lf 7852564565)) (lf 102263641997370))) (node (node (node (lf 598057) (lf 9060712568) (lf 598057) (lf 598057)) (node (lf 105015105872015) (lf 117655261184086) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526426865689) (lf 7305793436785970806798) (lf 66526426865689) (lf 66526426865689)) (lf 3457325)) (node (node (lf 10403111059) (lf 11677761582) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 999877189246369806) (lf 1515577) (lf 1515577)) (node (lf 107598678076771388835266596) (lf 792716001816215574) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408231)) (node (node (lf 14765211796) (lf 98964503232564) (lf 14765211796) (lf 14765211796)) (node (lf 1630279) (lf 1022435873809694758) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1044936275599491104) (lf 1957999) (lf 1957999)) (lf 95666571755566)) (node (node (lf 1035923583082487942) (lf 1015886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839151123) (lf 828739301277106188) (lf 5839151123) (lf 5839151123)) (node (lf 66527500640313) (lf 8191246189211708604484) (lf 66527500640313) (lf 66527500640313)) (lf 819207))) (node (node (node (lf 1006739467) (lf 94566321930284) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 126451354222692) (lf 11879702697) (lf 11879702697)) (node (lf 104576584825608357357895706) (lf 8559964871516177481748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359035)) (node (node (lf 14295670933) (lf 95665968152622) (lf 14295670933) (lf 14295670933)) (node (lf 33539064487979) (lf 124804636573718) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500755045) (lf 8191210135125922136086) (lf 66527500755045) (lf 66527500755045)) (lf 3506547)) (node (node (lf 4228079631) (lf 116553870327862) (lf 4228079631) (lf 4228079631)) (node (lf 4899528773) (lf 124809065988156) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 972891874627551264) (lf 974965) (lf 974965)) (lf 981883680853491719)) (node (node (lf 15637749927) (lf 14630551642) (lf 15637749927) (lf 15637749927)) (node (lf 51132995625029) (lf 6124994650483552600078) (lf 51132995625029) (lf 51132995625029)) (lf 14093884496544902529086) (lf 1106046))))) (node (node (node (node (node (lf 155659) (lf 8926462030) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 15435874404) (lf 15637815465) (lf 15637815465)) (node (lf 119311307530389) (lf 7305586271203111387150) (lf 119311307530389) (lf 119311307530389)) (lf 3195139)) (node (node (lf 10403045515) (lf 837764097147093036) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 8456634468) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 81367887249428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178813)) (node (node (lf 3691175955) (lf 95665968316462) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276699) (lf 1022438071759241238) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755017) (lf 7969930271034297679894) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)) (node (node (lf 6375858191) (lf 119853479051318) (lf 6375858191) (lf 6375858191)) (node (lf 5973286981) (lf 1022435875420307518) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 999920069864292384) (lf 974899) (lf 974899)) (lf 98964502642693))) (node (node (node (lf 1597587) (lf 117654455762949) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 117655261069390) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 78069352366094) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 1140973581) (lf 963864885774172204) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 1022401787203895308) (lf 33538930286613) (lf 33538930286613)) (node (lf 6376087631) (lf 7674701299961603538964) (lf 6376087631) (lf 6376087631)) (lf 3457359)) (node (node (lf 5972959257) (lf 12080234548) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 124806381305888) (lf 69823216705583) (lf 69823216705583)) (node (lf 893003) (lf 8191147086930162090010) (lf 893003) (lf 893003)) (lf 3506559)) (node (node (lf 29140078338083) (lf 12483067962) (lf 29140078338083) (lf 29140078338083)) (node (lf 6107553867) (lf 1022439175700070488) (lf 6107553867) (lf 6107553867)) (node (lf 1859763) (lf 8191291208715307974694) (lf 1859763) (lf 1859763)) (lf 9060614198))) (node (node (node (lf 1171591) (lf 8322318341) (lf 1171591) (lf 1171591)) (node (lf 1062946280693858444) (lf 116555749556308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 7010591488410552565774) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 936845489248256140) (lf 95662746550318) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1098979476296204436) (lf 1022407284896333838) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777873) (lf 828744798566613014) (lf 1777873) (lf 1777873)) (lf 3473755)) (node (node (lf 14698111115) (lf 98963563511860) (lf 14698111115) (lf 14698111115)) (node (lf 13624729795) (lf 1022425978070679588) (lf 13624729795) (lf 13624729795)) (node (lf 1859787) (lf 828759092217905184) (lf 1859787) (lf 1859787)) (lf 954857684640038919)) (node (node (lf 56628003282983) (lf 102263038017594) (lf 56628003282983) (lf 56628003282983)) (node (lf 1513254010252492816) (lf 855760899175350284) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 936849882932019256) (lf 8121147495) (lf 8121147495)) (lf 1105998))) (node (node (node (lf 1646727) (lf 7822203208151649861676) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 1035945570093285462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384969) (lf 8117504219226196017166) (lf 14564384969) (lf 14564384969)) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 954858784151945262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1022418280415428628) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563297027211302) (lf 7010591492808599076886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457387)) (node (node (lf 4228128795) (lf 102262903357494) (lf 4228128795) (lf 4228128795)) (node (lf 98530627489893313900199942) (lf 1044959919931719728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 882809985133166624) (lf 8523735143) (lf 8523735143)) (lf 95666572345390)) (node (node (lf 3825541159) (lf 126458065109076) (lf 3825541159) (lf 3825541159)) (node (lf 14295916739) (lf 7969849200743446724620) (lf 14295916739) (lf 14295916739)) (node (lf 1024123) (lf 8117504250012521594950) (lf 1024123) (lf 1024123)) (lf 1089648)))) (node (node (node (node (lf 548883) (lf 981901276059746388) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1032292) (lf 3959791659) (lf 3959791659)) (node (lf 119311307415701) (lf 8191029986742780477454) (lf 119311307415701) (lf 119311307415701)) (lf 3416479)) (node (node (lf 1206988890464952324) (lf 11543642156) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3691405347) (lf 126452159610982) (lf 3691405347) (lf 3691405347)) (node (lf 1810525) (lf 1044916484389994516) (lf 1810525) (lf 1810525)) (lf 3309885)) (node (node (lf 83573018345606) (lf 954862082686631988) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126002723126591642) (lf 1022407285701640218) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500738633) (lf 8191345243114743496726) (lf 66527500738633) (lf 66527500738633)) (lf 3375485)) (node (node (lf 158331889188880) (lf 8322318390) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047159881) (lf 1022435875822960708) (lf 7047159881) (lf 7047159881)) (node (lf 111830139851395718072385586) (lf 7010555471708161441828) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102263641554998))) (node (node (node (lf 172037) (lf 117656670683222) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 119855089664078) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232641372183) (lf 972855590743441422) (lf 52232641372183) (lf 52232641372183)) (lf 3178773)) (node (node (lf 2214731789) (lf 94566322307116) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1022413881831981068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523604055) (lf 8191291198819703324692) (lf 8523604055) (lf 8523604055)) (lf 3408215)) (node (node (lf 14563877015) (lf 12080414772) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 124807723647008) (lf 8523341879) (lf 8523341879)) (node (lf 909355) (lf 792723697592205344) (lf 909355) (lf 909355)) (lf 116557292929029)) (node (node (lf 88255274378863047984037892) (lf 12483264570) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 1044959923018727518) (lf 14698504331) (lf 14698504331)) (node (lf 8389599349) (lf 882802288551755824) (lf 8389599349) (lf 8389599349)) (lf 9060728886))) (node (node (node (lf 598023) (lf 126452763705446) (lf 598023) (lf 598023)) (node (lf 26941189316623) (lf 1035944470581657684) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 999877188910546958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260709)) (node (node (lf 3422724115) (lf 837765194913890350) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930775) (lf 1022418280012775438) (lf 34638441930775) (lf 34638441930775)) (node (lf 843875) (lf 972859988789952534) (lf 843875) (lf 843875)) (lf 3318163)) (node (node (lf 981886983751221386) (lf 1035926877858742324) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530236715075) (lf 1044959919126413348) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941613) (lf 972874282441244704) (lf 1941613) (lf 1941613)) (lf 94564711235589)) (node (node (lf 88859811120682653817520134) (lf 14227767374) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1044912086343483404) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 972881979022753852) (lf 8523800663) (lf 8523800663)) (lf 14228185172))) (node (node (node (lf 1384593) (lf 810742497637990444) (lf 1384593) (lf 1384593)) (node (lf 62125695688745) (lf 1035947767908565082) (lf 62125695688745) (lf 62125695688745)) (node (lf 977398781112287384) (lf 8560289127390813863950) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277107)) (node (node (lf 83418980840614172431630340) (lf 981880382990008366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289750265880) (lf 1022431474555158548) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076870068535266394310) (lf 8560117995003019984918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408241)) (node (node (lf 6375612439) (lf 14362001462) (lf 6375612439) (lf 6375612439)) (node (lf 118210990497987) (lf 1022431476971077688) (lf 118210990497987) (lf 118210990497987)) (node (lf 8523735087) (lf 990896377800671264) (lf 8523735087) (lf 8523735087)) (lf 12080021509)) (node (node (lf 7046766629) (lf 14228111444) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 5682263785514463297550) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 8191327260602071187536) (lf 2056411) (lf 2056411)) (lf 1089656)))) (node (node (node (node (lf 1204357) (lf 116555749425159) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 983152) (lf 3959775267) (lf 3959775267)) (node (lf 8117540287063797563540) (lf 6789095451536813932558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178761)) (node (node (lf 3154255887) (lf 954857684640317484) (lf 3154255887) (lf 3154255887)) (node (lf 12148170915) (lf 126452293927014) (lf 12148170915) (lf 12148170915)) (node (lf 1810651) (lf 6789194534027151147028) (lf 1810651) (lf 1810651)) (lf 3227973)) (node (node (lf 1677910037) (lf 102266661453876) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860077) (lf 1022421579353014298) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638249672) (lf 855768595756744730) (lf 15638249672) (lf 15638249672)) (lf 3473789)) (node (node (lf 3422855203) (lf 8456634422) (lf 3422855203) (lf 3422855203)) (node (lf 15638012103) (lf 1022438074980466758) (lf 15638012103) (lf 15638012103)) (node (lf 2007251) (lf 7674701308757696561188) (lf 2007251) (lf 2007251)) (lf 1105974))) (node (node (node (lf 1220741) (lf 119855693889626) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 8322318414) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038389123694614) (lf 7010501416418004992014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293461)) (node (node (lf 5436088337) (lf 94566322405420) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 1022424876948422668) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967087321) (lf 6789095455934860443670) (lf 14967087321) (lf 14967087321)) (lf 3211609)) (node (node (lf 972878684850667668) (lf 12080627764) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819308721) (lf 124809334456352) (lf 12819308721) (lf 12819308721)) (node (lf 109412288176133264657432618) (lf 891802890870751264) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 9060728837)) (node (node (lf 99517413531813) (lf 102261292908602) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535523106831) (lf 8190993956846249820172) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 990888681219260464) (lf 8389566565) (lf 8389566565)) (lf 954865384644313146))) (node (node (node (lf 598033) (lf 9060728944) (lf 598033) (lf 598033)) (node (lf 105015240155303) (lf 981902374027870294) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526426882133) (lf 8117423154432903200782) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 10403094675) (lf 116559910174766) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1022425976594284558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 57731139018789) (lf 7010501420816051503126) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 14832279693) (lf 98964368916532) (lf 14832279693) (lf 14832279693)) (node (lf 954873085387358340) (lf 1022421580158320678) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389501029) (lf 936849882931986464) (lf 8389501029) (lf 8389501029)) (lf 94566926450732)) (node (node (lf 783718705347707014) (lf 15435874382) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5704933395) (lf 792710504258076684) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 8560262132181328658494) (lf 7986667575) (lf 7986667575)) (lf 14630838362))) (node (node (node (lf 1646761) (lf 837764092583657516) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 119855089844314) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398278171) (lf 7010438369321756573716) (lf 51133398278171) (lf 51133398278171)) (lf 3227961)) (node (node (lf 12147957909) (lf 981880384734838830) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 1022401787874983958) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 7674701301061115166742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 1812127759) (lf 983094) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 124807723647036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577312605488510992464) (lf 936857579513495584) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 954862085975212084)) (node (node (lf 11342766245) (lf 14362280022) (lf 11342766245) (lf 11342766245)) (node (lf 51133264076883) (lf 5682272792713718054926) (lf 51133264076883) (lf 51133264076883)) (lf 14020088513050675347548) (lf 1032197)))) (node (node (node (node (lf 1204363) (lf 116557293256788) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1032312) (lf 12550774955) (lf 12550774955)) (node (lf 9003002018649834291348) (lf 8191048001141289992206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293449)) (node (node (lf 79174434898054) (lf 94566322126892) (lf 79174434898054) (lf 79174434898054)) (node (lf 837768498751226002) (lf 15234719776) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909938767) (lf 7305703368091958116372) (lf 52232909938767) (lf 52232909938767)) (lf 3211591)) (node (node (lf 2214797333) (lf 8043618184630142189620) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 124805575901216) (lf 1564735) (lf 1564735)) (node (lf 128108541313192) (lf 792718200839471130) (lf 128108541313192) (lf 128108541313192)) (lf 3383707)) (node (node (lf 12013838499) (lf 12482887738) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 1022438075651555408) (lf 14564335817) (lf 14564335817)) (node (lf 2023603) (lf 792724797909237798) (lf 2023603) (lf 2023603)) (lf 119855827861558))) (node (node (node (lf 122887) (lf 126452763508836) (lf 122887) (lf 122887)) (node (lf 1062946280693907620) (lf 8322482254) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 7010555459613533536270) (lf 122610110881943) (lf 122610110881943)) (lf 3490079)) (node (node (lf 14026940559) (lf 98967723868206) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296319140) (lf 1044959917515800588) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827025) (lf 8191048005539336503318) (lf 1827025) (lf 1827025)) (lf 3342681)) (node (node (lf 6107389979) (lf 8043735278220454035508) (lf 6107389979) (lf 6107389979)) (node (lf 12752191664) (lf 1022413883442593828) (lf 12752191664) (lf 12752191664)) (node (lf 1941675) (lf 792724797103849504) (lf 1941675) (lf 1941675)) (lf 837764092583575559)) (node (node (lf 810742502000967812) (lf 981886980059775034) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100949364644900102929465358) (lf 8191029985643268849676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564533) (lf 7969849220534656024624) (lf 7852564533) (lf 7852564533)) (lf 102263507845178))) (node (node (node (lf 79791760605869320014184452) (lf 9060728952) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 117655798054998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691760790363645214744) (lf 7674728318260832927758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522861)) (node (node (lf 12013723795) (lf 11677859886) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 1044959917650018318) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892455) (lf 7010555464011580047382) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 14765211788) (lf 12482723894) (lf 14765211788) (lf 14765211788)) (node (lf 56630151028807) (lf 1044959919260631078) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211047) (lf 104457765879840) (lf 7584211047) (lf 7584211047)) (lf 11678031918)) (node (node (lf 1035923583015338118) (lf 1032270) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107586627) (lf 7010591487311040937996) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 8560181070686570725444) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1106020))) (node (node (node (lf 1812045835) (lf 94566456148012) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 126451891093604) (lf 11879702673) (lf 11879702673)) (node (lf 104576584816600607743361050) (lf 693635708623208468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 1035923580263383086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665770) (lf 1022424877619511318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273498697) (lf 8560145016600784257046) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 6375563279) (lf 119852807864374) (lf 6375563279) (lf 6375563279)) (node (lf 5436416071) (lf 127558583386172) (lf 5436416071) (lf 5436416071)) (node (lf 958547) (lf 999913472794427424) (lf 958547) (lf 958547)) (lf 98962757812229)) (node (node (lf 11879653541) (lf 14630649946) (lf 11879653541) (lf 11879653541)) (node (lf 51133264076869) (lf 6493929531958414721038) (lf 51133264076869) (lf 51133264076869)) (lf 14093884496544902398014) (lf 117656804573262))))) (node (node (node (node (node (lf 286731) (lf 9060712526) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 917604) (lf 15637881001) (lf 15637881001)) (node (lf 121510599237829) (lf 7674521152677973508110) (lf 121510599237829) (lf 121510599237829)) (lf 3227907)) (node (node (lf 1155085) (lf 11543363628) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8322482276) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 855765297221861396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195197)) (node (node (lf 5838921751) (lf 95665968349230) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 1022439171270885398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642341) (lf 8191291199919214952470) (lf 66528037642341) (lf 66528037642341)) (lf 3473785)) (node (node (lf 10551960982613844508694) (lf 119854821228598) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047028805) (lf 1044959920871243838) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 1044957166320730144) (lf 811091) (lf 811091)) (lf 98964973010996))) (node (node (node (lf 1597603) (lf 117656804786262) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 117656200593486) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 855761998686978062) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 2214731791) (lf 981879283478380588) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 124803965255692) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523604059) (lf 8191210134026410508308) (lf 8523604059) (lf 8523604059)) (lf 3211601)) (node (node (lf 5973155865) (lf 116560312827956) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 124806918242336) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 855768595756974106) (lf 892971) (lf 892971)) (lf 3539327)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107521091) (lf 1044959922616074328) (lf 6107521091) (lf 6107521091)) (node (lf 1728691) (lf 828759092486406192) (lf 1728691) (lf 1728691)) (lf 8926462006))) (node (node (node (lf 1237127) (lf 126452897808486) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 116556286427220) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 8191183109130111352846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789)) (node (node (lf 1204243) (lf 95665565122606) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 747675610113163278) (lf 31339772796967) (lf 31339772796967)) (node (lf 122060556402896) (lf 82467398877206) (lf 122060556402896) (lf 122060556402896)) (lf 3490139)) (node (node (lf 14698373275) (lf 98964100382772) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 1022431475628900388) (lf 14161600707) (lf 14161600707)) (node (lf 1859755) (lf 96761050169376) (lf 1859755) (lf 1859755)) (lf 954857688062918700)) (node (node (lf 56628540203047) (lf 102262903865402) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716465226540187664) (lf 891789696731185164) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 7674701319752812838968) (lf 8121147479) (lf 8121147479)) (lf 14227767301))) (node (node (node (lf 1253509) (lf 810742494550982700) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 117655798153302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384921) (lf 8191291195521168441358) (lf 14564384921) (lf 14564384921)) (lf 3244337)) (node (node (lf 1220629) (lf 95664223141934) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 124804502355988) (lf 66524279119897) (lf 66524279119897)) (node (lf 135805324288199) (lf 7674674279463350894614) (lf 135805324288199) (lf 135805324288199)) (lf 3539307)) (node (node (lf 6375612443) (lf 102263037575222) (lf 6375612443) (lf 6375612443)) (node (lf 98531217785703672605851654) (lf 124806918275128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 891817184522125344) (lf 7449927759) (lf 7449927759)) (lf 98965106638900)) (node (node (lf 7046766631) (lf 14227996756) (lf 7046766631) (lf 7046766631)) (node (lf 14295916691) (lf 7969876222341210996748) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 8560226107782356140102) (lf 1040507) (lf 1040507)) (lf 917511)))) (node (node (node (node (lf 548899) (lf 116557158842452) (lf 548899) (lf 548899)) (node (lf 3154468899) (lf 15435956326) (lf 3154468899) (lf 3154468899)) (node (lf 134704738771093) (lf 8559964868217642598414) (lf 134704738771093) (lf 134704738771093)) (lf 3514795)) (node (node (lf 11610988683) (lf 11543707692) (lf 11610988683) (lf 11610988683)) (node (lf 3691405331) (lf 126452293828710) (lf 3691405331) (lf 3691405331)) (node (lf 68725718605909) (lf 6493992585651732906004) (lf 68725718605909) (lf 68725718605909)) (lf 3350935)) (node (node (lf 963853893275631750) (lf 981883680853508148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1022408385213284378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642313) (lf 8560289131788860375062) (lf 66528037642313) (lf 66528037642313)) (lf 3391869)) (node (node (lf 1335331) (lf 8456536118) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1022439174357893188) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 8560081973902582349860) (lf 2023669) (lf 2023669)) (lf 442373))) (node (node (node (lf 303109) (lf 117656804900950) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 119855223881806) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215151174) (lf 990869989521358862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195157)) (node (node (lf 3288473613) (lf 94566456524844) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 1022418279878557708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8523604047) (lf 8560289130689348747284) (lf 8523604047) (lf 8523604047)) (lf 3424599)) (node (node (lf 12416393365) (lf 12080513076) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 124807857881120) (lf 8523341871) (lf 8523341871)) (node (lf 811083) (lf 828752495148040224) (lf 811083) (lf 811083)) (lf 117656804573189)) (node (node (lf 88255274414891845003001860) (lf 12483280954) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535523139655) (lf 639588115048153100) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131109) (lf 891809487940714544) (lf 8121131109) (lf 8121131109)) (lf 12483338298))) (node (node (node (lf 598021) (lf 126452897923174) (lf 598021) (lf 598021)) (node (lf 91277957943850287122169894) (lf 116556286525524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 7231979438893234110478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309861)) (node (node (lf 5570207763) (lf 837765196524503086) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 124804099702798) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892579) (lf 990874387567869974) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 10403094669) (lf 1035926878395613236) (lf 10403094669) (lf 10403094669)) (node (lf 55531042054213) (lf 1022413883576811558) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584194661) (lf 999895880608120864) (lf 7584194661) (lf 7584194661)) (lf 94564711235591)) (node (node (lf 88859811120685952419553286) (lf 14362001486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 7010501415318493364236) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 999903577189630012) (lf 8523800631) (lf 8523800631)) (lf 14362386518))) (node (node (node (lf 1646737) (lf 810742498443296812) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 119854284439642) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 5682272796012252938260) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 10182981059645284720644) (lf 8486484154289517969454) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 1022435872601735188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076870068535266394278) (lf 855766396733718550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441009)) (node (node (lf 4228128783) (lf 14630469686) (lf 4228128783) (lf 4228128783)) (node (lf 127008023044291) (lf 1022435875017654328) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449731119) (lf 999903577189629984) (lf 7449731119) (lf 7449731119)) (lf 12080021511)) (node (node (lf 3825606697) (lf 119861129461846) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 666610812324053006) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 8191345275000580702288) (lf 2056379) (lf 2056379)) (lf 983047)))) (node (node (node (node (lf 1138823) (lf 116557293158484) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 1015920) (lf 3959775243) (lf 3959775243)) (node (lf 9003002018649834406036) (lf 7010456380421731205134) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 5301739535) (lf 981879282807193644) (lf 5301739535) (lf 5301739535)) (node (lf 12148170899) (lf 8322482288) (lf 12148170899) (lf 12148170899)) (node (lf 14832853205) (lf 792714902304587796) (lf 14832853205) (lf 14832853205)) (lf 3260741)) (node (node (lf 2214797335) (lf 837768491972378676) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810925) (lf 1022424877887946778) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638249640) (lf 936833390257373210) (lf 15638249640) (lf 15638249640)) (lf 3506557)) (node (node (lf 3422871587) (lf 8322482230) (lf 3422871587) (lf 3422871587)) (node (lf 14027399365) (lf 1022439174492110918) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 7969849213937586257956) (lf 2007219) (lf 2007219)) (lf 116557158711350))) (node (node (node (lf 1351813) (lf 119855828107354) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 126452159529038) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 7969732108252646506510) (lf 122610110882003) (lf 122610110882003)) (lf 3326229)) (node (node (lf 5436219409) (lf 94566322470956) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 1022425976460066828) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 7010456384819777716246) (lf 1827037) (lf 1827037)) (lf 3227993)) (node (node (lf 1269787) (lf 981883680853704756) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 124809468690464) (lf 1564857) (lf 1564857)) (node (lf 1958125) (lf 972867685371379744) (lf 1958125) (lf 1958125)) (lf 810742494416699399)) (node (node (lf 6641602578041397330052) (lf 102262903521338) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232238784527) (lf 8559928838321111941132) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566549) (lf 999895880608219184) (lf 8389566549) (lf 8389566549)) (lf 963872583899070522))) (node (node (node (lf 335897) (lf 8322482181) (lf 335897) (lf 335897)) (node (lf 97318524477583) (lf 981902374967394390) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426882073) (lf 8191210130727875624974) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 12013707411) (lf 117659421818926) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1022431474152505358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 107598678076773038304280644) (lf 7305658333195195957270) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381)) (node (node (lf 10335977612) (lf 98964503134260) (lf 10335977612) (lf 10335977612)) (node (lf 116561454579844) (lf 1022424878693253158) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693613) (lf 972878680487821344) (lf 7315693613) (lf 7315693613)) (lf 94566926499884)) (node (node (lf 8486285992611741450374) (lf 917582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 7010555458514021908492) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8191345265104976052286) (lf 16577781975) (lf 16577781975)) (lf 819205))) (node (node (node (lf 7379454317793767374980) (lf 11543167020) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 119855089909850) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357961290) (lf 7674521155976508391444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277113)) (node (node (lf 14295441557) (lf 95665565499438) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 124804636344342) (lf 34638710399027) (lf 34638710399027)) (node (lf 1908841) (lf 7969849206241004863510) (lf 1908841) (lf 1908841)) (lf 3391859)) (node (node (lf 4228079639) (lf 1015862) (lf 4228079639) (lf 4228079639)) (node (lf 1035945575395639430) (lf 124807857881148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577312605488510992432) (lf 999907975236206624) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963869285364187188)) (node (node (lf 11879653543) (lf 14362312790) (lf 11879653543) (lf 11879653543)) (node (lf 48933972369477) (lf 675618011578810382) (lf 48933972369477) (lf 48933972369477)) (lf 14020088513050675347516) (lf 1089662)))) (node (node (node (node (lf 1335435) (lf 116557293273172) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1032316) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 738668406630514702) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 95667176464518) (lf 8043735273822407524396) (lf 95667176464518) (lf 95667176464518)) (node (lf 1482805) (lf 124807724097604) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 8191147083631627206676) (lf 69825364451415) (lf 69825364451415)) (lf 3227975)) (node (node (lf 3825410069) (lf 837768494254080052) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 91266109194272) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638003880) (lf 7010555466210603302938) (lf 15638003880) (lf 15638003880)) (lf 3408255)) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 1022439175163199568) (lf 15638077641) (lf 15638077641)) (node (lf 2056419) (lf 8560081975002093977638) (lf 2056419) (lf 2056419)) (lf 8926298166))) (node (node (node (lf 188423) (lf 126452897726564) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 8456732750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804250415303) (lf 7674638246268285353998) (lf 135804250415303) (lf 135804250415303)) (lf 3522847)) (node (node (lf 11879456909) (lf 810743598760230958) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 1022399588314824718) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832836817) (lf 8559982887014198624278) (lf 14832836817) (lf 14832836817)) (lf 3359067)) (node (node (lf 12550627475) (lf 954862085505450036) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 1022418281489170468) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 855775192826560544) (lf 1958115) (lf 1958115)) (lf 837764097751072812)) (node (node (lf 810742502202318980) (lf 102262098395194) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 100949364644899552838074382) (lf 738667307118886924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443416757) (lf 8117423173124600873008) (lf 16443416757) (lf 16443416757)) (lf 102263642095674))) (node (node (node (lf 1187975) (lf 8926511228) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 117656066490454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495359512) (lf 8191237152325639897102) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3359023)) (node (node (lf 14161207443) (lf 11677925422) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 124804502126612) (lf 31339772813337) (lf 31339772813337)) (node (lf 57731273252903) (lf 7674638250666331865110) (lf 57731273252903) (lf 57731273252903)) (lf 3457383)) (node (node (lf 14765162636) (lf 102259816349750) (lf 14765162636) (lf 14765162636)) (node (lf 56630687899719) (lf 124806381404208) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523751535) (lf 114354578489376) (lf 8523751535) (lf 8523751535)) (lf 11678048302)) (node (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (node (lf 6107586579) (lf 7231952416195958210572) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164280) (lf 8191291225207982391364) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 15435874309))) (node (node (node (lf 9597722763) (lf 102266124582956) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 126452159529060) (lf 11879686313) (lf 11879686313)) (node (lf 104576584825607806998102042) (lf 738671705165398036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440955)) (node (node (lf 1237015) (lf 95665834033198) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1022425977131155478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 8191237156723686408214) (lf 66528037642343) (lf 66528037642343)) (lf 3375481)) (node (node (lf 4228046863) (lf 8322138166) (lf 4228046863) (lf 4228046863)) (node (lf 5973286983) (lf 1022424880303865918) (lf 5973286983) (lf 5973286983)) (node (lf 958515) (lf 1044949469739221024) (lf 958515) (lf 958515)) (lf 98964972798004)) (node (node (lf 12416524453) (lf 14630715482) (lf 12416524453) (lf 12416524453)) (node (lf 51133264076821) (lf 6789077437138304417806) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544365527102) (lf 119855693643854))))))
set_option maxRecDepth 524288 in
private def p21283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a423d447f8bd211fa23bc5e908ed11e62f4847888fb17a423e44d98996136226dc4cb09b53b0e0258ec29c9f011c7274e67808a399a721c1f51c85391e0248e469c8b00d47224e3f809638fa73cc0471cf1397e2b58e5e81b317b406c43078bde0c1a71cc1f51c713b461038e1e83ab01240ea41d9809207620eec04903b90dd6025837486ef012c1bb437380960dca1b8c04b06e106e601b81b8890f17b424344858bda1212187c5ef061d122e2f6848a890717b424144898bda12220d0c4d303410d2626883488143011405044f5899e13d2087c047021d044e02381128223011c088409f808a027a04dc04501350276022809c812700cc04940fd806a03f2086c047021913ce26784f289e3133c27844ef899e13ba276c4cf09d906de01b81b6837f00dc0df41bb806e06ea0dec03703790d4e01c835286af00e41ab435580720d521acc03906b10c262f783088cfb179433e4ebd8bca3af2741c5ed1d0539be0248e6e9c6300e471846038c060042767c0b3016e3552766c547044a088c2d48ecb87d60fb40144ec99b3a369c1678cda9d8f057c0ad808101253b162b284e29d870d141b94ec1808a01241304ebf8aae06a41184ebd8bd2179c53c4d3980961122656cd3919160a9c6ac4cab995a2fcc1da8caa9a3334646678175185d3aee6fa86d08ba713342b485d3038e138a75cc5b50aaa17de2f285f68cb71bcc32d4eb7806a00dc5738b41054e2d9a703c2111c0d1a9637986a49d6b127c2fc4eb398460a9c5f746f98e0a0f3437c4e199c321632758c1a916813ab60f08b5c9d433ab402e46d78de61b5a30cc56509c1095637e861900b9075e12a81d68c731c2431c46f78e221bdc2c6461b8c36017231dcea10c75389635a862f8e1618ba311c6231c4a09da757c87306262212756ce9d0c2d1ade35b86fd1d57190c0c64ea98e4219ce38286729d4f16f4752c7050df31be42c64ea38dfa1ada750c6fd0c853a7e3538e9d8e16188a176c2cf05d9186e30d80eb0dd218ca74dc37f08c2390602e8e410d71192e37e864a9d3304cc03b4e97841a0c541804e959bee16dc29285f48d070c04341847e883b07a40d54415882a165420e4e93868e0d0420946838d061a443644e818baa3a02748c20d042a06aa357c7050d5d3a3e34886828dbf1bcc36f4e538bd60c8c7294e8d8bd60a2c19082fc9d1719ec3864e89828e0c2a743c1471bf93a162e585650bf13a0e2a285a309113a0608382d89cd30d8c2704e67817602726f8c39b00ed0c362f78df1061a37cc14c829b1cd1384e720805c9be317bc2a48223044a37c238dc6430ceb1bf433a46798d9a19e2387c3d7086115ee2af857a8dcb157c2fc46bf8dca14d2309c5ef0b4e0a6414d8e6709151836306870e861717bc1108331061515ee2f4871b1c261afc2fc86130af61c342fa4e638e3a1afa709c5e908f611e42958e62829717bc0a583ad1c2639fa2ffc5e70bfd39fe2f7822502960c3273ec56b0bfd39ee2e785fc8e37179438d871f0c26183438686c108f611e4292857d0be939e606d81129cef17bc1854e7584d20cf2227c3e507ce00a2224c44f0b3611222fdc56d0bce173c19585fa9ce7179c2fa86631ce3179c2e585650bf5139626684e49cdf133c26981d68d8f37e42fc460f8c1e1b1a736c5ef0619382625185e71cda17d438686130d7e1c6c7044e6d89460e942b585e70af615f42fc8e1508ed39ae38886c09cd30eb4733c3ab0051385670a86c09ccb1b743904e638b0617e2730c4d109a600a272fc5cd095217e272ec5770e1e1c443764e5b9bea1baa32fc5531cae15dc32f871d0dd539662af8e4b8bce17ea331ce4b0e35184630886628dbb1c1436e4e57841609ac1274e558a8614dc11e46e38dc614d2729c28b05f93946108828b0605393e096810c8bf3179c2fc4e4d8d7e392e38e870c8cc31bcc3304e498bce084419282530c02198437987229c8f07542b881d89c8b034c07e4e43809207542b88e1c85db0bb402e86771c831ba430d4e3f86820dca162c03703ea06640dd42bb8576165c16240d987d2121206bc0d901ae16a2183c293060d38f61c883ca887716742d38446886f10dc21d85a89c7738ec6c1838b1af538ee1c683891afd38e60cc81b89c6f0aec100851a9c6b0afc2df83549c670c542bf4e3189a20d4a717cd67070235c2716c1f703ea08f2715c5ef043a152a714c1e303e2350a713c1ef05d132160a78c849c4b1c2c3324e2380960e5403b4e21866e0cec6a44e1f873e1472324c70b0c9138760fa8049033207620edc255009207dc0ed469b8e121a6a70dc5e70b9e0cb43004e198df21c1433f467b8e3a19ea70bc5e70516173c1818e0d0bf53856306871e9c27169c24545178a2e122a6fec5ef1bf9384614982c29c1f03ec0ad4e098bce15ac1d285f90b0611da702c13d0605061e08381868cfb16e42ac83170bed15fe2f38e090c261c342bf867d0c1a1c7c2fe85ff0af614842fb457f85fe15fc7024e0d8e3e382e388867c9c13179c33d871b05fe16142fe4e0785120bf2702c3010a4e17da701c5ef060d38061cd851c9bff179c35f86c10c261834386871f0bea14842fc4dfd843a0c2a6fdc2e10bc137e629a871f0dc71c443714df78bd20f4424784769beb1c7438d4df38912169c1864df18912145e1f783f10051145628a80750a2d) (ReplayFast.packedGroup 6 0x3324220810e801f08ac1bc800f1ae238bc1c583871ad235941a08355017a309c03d8f991ad60de42068f9f190e032466484411dd5003e0368fa11aca0e0c6b480bd184e003c005837b1ace08ac1bc804d09ba13ac3298d3e809b01b428d400f80f60dec6b3822b00aa016c04486250c42192c02681ad031e003c0c88d3f09d63e42026c37b1ace013c0268379069a180c0c88d3f09d614627d2c4e70a353e8611583791f42001403d8c27017a35a41be8d6706820d547cc8d6b00b201541f9840d190e03ac3198fa38c4e02327d0c06d04563e646b58f8f00b201547d083f3081a321c04486250c6203bc14f82a705e6354a7d0c37906b112e625c81811add3e7e7cc8d6b00b201541f9840d190e3d7e0448f5f01d53e7606580ea8ca7015402d824d00f6072c0448e9d0ca53e6e22283709f1f3e3c6b58f99870a35941bf8d671f2f0de47cac34106a53e4e32786349f23013c02686030322076469f4f8f88ce3e342628d689f1b0de41be83831ace3bac6b24f8b9aca0d041aa4f898302309a7c3c1811991102e20583548b1301fc05c809c8b0316042c48f859c96383417e4f8383fa06ea72ece5d0be93e060ff81b89eff06440e684dd0a3537c601c8df09efb01fc0494f7b8d56177a7bcc5211c953dde30b86fe9eeb02a40538d4a9ee702d40558c20992300b4018802f19213dc61c48ba096b72e4c5ad84df174d3dbe2ac85b70bed3db62e58e711cca18627b5c21104a13da635587209ecf06440d54f65846e06e2308c4950c213d8e0ba8c269ec30f3c7984f5f8c4e18ca7aec5c30bf93d6e05883c91d3e02227acc0db021d3d5e14382d49eab082c7904f538b7e16a22c2c6c90c1e3a3c39285849ea30e8428f4f4f865a1b3a7a6c2871d493d2e29983028b0b0c9c2ff85fd0a5a16141814f49865e3d22373c3130dcd3d262b685fe9e8f17147524f45843209027a1c21904c53d061e884789d9b0a4c76683069e7f03ec7874f39874a15bc1df46119e72285a29ac6110a693ce679c89fc9e7b17d479dc6630bf93ce624c89731432173c6ff89e69e6f15642fa4f2386623c8a79ac37d06d12a662e785c915313cce2b58e1a9e63041c218c45508613cbe094810c9e5b0a4c7364f2b85260c22794c32113893c9e1648ea49e4b16fc07d84189e4708841834f21813215bc1284f1f8c2e1c3278ec3a513ad1c3e083870e9e3715241204f19820e175438743bd874a02642b783bc9e2f04b40884f158b7e03ec20b4f13871e0d4a788c3e1082d3c3e2df82be9e1b0ce47014f0b8446380a784c293057d3426684816918d13c1e317860a9e0b08747014f03852616a223bc5c30b5a11da780c71f0c1a17d277fc5550b6a17d277ec21d060d3a461118225089d37fe1e88ef88a4b0cc474844779bfe11dc292852b0bea198c2fc4ef98b6e123c3818dff08ee1c7c77c4efb8d221aa277cc52b0bf13bde10e81471cd93bd622985dc9de70f8c2094ef18cc617da777c19d036d3bb60a3830c9dd70d041b846b18bee3a2c17f458d8d621632774c3e108253b9e0fd81d48e2f1c5c2fa4ee586a21a3c02e4ee38b5e135a770c6fd0bba3b7e35086fe9dbb179c19382890c021bdc38f4edb810a026a76cc0d302193b5e06d8ed582560432769c5af09f6177a762c21d1cd93756103851c9a17360c685816b1ba93a5e04280a09d2b185433582749d2308847014e7b83e6079437447039cd618343814e69821218e43044e57810a399a728c0850139392613e827b00ed38d61f18482813f02f404f4e17892a120a703c3d105030e9423b427f850209fc03b4e0581b604326f9c4b107d2120a38ec21106051c46102851c8e1702ec04f470988aa1772341c5eb0d051c1601c8e348e07179474a465f84d6197a28bc5ed0a2d1bf62e88e688df715b472446f58bde37ca379c5eb1c091bc61918e168dd3133476246e78bd6381a30cc4cd0c31075e02481d68dc300bc74846d98bd63a5a20ec02f08391b562b18e568da70c7c72846cf8bce39ea26bc4cb09ad03a601680e889c3133427041ad805e06b20d7c02f035d06ae01781aa86a300c41a8408980560222045c02b01150236015808c821300fc08440ed805a03b20e5c0410395073602081cc839301040e440ef805a03ba0e7c041039d03ae01680ea86cf010c1b3436980860da21b2c04306c90dae021836a8bfb179c2fe44e3899a138a366c7110da5185e38e86168d431c7436c40118dd2004234bc6e90d2d1936374864c8c4f1ba431346698dd219a234fc6e90d41181637e86048d2b1bf434a46558dfa1952318c6fd0c611a4637e869e8cbb1a4432e463f8d2218fa358c6cf0d6118f6367863c8d7f1bcc35f46bd8de61bc2355c7050e0519be382866e8d331c1436a468f8d1e1a62351c68f0dc11a4e34786bc8d1b1a3c35546878d1e1a8a336c6cd0d1919ae366866a8caf1b3432b464f8d9a193a2c5c70b0b15194638586928c3f1c2c34346038e12180a30ec7090ca1163637d858c8c2f1bd42c645358dce14d2148c66d0521017630f805c8c2b187402e460b8c2e0172304c61500b9004630480108c0f182c00846058c0e00422c5c60500210c062538327027a0bfc2c585e7060214cc2c2852d0c021b0638f87110d8211fa73ec5e71cf90bf62f582fc860717ac18142ff8bd60bfa2fac5e50be918062f3860088f7)) (q (ReplayFast.packedGroup 6 0xecc1e240059d3a001281fc34306a540f61ce903b88720dc281cc2b1037540de21e902ea06b00b40c686410c8618bc12a800301d540ce1cd83549e1707d4785461b805a186a818c02d02420e2430d502f825a3d62816c37b067e0d941a886510d391a3e201868e810703040418092a057032c15380e8a0530e6c28f5027825a10f408750258c2a19e4174502380820e0426f86150cae0732810c027037538960758e2508b9407e06d8e4ea03b07ac16682e88d3f07840c881ae80031a7c709800106c93bae1c78eeaa03700c41c28e12a03310a4584501789b21b3436d5015810a3982809c54720252b968028b3f16ce0aa45724ad7814e2b5a809c24312a60902808c5731661403e56f900d82422cca521c4ff14850236058808ca017054c5855003899e400c50a8a1189f22842801c50709f6283a4a3c4cf1286251c27f8944a00340045c8838317413ab68018ead16993d9e1548f66a013049408e8aee9c5b151c26784d31c5a07627c4c0b91f11401e01b803304853e0e70985db0cee0bba533c0ad14bb01f4044495389a63e0a310c4cf14ce188452e494f92a6253a802d00515ce0a8c5705005854a0a9c5a04ae396a60a94571500383da079c59d500187160e1c5c54ab9815a02d455c40058c5e00127ffc41106ad3ff652c8a5d09fe296a7fdc2b317493fbe020803d15913e2603f809a94cb15cc7f74a6394c62d940f18b5c94c707c40f38b4e94b3133c52c8a650a0e298a574c54f1f112936574840116fd291e52384f91499254e27c89529ff325144a6c4fb12992e962698ba49fef13545964ff58a6611f27f9c4d3040206ea7f8cb2d08022cca203c4d1080e0d527f7c24d04e53fb61cb83529fcf00d47f34feb9f22392a7f4c2c504bd2e960ff81ba972f2c9c58e82a715bd2c1e5cb8ba508522c1a7f3c0d5010239827f2c4cf00e601c428c4fe3828a05040144fe18abe170c7254e419c8211727efc6150cf2389a0cfc19f05393f7609684411fb70e4c2364fd98d2e1ae27ebc62f01d13f560fc81d89c8b04a47224f0b833206da14cc2991e153b9e27a8ee709d93e862d78fa08c27169c30942238a92088c11285169fa70f5c23f4ef987a2128c77c4fd18b9e392a7c7cf8f0dfd3b362eb8ecc9ea7133c2eb83e11ea53f3e77885f88dfb133437e4fcd82fe3092140c5f51c9a0a0238bc60f0aa21c5a770c561099a13fc77046a18d421c327e5c06b0219184e24583ad0c253ad62e68eb49f9309547554fc78a0e17727e2c2a309b13f0e2478e089f831c8435585dc9f7f3a3c3938e4a9f7b12c406c4fbb815e09c40448e9d0cc93e7e7cf85dc9f73392c29682fc87f319bc3558ea5055a0fe42f04fb78bbe1aac3774fb59ed2392a7d9c2870c2d3ec61cd83529f5f083417e4fad84d215da7d5c19903a93e262af85c30a0e3e247254187865a061a7c8cf910e453ea636686ec9ef73dec3904fa78a0e13647d1cf9f0bbd3e8628384d69f3f1b343804f999bea392a7cbc29701e20afa7c9c3e3092e3c527c8c6bd0aed3e3e6fa85f89f1b16e418985f69f17396c2fc475f8eba1d7c77688d89d9b17bc7664f899cb615d27c3c5b70be93df606f80dd0b513d7e0e486089cbb100406480ec9c5f0ba433c86348d1f0dec19f80eb0d1e0d420e4c61d0392091c04d443f89ce10fc1ba4e23815a00ac01f80c90c3537c602d805700a61ade35b845c9acf1004335c33f06a109ce30a866b04e51a3e34786368c4313e453244b98aa239721a6c38104a9063e29d85490479035e178833c818707ac017803f0232384a02cc2071ea1001e1bc805500b23e3c7cc8d6b000e35240c780c3017602fc6b48c27178a0df41c1807b1ace35941a0835507e6103464380d70116189431880eb018e03240878cc8831f063c6b283830c4235a20c7c0071a923e3c01c818f1ad20df41c58d671ae20814711418f8072001c6a48f991ad63e3c1bc818f040a01dc0228c27008e12e4664418f9f2e38ba003cf5f1ace0dec6b2837906b23d7c6b3837b1aca3e646b5837907e6103464383531ebe359c1be8d69000e2f141bd8d650182063c7c7801b004237c40498201044e0d346994f5f800e2f147cc8d6b0c4235a47c68439088216246648f891add39d614b82f28ca702e47be46219f3213146b5400786f218840038d711c5e0e1c7c5462981c216a2310cf991ad60de40038d711c5e0e1c6b284631dd50ae606480ea81af3e646b5843908823e1c6b74007800e34cc10083790a3d013e100802301ae0ae40dd400f8402147a003c18f001e001c643804f040e39d2027c0351f3235ac7c783791c4601dc6b3837b1aca10343294007831e003c1158f8f009e06440038d3f009207ec6f88f5f1ac9013e310818f001e08ac7c7804f0c520a9c6a982071ebe35943298df09ebf3e646b58383080635a425f8d6c8c53016402a805b0356193c31a8629000b03a400280888ca70de4329404f8c42063c007822b1f1e0de41a6804f1ace0dec6b28df10ca7006c1aa4621831e003c1158f8f07e60d340278d6706f635946f88047008a332461380c900f63e7a003c05900aa001c0058f5e809f003c0c78f8f009608ac1a6837900ee00547cc8d6b00b21884319804f01d5188602a8fa2869b016402d81fb040e34fc6a98191054e03bc7c981aa831f0de46b88e2f070e3e546b2404f8192) (q (ReplayFast.packedGroup 6 0x16c6d78393004a0dc4220843920a2336a02dcd4700b602566d8801d20be0fb461d405b802a00246dc8c97005a013c6a380b5069a3aaa02bc07d20b1005604a8c968013325c04a800900ae362c64b8019002a016c6d983a11a8e038403b80b920c103866a383a1009e031c011812d0266336c6d382a701d218b431a861d0cf240746d580e103aa096c83040e19b3a3b247bf405b992e016c01280e1018e013c0728db12062042e05a8d4681cb0e7c28f40e187e60daa004cc9700b62f541228009039e36cc090810b018e013c012823b01ca038430d837f208d042e02780c706f20e7c347861a81cb2f541228c970012073c6d985970b2a08ec15a810b01ca394461d905f1a8d08ee063812101d618cc02d804f004a028c80d83531b59073e01283a1081636b411d8cdb022a013c0e78d471b5e0dec711423b8742016c02780c70032005409680770146025430d837b1b5e40bc7ee4095823a351a004cc9716be2d8400481150242047c66d8db31b4e02547be400997aa002405180e1814a30ec00e809c80132f541228c9700b6031c027861b06f203ac3198627003a00945af8b610116002403e807b1a3a30ec06d80e301c2336c2d4823b1b6610fc6d7837d1b620fb605e809c8477031c027861b06f203ac0168025047636bc2738372848b325c01283f3048a36cc1b5c401206636b2122c3f3192e00941d082451b6a100c82d42458742091466d80db025a3474236843d1a8e059c6db43658cf20bba122cd47096a414211dc37f06c9037e11d853d0489015e02b8d46812b110c7eb405b80460fb202bc0250e0a325c02b8cdb023a016c02780c7003a006400a8023012a0dac6d8839f00ee04b46d9840107da037c30d43ed808601046d790651b390dae04a805b00ae336c64b80b507da36cc09683a106d50fb605a811d009e031c00e84010c3600f48344095992e015c66d80db1a3a047402d804f018e0094037806b014602546d8836b1b66100430d804302ce36bc7cd8db686d7325c08e902f00ae336c5af8b6100b6037464b802d009e008c7ee846d1b5e107c221843d0086419c6db8609037638dc1d9869b09ba0daa04ac0a3023a013c06380bd187600f430d8401080636cc25f8db480b7015c66d802516be2d841bc84e91b5e016c6d683851b6611041b84057804a2d7c5b080571b5e016c6d68095070a0e0c6d98db1207a1a5c6db409580ae36bc04a81cf9a8e0e54012816d207636da04acdb316c22d7c02b8daf00b636b41ca8c97022a00fc07f802d009e008c0dd829f052e397431686330c3a384c05183ed1c6e0afc26e84eb0b2a367476480e5039e025482943ed804606ec1ca802516be2d8428d84e705620fb41b8405b872a007400c801500460094819844f03760a5c2df8fa50b51015e64b802509d2016c6d980570e0b3ec46d6468f816236c202bc115005a008c19f805706cb10a401f804f003a18b4319869b1c260d94051809720d1016e64b8115018e016c3478dac89d30dfc1bd8db300b636b206fc0a720d1016e1d08023004a40cc0dd82971cea1c1202bc4e91cb9013e01181df01be336c8368da703d607cc6c58db900ae0e541d0839b1b5e36cc6d6804f192e016c274c29f0375013e8368da703e636e40f58d8b03ca36740ef802316be2d840274057a0da369c0f98db903d6362c0f28d9d03be008c5af8b6100ae013e02784e903b1015e8368da703d6362c01181df037600948368da703e636e478790331b5a325c0f28d9d01be336c02b80c7053e0a5c71b84eb1b5e016c6d9868f89821a3c6da4f0fa0da3d4c14b8f0e9ea7008c8368da703d6362c0ef81ba9ceb0e6c5b081331fae41ac73a8f530a351a5e0b68d4680b7015c72e84010c661a5c02d506d81be336c8368d469fb33f6422e506d82d60cdc6d5506b82660bca832c4eb03b1418e00e906aa0a305b46db405b80b619aa7ebd02f02660e842364d67872a0dc206fc1df1ace369c09580de9acf034c64b8d6700e604b46d990631a8d359e0f98db903be008c0f28d9d03b213ac6d7802503d6362c5af8b6109d23df416285bf206636b419f829f09ba034c64b805b00ae031c6b38db3080203b4316869b06d2107c0884d67804a07ac6c581f31b722d7c5b081df004607946ce81d909d23df416285bf206636b41d0846d03be107c6b38da701bf037c1794d6781a6325c02d805703be031c01181e503d607cc6ce8d8b1b72076427584dd1b5e0cfc1628369053e3f5c34e40df8256359c06f8b5f16c241446ce81e11b160ac42eb8110a0a3036c68e81df004607546a3905f02ca414461d4d6783be008c6b38db903ce41926b3c29f01a6325c02d805703be031c6b3851aa0d7417c834c09d1875359e1ca83a1073636bc6d98dad080203b431986971acd419e06f8023056206ea832c1d91b39418e090802520ba031c075862f0c82014c0c650619876417e0b4816319b6036c68e505d87e6100482dc3551b594166058808aa0af01f404550438d521a9c3488e9d208641561be8364a0a7394461d505184b636aa827c589187541361c98370a05f40bc25d8db6a09719040c6504981a6043a817c463205e351a823c3711b5d40be0b3816d19b640bc68e504587c61212821c00901150d36021834c856b005400c8076853b067414e40138026005c03b42b1856a0ac42d4504186fa) (ReplayFast.packedGroup 6 0x3d0c1338589033208fa83dc14704423cb27a3c5dd07fa135a266c4cd1e8d41e631886a89c9b393477f5077891e280a83ac3c1098d41ce32886a6970b00cc01a8158949b29345c2507187ea17822b7c56f0d7d41be7de89f487ef17741fb8e3ea0db012402584f4a0d7152411f46138aba184a834c48f094a381a833c5c9050e0fe2832c1471ee93a7e74f83c489c7157427f85c509c5418e24a81471f79418627f85c50bbd417e09e901c8ba313342e847098b621c227dfc5b11f7d41662d890588e13171c384505d80e601c428f447d8cfe11f482dc52f1d493e462778f9109e917462e88ea4a0b313342e28f9aa0a7193c3034f7d852a3df2364c0d501f91b0e2f586c30d923a94747853106050fe62d883f8a0a3361c619818119a53df610d8f7ca09f14ec2a48242a093074c0d05047806e00cc06f504385f63a9281ec171187910c62e38430a077153c5055039804a053281ac0df029e0aea7a6c5c91e9940ce05f8092a05f353c6888179198540ae0d98242a053053c15980de9b5b33340c08c2c9b0b309466381811ac133c66178ccf0302361228bcdad0a2e33c26d6c16d02d231326accdad1ab233140c08c229b5b36b4675817117fd322e6388c8b03022fba811c2130c0540761e884a5074a11fa68ec17117f9184e27f85768447088c3098e6c951b36dc0b38d1c95072a5c54184fb15192a462838a909f4f153c7d350178a9e141c71f8fa99f5215da76aced5021a03d415f434386860d5a809c5630aed3f760af80bf1d8d3f661a183549faf017434683c49fa312547de4dbf9b7e32641ff8dbc9f7f171c22a85e09f6f04c407e4faf80960dbc0144fab9ca20972096c12d021d3e9627f8a8084cf097c7338266887710ec72784509f4317142ae84ff09c63b7c2ef4f9b8bd20f4437b42b98b620ae27c8c3950a3d3e1636b86bd09b208a42bb4f7f8aaa16d426c4487892a0fc61f78fe3090a121c1f883ad00510fbe1f783ab09053df60d981a09eeb0a4c76240f187560eb47f1802901e2056a790c5a70905094e7b28fe104da09bc3918f210cc2010401e82529d1b17dc7458e8c9e433f8439186d71c7e1c843558f650a0e170c7b985dd024e406c33b8e268a6b0e9429a8f209ee7141c7b3cf7b1fc13d962af854f1fc2141c7c845d389f6174a5eacef10e1a14b45ea4683894e04f42ff85fd0a5a14ac2c186829ec312547764f538b7a141c770436b8ada12bc04c836b0c013cce2a789e69e633edc2bb4f038a0e0caa75fc54f09f2405c781432b86563b847b48fe08e330c5c105826b0cfa3afc32ec65d0e313bc67788e4a9e1f15442dc85c31fc2141c39187210e3e1b5c355860d09b2177c15185f68dcf3e3474586e69e0713e42e94f0185120c447d74a438a0e290a770c2e10b92177a6d7c5e71b5d13ae2a884ea9b3b15446ce44bf870a12fa04ac0b101293b4e0f390228003010c0004e2d8a7238b2764c5d51e6136e62e78db88c7f0e3431f423b8b8608ea0c3c4ad030d160629485809d8717547b0465f8ac6197a6dac28b1b6918a62af8fd081c30e340704397823e18a2060c39701813aae08f902a9d3307847b3461189361842381c48f0e0539ee2e28ed29ceb07fc81c4e5d82524122721c201205138fe2a78fa08dfb14e480945678ace1bf21c8c3911f3538e60fe8f649c6f02ac7ba4e2b816e3dca712c5cb1cf5388e2578f328dd3172c37446198b9618620ebc1f703ad1b4e2f586d283eb07d47d544078732101a70dc3911d8537e60cc8e429bdb0e3c71f4de9806e38e26dcc3231f7e394a6dac20d06460bf26d7c4cd1bf239c26d6c16902da311a275cf011fa10a5e14b84ea9b3b3bc47e84c69824238921dec4a507792f5633d82fc8a4314842938f8496c3080c74c4a578ae213c2517c1fd036d289e102851e8e0b0e74236469b8bae13ca34bc03f02360952347c1910359191605e8e508c7f07cc093825481c3049c070463781763b6a314c2a701dd030601c80c100ee189e00d83528c3b19a432246098182024a28bc171180113ae14a802889d3009c0dc41498a2e052401444e787060ff425fcfd906a112d62f78f0288873b14715843f828604fc730443d87220dca132c265144e129452b426589561284517425d84ca150c12e42518ac609420c3c1870c7e1c9c70d43ed895a0fb221cc7150dae136a205c4d106a90dae1b5818887db3d3c0c3836b8c7a1c9215cc5d108aa3b8215ac5511f1908ee2d68fce839f0844378410b98d237b41da8de881d7045415c40e3888a043a04ad0410766410a02dc0e30c51013e03d804e801300246a3404f814a022a004c00900da418a004c00901aa034c68e8cdb02c2351a00ac39300ed00260758095001236e402d8db3071a005464b804f1a8e042c6d684012069042e06d8d1d071a013c063810b0c36010c0b38daf1b6e1114775410b871a00b4027823b071e36bc0218fc881d7351c05380ad01d503862ed8460812b00246dc805b1b660e3400a8c97009e031c0128cdb007e02546d684010c36038420f84291b5e0dc41c8810b1b6103ae8278bd481c303ac31b8693071a117204accdb007e00246dc805b1b660e3400a8c97005a013c0e78d47056a038404a42b5871a08ec01f802d009e0e5c6d88245816a3f2211dc02520b9073e012841f085236bc1c7837081c302d4720405b9a8e)))) (q (q (ReplayFast.packedGroup 6 0x1a0c4a444918d56172414585eb115a3d4c37c85bf10e1107620e80d706460bd42b289e30f9610ce2d68ff51fc21c8435587230dae17247b28f7315d238fc5c280b705ca0b8c80d86cb092105361918fe10e3e382c39186d705160bfc181831b0a4e0854344814d1491107617a856513d50fb61918fe10e421aac39186d70b920a2c2f584cb0b5e3d947b98ae91c7e2e1475280b705ca0b8c1c283d71c81053632585af1eca141c20e84d881af285c46e83130b5a37ec19185c9051617ac24c83ed01ae24bc39380fb02b627cc09b867e81af126417a84330b7e03ec0ad8137039e035c706814d004a0f9c36140d7893203ec0af8091006623c43b08f9308d211ac199827f01ae01da219c8dd062624ba1f6cdfb142e126446e83131bae16b419185c9051617ac437872701f622940ad813707da19fc45443ed893203ec0ad81370e4e22943a887530b923e4c44d88b508a612a43908725020e0fb433986af0d5618f416a818b0866177417282e3014e0e047e443ab847a09040d980290756020424446c3882e106c23483528cff0f5c24f867f0d8639ee7a5847e9c1b124c1f18f9320ea12ec2414dfb93ce1bcc17a856513cd375e18a88dc8df31aac37c4db58b5e0c8c7f0871f1c161c8c2af85531b692f562f5856d04221afa37cc4cb0b5e1be45ea4dc98b663b82342c1c10d0936d67c28db497ab38fc5c2834b08a6104a5c2c5af1f8d28e61cc841a8d0704dc70741ad832206b2180c3011c1a1a0a393c49907c2118c78a46819d1e1c9c340860f07ae127c300852b08fd255622585d71bd919fe74787270cfe0f5c24f8f9f1d4923762e488dc91d33c1c07648dd8b5a148245fc4ff0acd22d67f08e4b0ad6226a0d6c6570c9e072c73d81ac908b00bc26d88448a430a2c19185210bee2e14729488d8bae1a162b884ee8cab01b403582f285670acc0af458181aa3eda2b2cf990aca27f4191828b214627ea2b2cf990aca0a2c1918ec313e6428c4f845658646195434285811fc21c7c70587210516428c2af84b10bce17242d884951f7a37cc09b81410de21b4c298820d1d4a28d47f087210d5617242d884af0aca0ccc45f8dd705c241c22b2c5410a9214ec2b283391d82224411e82410756066484c45658b9216c46eb856507ea37ec438458189620fa42e485b110a621444aa82e10b020c4445a8495075a121c7de8df3147204dc29d85410ad6388c25786f10e4214c410886ab1dba23fc2f0827920fa0fd419b8dc88d0b0c8c14585c90b622f5449790a31259195644688dd06463f8438f8e0b0e421aac33987230d7a0a2c851855f053e12c42f385c90b6212547de81370de20bfc36985270a62085c10a820d06363d5475286890d0a13fc28883d507a619540e582d9007e211430148dd911a12547de8df3147204dc2b586f10422083447f907511692236191828b0b623a2c44690a31fc23fd438f848d1c163ef46f981370da6222c83a88da911b0a2c1918e8b096212547de8df3026e223483a83331d2e237447481cf8ada073a46ed08711b941d629d8549200e150413c818f1d8206cc0784ec3865a3b0a7aac5dd0aea114c83a465b84d63d52119c65b046542a62eb844a8c3313fc30c4f999f320cb44d74f99935e3e644d45087813212bc62b4f99935a3f8439086ab0e461b5c2e485b11fea0c344d24f7981323ce27abc2e11ead394e2908ef08a470f442914b858e1a14b433d8e528e1f172422a84a10e1d0c362d89086802f051c5c2830d1ef2057400b805f1eea024a7bcc147170a056c186801921552e0e0a38b8502ba0c3402f809288fb0a2c2f4813d215211f47bc40dd81ba044a294c7030d59148e2478b830a4614a47cc85f4a12f15041304ec39d8612b43579096a15f0d6c27b84f287ef15442f285b10bea3c7c38a87130dae1aac1fb4d9d8abe36727c2c5071f090aae33782aaa15b15442fa50ab80c203f2833c06b05053c7e2658f1f1dfd3ee60a390931ced1bce2e185b10de53c067808fe08b030b84191828b0b8617ac7dc858120cd428e8518fe09d8712b47614ff58abe13aa7cfc5290c013de67fa830287ef16c428383f69d930fec7644e8b841a0c547b78e8b05f93b262838f9f1c7d0c2614d83088de7129c3794e19838e138a379c321051617ac1e8813d215211fc299852f1c321bca5c1c5e50dee3a9438f87131ef116361458455079e17242d883211d922e0c2c650a986420a2c09e86c2a14f13fc2704eb58b861b9270ace151d6942961978e4aa147141c26585c30bce16c439187210dae1aac1fb8ea4a1430c9c7f0509f82e2312a780c71f1c163c02362c6c50adf0e942b7509d8a8609027bccf790be90eb60a283ad0915426e2b584af0bf1159613c82410b123d0a272c56509c92f561938313051214845ea8f8c9edf0c547b7414d82b6057c040814c82af05340ab4de98b2637a415e50998b12098284bc7210d9d0eae2a483ab075a401c0145095841a3a3236cce8b0db1424e2a48488a12300dc01a82c299bb352466e81691879423e2518e06a11b127c6ff508b9bea3f82844c55f0aa23bc2843c5071c7e0ff42ee4f999f321c327dcc67f0e423ee22c0c5310b01421624785f48b0b04f42c2905ea107129c6ff5081828e3caa83fc3f90e2535b662a8cf902d235b2773cfaf1dcd3ece2e48fb288630f3c218507d8432) (q (ReplayFast.packedGroup 6 0x1c8436b86ab061906560788083091a16ac2ca8195083a26b47dc8a011416129c158419581e2020c2cb85951516218442f89cb0a9e141c2928efd060e3cac09f82990286241c45c85490052158c13586cb202e17142e3834b152a29ac7d7834881e3286c041c48d0b7e16540ca808321020adc2418485143a1fb43f889ab068603c409b832713b212bc6e88e330806223c65381b305fd0ade0ca80830b56126c2588a09143a157c84082b70bfe420426585e50e4225d42e789f5079e3a9414589aa856f0c9c19689628563141c18d869304d20b6c19e4083832a42040418507029b269406c897081070654246814d056e057c19d858f0b2a164c2c882b105b642042a885e50b561634241818f0106131c22980590bc61c1c38086d70c1a1ad4379c88b1ede269235ac4d70806323465781731951163624d84bb09621a4c4fc89af0b1a25e2349c5c31ef63ad217bc98f01b227020a6c1950aa20cf4134814d21020bdc18d868b935e0f0606c89788637170c2af86ca85ef28344d285c30abe0c9c7f5414da10216fc2838a0d134a05344b84195891e065417b850713f50bde24789fe832b123c4ff8551091e1794246829f0b5641dc2e1855f0d6a1bcc38387010dfe1b5c35e860d1bea15dc2ba85f70bf23f841e086930936131c22989fb1efe0c6c0f4819505ee06ac18c864d0d151bce2d590770abe170c2a885df05b60cf413485770dd637d484d46cb8aee405c37783fd0d562e1235ad0770abe170c24785ab0d6a177c2ee82db07fa0cf4134901714511ad62af85510b561c1c38086bd0c1a15dc2fb8693112e3bf44d180d912dd1a4e2a885ab0b2e09ac18a8f85137a14944764683948a293c27d8a4a8cff290c523467b89fe13e4543430d8b860c3232bc4af1cf9192e20f84b28c0f07cc7e4457d87c6124c24145658b8617e2298c5ff0e061c7a291c3990072011405d8b6089cf048406588e885570aac38944e5826e3cb2248c0fb0b7e3c2223ecea114cd11d6064861a86030c9c18044338b4a37a2211c5cb09c910762a8903a833b067473a43f780823d7a1f6c4fb15090f6624789fc82830c4445c40d987b2036406b85c9051617ac4fc8455028228621e1c07307850f6e27f84fb12890f6606b80d907b2172406b83db0b6217ac1458f1f14190f661e789f88757285c2838a0a82830c6c50640d986420f6424a8df30962036409b83ed02820fbc2d880d705160eac1ed85510d620c4c49a43db81ae287a1e1c06b07950eae2a4853b07b20fa406b85c9051617ac50f8e8b078627743fd87f7141a224c2b083ab063609a41ed43c38b62035c2e4828b07ee0f0c20e870d0cf61b4a20ec8fb20ea22ba1f6c0d714310f6e1fe9016863716c4764831a87b3035c50180d707b2123c50f43d987a216c42e4832108f90f0e2fa855114310c6e2658f7717090bfe0a7904e842b382c7358e7a839f157c2ba40d787b204f406b41cb8932383a06bc3d90646035c7f0871f1c1639ac14583030a660f0c0e5857d0b5e11fc2518a3483970f0c145832301ae3f8438f8e0b0606083410a82170a62149c17f81cf07b60f642e487210ce60b6435585eb1d4a0f7c1ee83d706360b84770906105aa0b4c2f085110a1e046c0e5845d0d26196218dcfe10e461b5c18d86890c0a00c442243c3829a0f642f5828b0646035c7f087210e3e382c18185310b9216b475283d707ba0f7c7fa84710a4e18347c68215042e14cc0e783db0e461b5c1e180311c7e1df4393882487870a2c2e483231fc21c8433982d90e461a942af83ed0c0e162c32b869d0d6a1074288850f09fe072c1b482d305ca182c1e189390e4e27c21e1c3c3077510767f087210d561c8c35e855f0b9215d42ee8f6707120b9422e43db8de60f6216cc041007e0b620a6c3d90646035c7f087210b920a2c2f5814d0b5a148c7fa83db08ea3a9426589e287b70c8c7f0871f1c161c8435587230dae172414585eb060614c475283dd07ae278c7b98ae91c7e2e1417284e6829b0f6c11383d901ae04f41918fe10e3e382c2e4828b0606108c298814d0b623e6a1edc3d901ae0c8c2e4828b07b616b42918dd711421d143a083ec87b70f6406b813d06463f8438f8e0b05160c0c211820d029a428c45643d981ae0bd42b2841d092215441918fe10e3e18347c6849907b204dc0ad80fb07b50f6606b82f50aca107424883d90aa20c8c7f0871f0c1a3e342d684991c161c8435585c9051617ac18185311d4a0f341ed85bf01f63c540ad815f0d86114c234846b0066024400d85e104fe01dc16d81b520690f6e496876f08650f662a883231fc21c7c3068f8d1bae16b424c87210ce61c8c36b85c9051617ac32585bf0e4e03ec37c88a302b61d343a78e81026e0c8c7f0871f1c161c8435585c9051617ac0e783030a62085c10a8ea5079a3c5422983db07b217842ee860705c613fc32b81ca8c9721b439b84328923107406b849906463f8439086ab0ce617241458491026e056c07d893305c23d4c16a8a731f7a041c52f4491892212641918fe10e461b5c39085c9051617ac0e78423126616fc37c8a731c1a23e2211c28b06463f8438f8e0b060614c40e787210d5619cc2e485eb05c216cc7a98ee11e9a418416a82d30bc223e427b8a7f084607044468a5e892312641918fe10e461b5c390855f092208347808db50de2) (ReplayFast.packedGroup 6 0x276a129c3d304a626b420e8f2307f51076068825307a626b42e18eb50bfa0cbc79188fe87f70f4c470872307a6094c06880010b5615b435e86d707f6153c28386930aee09ac26c82db04d222440d190351ee90fee4e1885110a63d8453a43d98002034404c83d907a6285a1ecc2b11d690f4e0688099000216ac1e985550b8613ec74287230e421c7c36b86ab0c1a3d1c77f43d387b21074123800101a2170c1e985fd0b5602642aa8f3d0562123412985970b2a10c422d83fb06920cca22dc595069226ea218c0d10b8617f439086ab0d5e026400085ab0aaa3cf415885e7099610c21ecc0d10b8602641e985ab0002155479e85fd05620f6220ec0990b5603442e180010aaa0f4c79e848d1bfe094c2ca841d134e0c9479188ee883b000406885c30bfa16ac04c85551e7a1c8c36b87210d563d1c27b86af056212346ff82530bce132c22d841d08630f3c2188fbf1e4e25ca22dc9a31e461d7a20ec48d0b2e163c20e845b096237cc2a0906d09de122c79181d30f5e121a245c75f0665116e46b907b1341107624683fb210226821fdcdf30a92380c4d443d38132034400083d30e3e183477f82b107ab0cb44b943d381a2170c12985f90ad615b4196895f1e4623121a4c495064b051c8498f2c84a7094c06885c300020c9c1928f3b1d710c9606882fb81ae25da147c123031a1c6c17442538002034404c825308b60ebc14780d084a70004068832701ae094c7b2897284a7034404c85ab053e00041938253051f035c4b9425381ae170c75a854f0abe428c7b98ae90e460bec0f78e27016e3e1412986770cd209c2146c0d710ed082622c845b04110266068809901ae0c9204cc099069108260f780b71fbd02662df89eb07a616fc79188d50132165c77b800101a2170c04c8efd063a17f438f860d1d7239ac39187211eea04dc17a856d044e034400085550b86179c26585bf053e16ac4f083190d1225ac3e387cb04121afc23983a707523a94146828e841314cc107821308fe0f741ef860481333c8c06880010aaa0bd42e185e7099616fc14f85ab07aa21947a4832f0ada1c8c38f8ef10dbe39ac43c85d307f6227c18c86890d222254352856f013208242724099874a02641de847f1e720f5c1ee8f3487f71d0c3a38f6087ab165c1ea8e7f091a2e0a1eacf23000215542f384cb0b7e0f5446a8f4904161c8c2b789cc87ab16fc4f043d381a2170c00085bf0b56155477f8f3d0e1a0cbc6fa909b1e4623921d7c5c31d6a3da45c243498b7e267a192c5bf12d5085e33185fe842308442b74189891e27a2068c5bf13d2276450e84af064a27fc50e8a150abe00042a785ab143603440c98fce81a30d2400089d9075e04dc24a855f0a9e179c26580d111be41ec4d583271cfa1c8c390871f0dae18340c482fb0d7e0e8c6f989f48313000477f818907f6179c26585ab1d4a064e2e78974831319cc2af80010a9e179c265829f0b56135c26d850b005e25d42e786f105163a940c982170dc20b641e983d520a503462af8f49065e0264391871f0e4a1984705863d075e04dc0a3818b0312045c4d586d31ed61c7413780d1031a18ec08443af892a41ba1a4c9d90002179c26585ab0b9a397c1e787211d4a1fb43f88f6113560a2c4ba43438b9a4232192c5bf13d20c940008555143a3f0c4ec4325943a00042658597152e28f42a78325138e3c8c48185610bce0cbc1a1901d026e3dd473688b7041209ac29a43438c1e1c947118996864b128c2c2431b8abe17fa128c20b04d60942140c3d1091e0a0217fc20d062a3a3217bc6c520d106562478e4c80030004504414d8b9e1482000c0010b7e278a00bc2770cca187c18c4001941a170c000870d1bea005c041c56d2149005e000870d1bea053450685c31416020c18e8017119a420484188ec8107170c725856b11cd005e1938a0c800328340a680010b1e005c0418195002e1bcc50541958b86236c4e98099095e3d2439086af0d560bdc0ca89a485ef1f643ee8f7d090e12c44f883cf08aa1c24857842e8107282c50685c30105005e5058a0d0b86165c00b8ef70107420c4fd40178b56282c50685c30b7e0bdc0418f37091a005c4fd40838106229a17bc48f1df23cdc44c400f872a003a15bc48f13f509260fa81b51f21071636c8f6e832b070437d40f189360c32041c5970635000650282b705fe00040e382f7032a138c73285fa80030adc17f80f101060bdc000832512c1020e17f85690b8a0adc50585ab0e021bfc3068df505ee392c04183250bea15444df40f185fe15a42e2831d01e21bfc6fa8e4b141903c618e85c501e20bfc2d585950b1e000454284ff0bba1c242298a610962111c24a84831c36131a000ca0b053e16ac50385690b8a392c39186bd0dbe154427f84e320c217747b685770aea1c240e2845908b609241378e271b5e19dc1d7800081e303c44fd42b785fe03c450682b714da26142fd87230dbe386453742b7941a0bfc15b83430f3e1e847b043438bf61c8c36f8e19140d0ade41f883d1ec103c617f8a0b0b56123c15b8a81150a03c40e3898e86373bdc445428f851e1812186c5970b2a051c736854909150bfe46d814d9e46053215bc5c32106282a0cac9bf01b2262a078c55109c61a842fa4083940e020c078819501b20adc4c682b121410ade04180f1032a03644cd42b18e46))) (q (ReplayFast.packedGroup 6 0x2d4c0ec81dd04b6076c70e81df03f62b3c5af82bd16fa02a43c2894b0b2213f474a412985f22d9c18684cf09a60b740948b5303b2077412d81db1c3a01c45678b5f16822b9476c8afb02ea2c4c7f38ab1045601ec7dd412985f22d9c14f84d3059e2bec286810d00e204a40dd90048a1b0a7c17c8b67099e134c26880d3200a3fcc0dd8b7d00ea137c1b98b76861b011c024875082830c340e3853f0a8e14e426781410dfa17fc13c850d047917fe2a385a5120e230418985ff11a105062a385a5028214942ffc6c51cd9050636989cb0282256a186c443038e0be42d28593057a1a44129c4d30b260be42d282bd0eb206e403a830d0a661d7c267859305f2169415e8e1d057e094c29f854709a219a47cb88d11cc20984042845b06e617fc3b181610a691d8e57c8b0909be2bfa3b0c33306791d7e3ac8a1f062a224a3acc59305f2169415e81a30a8e14e42d584ef048117fe5878af5059e2c42277c5a504a6164c27745ab899e09a413c88fb120e24043a285550b5617fa348c4cf1c3a14fc2a384d300c601143b281b904f209822ffcfa91efd110e2678a95038e23f417c85a50b26110c5b385ff0d220afc219875788b61d42348c4cf11662a0426981bd1d6225422ffc4cf0a7e151c29c8279047a0904286ce1d2131110e26785a50a4a269c426884f05f2151c29c8593062a0c4c459895104f214321f6c1a9167d071e1f684cf09a6091c0ee8757038e2d5419c84431382272c2ff85b503463afc4e2444396a62d3c2a385a51cda110c3ac8aab045a1a423accb5305f22d442d284d30b261d640a782bf037a21cc1148b3a888716942a38e6d05f22d4429c8227200e09043ac85a50a8e39b417c85930886053c7844759829e2b8a3abc3ed099e213c4268669134d1d4657d82cf16a51d3e2a385a51e1917fe59d82f90a8e169429c859316a608f415e85fe87db091c26783ed038e284a1f6c2f5099e134c0ee833316a90be61f682f88e9b0c7c4d381c711a10be62d28547066e380c29f833b0df6097c3708b5d16fa2d945c3824b11a2232417c82d116361d1e76b8b088e8b133c47e890109f223ea38dc0ad1f9114d638d8b2e87db14d42678a1507da2a3a3a0c741071a0e2c5cd47419ee22e9a39bc38106fe2e9a38ec4d11fd91c6e59084df167110e62aa85b508723bfa1c3c387071a2e3234fcb430d3e2d5a37dc4cf09a63f5237cc4cf09a20dca379c7ad109e071c3b246f19fe22b7a31dc63b167119a62a385a50cd11ba64cd89130626259a370c4cf0a291b664bc89ed143a03644d74205840a0d3a299c4d30a6517fe36985ff12b51b4e7578317062a248a221c53f0a8a169429c89230f16110c43946cb89a20d5a362c7630eca10fa35acb0902c22c6a350caa7164a08ac58e46918eb21d5c21f468b849a2c82340c08f048515961a5841887b30e941ec427783de02cc13b4441899e13442208374881b10342b24677862e3ac2334c43f1cd918ee7fb8b1c8c0b2d341518b7c8c03169412985470a72134c2c982bd1f2e0c34730808f048117fe54581a91171164626785908bc716942c982be8ba700bc2dfc1eb1f9115be26984d10add16ae2b1855d11f916464a584f912a11636059828e8a6b133c29a458597422eb41db8adc8adf3f8c74145658732102a29ac5350a0e13e45494535899e3e94544453383fa06e2296cb3920222c92295c5a309a2164c1cc841706ad11f65968ab5162e02b408e847c8a1b0904277cf97011e3982272c0db2029108e7428e65084512e66f78c6b076a37aa245c56b0ac91146023804b08a1121625684af144910ee2ce843a88f7124c8224479874e11fa1b5c32f06d5116e0698f2e802b012c00a44318caa0cf220ec32d065e231a181c12b1eb10c061898300858317341604215893e0f5c340821506061c7c296860087f739c473286e885ff156417f43d9894a11ea1a7c4cf0a350d2638d818c868b15442fb432589ea13bc1a28d66861b08040dc42f7989635740b48cee858f398c6fa847b08f214ac2c186008583126c7e74291810200a2129c001006e00d416041c580020a4c8488ecc801f13d400784ee832b30b40bf8ccc81e30d3c28684d680230044163829081a341a44ee4099932a03644e24083892a37ca000c08301a216fc000868b13d900060418a1f010616fc2ca8001091a27b419290768003020c0788a0301323dd444985bf13da00042aa85e509963c8c471820b05ee2772078c08301323dd444980d1000216ac83d88e3032a286204cc08301e202620cac5070ac609ac25c40f1826e020c2df89ed0002065404185bf13da40744ee4099828e280a041c595013210742578083064e0d244ce40838106026425784ad139e0f644ea4083810603c404c849b083a16541fd84af0b2e163c2b8906d0f860d2424a8487133a121410f9049026e06cc0e288868107107421883a301a203c400085550132126c25785c30996234c041872317aa0c344ce40f181e2034404c84af04a510c604c841d0936165470b40f1883a03c404c43d98132126c068800109f6170c2d585950b1e0f6220ec099094e026425789d087f702642df83fb0132126c06885bf095e25ec06b830d13610fee25384af14410f667b68e7106b61c8422386ab1de90f4e2628d7c84a726dc06b897e81330f641298099083a1c7c7358e0707a6) (q (ReplayFast.packedGroup 6 0x2dac08f8003168600dc2728b17019609d40744003835e18cc1a68b63003a2e2c18680f1008e092c5b5811f005a0a9c75580e9162e000c00584e50c1600cc3248ab5045606aa1a6c04704962dac08f80e704be2d0c1538eab01d22c5c06384e500ce0432186c0b5165906be00e8b8b0c9a06bc147c0b701560c345b18ad316ae095e0fb81df84ae39ba0d7c01d171603c41258b6b023e00b47098043008200f45c48b5715a606bc03a8393072a39bc5c68b9104ae176c5b18573142906be016801d171603c41258b6b023e384c02186f9171103c61bc838906fa0a3c5c6401d849606bc0788b170196092c5b581df023e00b426882dd01d218cc596834d16c602cc0b3816102c62e3c57e8ad3072202f404e8b89003a010c0868e4f1c263f9439b434d8496039c12f80f1162e032c5b5811f05ba03a431a86790c6619340ef84cf05de1b840e38b910d3e0ba6283894c811301f4057808885bb092c13a8b6a859708bc43440f1965a03c4053844284eb0a945ba41df899e077c0f98e1f172103c61258b6b023e03c40c641af81ce178a078c24b16d62a7c264864301e22d0c13a829f035d09d61258b6b01ce097c5b181ef023e00b426784d309a23fcc0dd8b9100ea0d3416e41af84962dac07384c9153e03c45a1825f16c607bc32186750c8218bc08f802d01d203bc17782e90006032406780cd0b9216c412a8afd0dee116416587010bb903c632186750c821924317811f005a07ac153839701d20bbc17480030016033c06685c90b6209540d581af0c2e155c36880f0849709d41258b2d066e2dfc0b784438c8a2b4a1f6c22f16e90e1e12c8eda84972cb458b811d16ea032c125862f01d20a7c1548ba516850be62c4816315a509d61258649005a1bec5ab8041061a0be45b181e3165a04741f68247049a2b4c7c484430df62d5c17c8b6303c6010413a802d156a0e1c23e444385f22d8c37d8b57005a01041258649061a078c596811d07da093456982471d2d0fb65c5844504ea3a521c3c4d3044e08ac7c08b4285f3092c32486fb16ae0c3474e82f915a60e1c55a807b0112089c29983ed16850e1e2698e3916861bec5ab824b0c9218bc5ba82a91d32089c8198081162e032c1c380e885f3092c32486fb16ae0c3422182f889fb0aa40744443808a080c1258e9d09a600dc5d281b91c720a7c1138ab5000a297408a8b1709ca2bf217cc24b0c921bec5ab8b4305f22ad41f6cb75045e3a6217cc65305f22dd2186cb8b09a602dc05580b116c62b4c55a8e390ca62dd45a182f9844e3a6213ac37904e9092e37d824a85bb0dcc5c4424b96ae092c57e8115061a010401682dd00de028c3058275017a0be213ac4cf04e90b7612582dd15f9092e1258b7f07da0cd45b143ed87da2d5c0f18b57008200b426783870c160de41658dd5172109d66ea900084972d5c1258b570cca0cec5b181e308862e2c05b8275088b133c2b985151721110e5ab833b16c6078c020802d099e3b445c882cb070e182c1f6c0b316590e1e08e8b2c8497092c19d8b62870311141bb430d83ce1b845c842dd85ba0be6569816916590b7659681611ca22c5a166c04103ce182a165c379070e0e04147c4411711097e2d28593057e254a129c60516e107ee05380b3159507762a385390d01076e27d84f9142903b607681db04a6077418e85470a720c8419488d103f6097c13c823c84bf03b40ee825303b60c8449182dd05c22722129c0ed063a151c2d28e0283f714fc2a384cf1c3a254c12f41dd851e133c26981dd01da076c0fd82cb059a2be402382f911fa094c5a942f983b60ca407641fb861a068c2a380ed063a0c1c26784d3051e077417c81db16a21d340fd85ab0a6507ee14784cf0a8e03b418e830703b6134c0ee82f916a21d341f6874503f50fb6267828f09a6077417c8b510de61802186c2f90b4a164c15e428f81da0c7417c853f0a8e16942678593051e097c70e82bc851f03b418e82f904f20a3a16ec88513820be426981bd07da248a147c53f0a8e16942c98433057a14cc12f41fb96e20b2c5ae41db932a076c3a784cf132607ec4648569131e266c2aa826905f216942c984f90aee1bbc37686990c1a3dfc75c81a3057a1ba20fdc1db05f216942c9827910fa14cc3a782bd0dd2263c17c85a50b260af416e41db932a266c2678993131e13e40ed81fb16ca03b418e853f0a8e097c5ae824b1191076e2678e1d03b507ee147899a81db03b426789990a2a07ea147c28f03b7263c17c85470b4a14e42c981da85bb3ac4489428f8f5a0be43008ff283f7133c0768993131e13ec4cd87ab0f5a0be45c38b7106722df45b28b3903de02cc334896706260a3a0edc23d057a21f433b8912838f133c26981f703b1050601a84d309a2021406a80288253133c26981fb03b103b60e3844302822dcc17c8b67061a03b40948eb70cd104a617c812916ce0c343c38668825316945b384cf0b260af415f8e1d0ead03b617c85a50b26076c57d80ed08b60afa076c33916be03b405480af159e162455840ed85f22d9c09481db15f60ce45af81ef12b6252c2aa85b5124603b4333909504e103b617c8b6706722d7c0f7845b15ce047c3c487850cea18c416e825505de2df41bc80d9069e03b403880c702190b763c2894b09fa09520edc12905f22d9c2d284cf09a6164c01f82cf0232) (ReplayFast.packedGroup 6 0x21456e823f163605a43a340e1824a00bc147407b807213441ab835300f6019407981dd1cc1034e0d78b948017000c2688357008a000c01c85a30b26105c079800b01a63982042c00303b20334070808483b301d471840cd8b46134c26880cd0375021600281ab03be1d04001808515ba2b3456281f3005e3f24084c04302122b52042c1d9000a06ac0ef8741047e02141488253161a0a8c58942538e8200140ef81ab03b208fc1488085007a053c12982750c0d0a4601e8b7116222cfc0f6814f005e182c5578e9d009d077e092815982462dba042c03d03b200140d58741000600e42a3853909a208fc0ef814f048602141a98065071e10fc13a8159124a0454147c1ed1f9105665a38b4502b22d0213ac02f00562aa211fc1630009077e0b4845b15e9076603d8002835702d456b4159876a022a090c02d005e2b82070c0031c6214ac00184d101c20d5a074cba720322e62070c00b008a13442698003007203cc01480d380fe0572066cf1506ad02162d185a509a6164c78a82bd081601d40dc401d8c42296427f84fb14b50036267894705d20072002c003001a2b0c2688fb10e3a2ce40028b1d03da00bc02280390a8e14e426784d316620e2c042840d16660334592852d03be02dc070869715ee034c730807f0d4208fc4588fd509a23c4c29a40e1816e1aa41e440cd810a10345998b311672011401c84cf09a6134412b8b21019a02c4553807f0052034c57b833b164e176c16789911bda14d2066c00504ae02145908041081a2ccc59c8b3107162c740f6802f09a2033470986b906762c9c1ab83f301c103362068b33024e0cec593408596722cc41c58adf01d22a9c0588159010a047c0908b270a462cca042c005163a095c590819100822ce40f6802f00721344305862f010a2c2c0668f9c810b095c59080bb008a02142728af707ee0b441c38b2a82b32cc40748aa701622b7c59c838b000a2c740f6802f008a00e42a385390a5a1a8411f875302b2139457b84d1019a01720acc753154e2b7c5858a5d0c4a056412a8407201903a656f84d101d204840ec8b3281d3011426884d3007201fc01480c715be2cc459c8005163a07b413a80b7164a095c5908191051e03a4319864d0356089c329428f86762e5a13ac275008a1344269803900fe00a40638adf16722cc41c58005163a07b41ab83f30c3509d626880431e262cba002c275000a01ea0efcb271672176c0ef400584ea00145938b390e3a134c206800b1666176c0ef8e3902b909d659c8005164e1c7426884071666176c0ef8fff04bd077e2968a14800b2ce438e8b310716134c26881ff174a3fec0dc829f15be00b41258b33024201ec0028e3906ae0d4c59283f3071e402c05b81f1165e010c2734005805a089c1c585470a722a9c12080b1000a0b340ef8b20803b133c4a78946801b000c00e800c849713440ecc39906a504565d083b5173100762678ded165e0ed400e400d8006133c0068ded165d033e51a8899062a26d2006c003001a0072066c3f306ad017608a8474803b13447f68b30801b000c365800306b6092c26784d309a20d4c03a800d00ba28c2006c4d100060d6c00e8b3506a601d42088adf07e6101c1258b3916662a74055803d099e134c0068a3700bb076429a400d824200b41be85b51dfe10e438981ed2062017400680cf019a1a1c1b385d120a9092e2688fb0835f2e8c2148b04828322741898880803b0d6c1be800302820072045c91712760c54435407b8b4613442c9835706a60e6420b401d961600740558aa700f63a7c045401d8072134c268807915ee00744038fe303022cdc2cc85a3096612ec226401d80f22bdc0a78adf0156134c26881af1fc6007424780eb20f20f120d7c4cf00ca018c02488030a3614d200ecb2900f22bdc400843f13660c54189817f112e24dc00e8b2a828312342d18545026e12242a385a51cda267409e89d08213133c6f640cb960e032c212842715fd032e5c9842d160501e602380db04e9000e5968079171e000c0b88ad280f30a3c58b800315a6042481b8b2d02d22bf2001c07915fa01140018aeb0282092a03cc1af171601140018aeb021200d406980cb1cc22e3c03c807f156a02c4045862b0d1a41045c48393088106be2628109965a042458b82f9035d092e58b8161165906be125810982122cb40018aeb00162b4c0b884bd171d04265c68b2d035e000c57584cf09a22e2c2638389016a0a3c58b800b029e2b4c55a804f0c561a341e283b502122e241c08afc851f2cb417c8137049705740d7c00315d62cb40a88b1702ce12dc5c741298b32168c023804b089904260018aeb02c205a458b800b15a503c60698e608197034c813401d866e13ba005c0450281000e001824b16d6039c0f781eb16c6097c5a14003803a2e2c1258b6b023e000c57e80c905ba03a4319800b0c9a0a3a005c0c9007e2e2c1258b6b023e00b426784d10c5a18cc31c8e1306f240041be8b8906ea107c08482cf02522d5a001c01d1716092c5b5811f005a011c07881af0c660c340018ad3007a182c32480cb16860a9c75580e9162e031c00581ab04ea0fb455a427589a613440198290819700745c5830d01e2092c0018ad301ce16942c982bf0496039c12f8b63007a2dac08f802d09a60b147f981bd16ae2e441138a64800706bc31980470496))))) (q (q (q (ReplayFast.packedGroup 6 0x6e222cc1ef1f91113e2d484130696000a210c5c70dba1aac26684e108421772222cbb902d22ec2221c5af0d321aac26c85df03460b6c084444185c217242f044179472105a21fc491066e0c1a0eac109052a075216ec31305b90fc6024819907e110ee1359012887300ac0188be917be176c5f343c38786131a218c5671cca397a213c0bb1ca1106624b83f8806700cc3344411806615ba00ac033002910360198ee6844700cc111440b8066121a204c0331fb90fc601983f0880f00cc7b0429780660a5a0a4c03302910fe60198eec87ef00cc74843ed80663b2a1cfc0331c910e760198ec684ff00cc13f43978066113a014c033005101de0198076868b08b41148bd0863f372418f86fe842f085c1a240bb817610c21cac5a7087508462f48210864b1504192439389423c6217cc5af05f10e461498108870f0f7423c438180023c221bac00109690d360008f968587000416142bf80020afa19ac0011da90cae2d9832a863f16cc7d9430d8b5e3e9a17ec5c31ecd0be62e18f7285d316cc78142dd8c1a382c1448f8d0a4e0bf2168c1470de90b360b18c0a857b175c83642ad9d6a3aec71f42ab82de05fc6654291824a048c2f0428f8b863f0484d42819a060ed4683427582de05ac6064271809601146be8c31076a35da06dc0db1f963b6a044c22d011109762a7855113190136037804c84af16b42db8a40847f02b482b421587060e2c6ee41fb84f23d0c12e8df91ca9042600082bc818f0cdc782403380661fda03cc5b92159019e2a8831f0dcd00e60b7817f198500d603c8c5d18be0ecc62d40338fe600e419780350fca157c3e487910b6e13ac24780330fa500e6033875c806b00d401c8499082a114c0848215047e031c12b87e48213042420481fb0fb1042601987e5006a00e420a810908a6031c12bc7ed075e1f62129c0011c21077614381dc835f1b9433190ac8357157c19684ea806700d401981a9892a057a034c55f0aed017601f805c80cf1fdc0d787f304ae16b40d5806700d21e5c06b87b31e461dd433e831703520b8414382aa80d31e4403384cb03561fdc3f982570b86179c06b806904e21da4185814704a509c679187f704ae035c3d742538ef23be43b940698cfa0c5c170828720fd019e0d587f70fe6095c2d685c3035e179c033803900d2094c38986ab04e20bcc407879f0efe0b8418b85e10cde0b8414383f9055a10045b4427184ae06bc791880f0f3e03643dc42538fe606ac2ac82570b5a17dc18a82710fe6095c2d681ab0ab217d433e81af04a61dd4185848f028e1de2138cf230f5d06ae0d7827103561d0a138c27103561fdc3f982570b860c2c0a390830e9509c612b87f703561cec06b873884b3157c2a88fce84af095c0d5875484af1fcc0d788190b6e1fdc12b87a70b9e14843de82591d1220d212cc7a70fe606bc40c87f70b9e3be440242578fe60c5c18a87811e461ef2129c67d0bee0c543b4424b84c6391c12e423f806a00e41f084630831085601a803907c6124c20d420587c6124c24441af8fda08143ec40c7818e06ba102c7f70b8607ec2298463040a1bfc5c287e4840b1f3c3fb8df51cbe1f0a0fdc0350072105424684930fa61fcc2aa8e090f85077e01f8e6883bb132c753417d82fa05d46684179986205e45fb41d99a5e0aa46a841d79a2a3d8c66441c98b6e154414041ad83c206b20d7c82109521ffa0d5c279208d042601a803908c61052067c5511ce5031e25384a11059027e19382890626394a04dc4ad095e1ff2027c04f076a3a7a042c38f1f2901fe283855f0aaa170c372872304761a4c36b8fc480f301e46ef83b51bb501e61dc83b71bb1014e06b891880a324ac2478926806f0e4c1b9400b815a029c0288ab9154200dc5518645001500de0568051010a2ae40848abd014e2a8412b8aab02422adc26f8037008a139402940378006133c01b883d09aa2aa2029c0ad00a22a9402880ad010a029c5508ab900a60594559405384b2027a028c085016a028c03c81ab008a01fc12b8b7916b201440298b19013605945c0405389a638e45a38fe715da3a64113809280a302d403c84d3010a38e45a381ab04ae2d640c88045006601fc73080c700a2014c05186470c9a18cc0678b01039206bc1678b81066a2db2067cb790066033c27e8aec835f014c05182d1039101e62698085014e133c2c481af03ae2b440ec807902ca2b020eccad102d62afa0d7c0a70b1206bc0908ad5000602140848add09a638e456284d51592137c19d8ad915ba133c56685db14f906be1ce80a3079505062e7828b0429048626784d10879026e12c809a82130e7c1024085810a16240fd400581660632001c00304960012079c0ef0c5e412a078c4d314c638e475640058006001424c86ca81c307c40f481ef169a3fec5b840cf808e03c2002c00309a23ec400240cd831a1874138400580061c740024085816602b4556407b824a045c581400b82c22a92002c00500061d040ec80cd001606ac079807b15b22b1408480e080f7001400181d9019a01ec01c85a309a20214092811717362d2458180471c620e3c1ab8b931e2a0ed45bd8669019e24940d48140810b03cc002800303b2033400581ab010a1d0411f812103da07c419d8b3c8243000c0ec80cd024200f47e48004824300bc0908275029e2c32079c0050016) (ReplayFast.packedGroup 6 0x2ab45af8b6509ca2cf2214cc330852334a222c07505e510a60bf8d70842b0df410a41778a12143c2808a7c80b301640bb441b822e048c67341d9829e07621a9c35302c2059c6834341807e0d0220bc17117e90aae60382ab19e90f9e05a838b1f910d4e694816d1971075e01f8352839702cc0e5417783ae05dc608817f19610c0e05481ca83b3076418143d39966059c67140cd816603320f8cccb07a630aa054c0b7015107a60f881e903de0f946c8438f871e0f961628566871f07ac0f98d8e86a7010c0208cd68683010401e8bfa83b3076415282a71a610c0e6428c83054631fa178cced02d2312215dcc4502d62ffa0abcd4b1a42058466f408f811e055a11bc1f30681005624c8014846b11145e141b98a22142c2818a7c81d7079469e408f811e058c0b08bea811f31c40ba8bee80b305dc28d816f02d62fd200ac0fb03720054047815e802b131407d81b9046e0164000829f07e6057c0ad809101d61c9c23584691eb2005411a80770396006c36183530b4e12ec79f838f060508de0da82f1057503ae07d8237082d023e04780fb1e2a10541f283e70b560d4c03280ea882f000416182bb0b4e04cc20d84170c4e01da11cc1fd04060aea009c013012502b611c80ad016a2f6211ccbc30162352a052c239184202945e1439b873630aa0dcc1b900da03ec1ce41b981f606e40af43d3830235f21cdc2ab1ad10d960b4816d18850c0e6398c9f193632741b2842d205908d602280b900ed072e71b8e2b187d06e607d815b0372072c02c829f07e61c9c234846b1eb208d403b80a3017e02e419b8303071f16346108cc302fe38820dcc0fb057606e479f4365993e2fc41dc8c9c869b308466181811a9d0c0e640836517e108e605680a71761072e78a80fb082a072c037839c846b03ec11c41cb87ca0d4a08fc2cf204901762b8906c80b3017408f805900ba126411a415797da31f40b48c6e823f017407d82bb04023d4402e80fb05763cfc2d3811f092e0d3424881cb1e4a3ec401081568397072c02e8499060502a60548c2a8607016411a423980be0e7211ac0fb1e2a10542d38e430585072e02e80fb057608047a8805d01f60aec79f85a70b4208042d2849104d23c941cd84e9207e146411a82390a9615c43b0411f81f60004721841a8193012c1c78076818305a465c405d8932383c02e80c10192072c18185730e4e12ec1e984291996060c08f442980ba03240998f588607407c66984bb1b0e060c19b8d7083970174060829f07e6072c2b983030ba603ec63b80fb02d60cdc65243039dae01720e5c05d053e0fcc76b85d300ba03ec19b85d0823f0cdc6b440c98182017407d83f309321c9c20a811f0ae6072c14f83031dd60cdc30285d3199635d471d8d7b019210a46344605991232940b58c76823f126407d815f0182181424c8f1507ce0f9407d84150e4e017414f83f3039602042d58eeb0606047c19b85d30ba116ae02485aa8c0b02cc05b8d7e8ba332342e88c7a8c0300f460244c9845613222ffc0a9015e2eba060c4990181178e0b881691a1d16ae14b802903320b0a2c8c17102d231e21cbc16917790d960b4816f18e9047e7148d831af20dfc2c840f382d6303a077c16902de33f2075cf7d011e0e5a060c4c501f63c5420a83e51fd9017624c80c101f603ac2b9805d19420a7c1f98d551d9e1632060c0fb02be03ec0008f3f0576056c2d380811e2a106c304846b036a030202ec49901d603cc79f85a701de3c541f9829f03e216ac08f80fb057615cc134872703960cf42628e791996017416780a91a8230ac12d81f481e703bc075857301e50d061c68f8281e73cfc2d380fb093232242628f1481df02cc07581f101f63cfc15d80f3007e0d0202ec0ef00ba18d4287836486831674091829f09320d241a084ff0a1e3f243ef84ed1bf213ca079c12301660a7c1f980f31e7e169c1a680eb0ae603ec24c87271e2a11ac08784c518ed03ae07d829f07e603ac6ad8ca30ba702cc2c6c11d01e503ae07d829f07e6174c2f1811903de16342d580eb059e18bc6a18641000916360f78c93191a0b3c2c645e38396178c07d85f58932057a2f3c07306a5178e14f85e3023e0fcc077862f0c823cfc2d381531e2a407c0028cd28683012c1a045e3869a03ec63d87270225174e79f859d01f60aec0248df91c3a13b424c83408ba305ac654434181f6057c0ad85a701f600040a9808108360d0414b410d869a04322d5c11f1c5e03ba2c8cc8d00ba334a2b7c0311dc915a611b90328acf159c2b481f103c636822b4c5671b36079c6d4456783ca07cc0f78d9e8aaf048c2e94535865e0cb4461452b9ad6314c0b48cf68a4f13f449745238bae1132290c2e505aa046c2f0451b996e34540b48c1682ef146c0bd816502ee2fda28dc1d702c60584601417d82f205f40b08167181905e628d817d02f1146e6088cb10302346a0a0c13d0281083610683151b71066e0cd81b68a1b165c2d3841289d313a47d844fd92e60b8450a417d82c605f2038c07120cd13be6098d1102d232ca275c0ff1a3205840b48c1a89cf242c145891488c30e24230434983e6048c1a482ee89cb08bc264c4d5111512d60378075050512262e782d2890f354c69982a7190d11f665e8169183911e64ae8287122911d61978862852b0cbc45d414d8b720c4c0a641b9852a)) (q (ReplayFast.packedGroup 6 0x556267867f09c903c600185a5099e134c0aa80f10a2a38e4161833b15ca00345d38b3915e6002c200858c81e305540a984b70066169426986e101da03c43298683048e0afc0de8ae5001a161404542478d0614fc2a385a5066e182c131834505860a52078c11b02aa1a3c1c180030062089c71680f106a63e2412382731f9203340208b4e86a7046c3478383000600c41a98fef1f911a0e5948b1302c62b3a332c0030062002c7e444c9899e13245be852d140d1396267868286a70d4c139c68f0aca0e0c28c868d04e62c92065c0cb0fa10a9e2d282bf0dfa2d7c5738b4115620a9c5b344d580062eb455d84e51695100e20180028993000c5a084d516f907ce26481f303ce2d42264cb7103ca2d7211fcab1047e2c4a1a2cb2b15a2058c58a41098b4a04242748e4509920d142b9857a8487090c34380028993000c5588b4109922df2201c3fd08062bba305c4d31f01046e0058b31016e2c9202bc0030062182c7e48e9d16622c2c02b8aa680f701ec08d41598cca0564599438380060e0c1c28b9a8d1f4024807468d80060d2c3784687963a2ca455384e5167119960938125164d046e599811b15ed198e020803f15f103ae0f780ea869f0194031834e8c5700ac11b437d82460df21e3c39b0ae610a21bec119024e33320bac62b06fa308c0ba8cc486fb058c0b08bfe85e30bc46ad436786fa0d9c77d83c681df31640778d70888b01cc22242fb85f6287a323c6650cc6191c6ab46798b863ed42f04595915609ac479435386a62c92225c44d010a104a1dbc58f0b2a112a1a6c3b70699146e33c8940876f0ecc1db8c608a2f145c28d443988721faa1e2c3c507121a1a332c1250cc91a2e610857318651a1e1c1838b1bc51a061c48e4088bf0e2422f467b9ff22852307c60f211d09ce40a881304e519e649e891d01b2243a220c5b3088106be2e185ad035d18c61eb86308c4717342e786228cef16b44ac85b91535183e307872509150a36146888e8cd3276406b89688c9b3b7c83041d3843e074a1bdc37b1505188e2e18982878328741e089ec8b2727d406b896c889f166422740ab81563f5a145c5d505163a922b2c5930b461594001444f8b2616942d1844e87a707fc0db4021870200841e9421984323fa2057c0af03de08b4311808883373c2c0cd41958c9a0652333c799020e202a324c02b0c921f7a313c59117e50e5e5e58397176916be62b8cfb02d235ba20dc33104f2149419e819d01bd0d662d785070abe3ad4349872305b61af47d6833c83e3189c0f88d6c86af106c7e4407586b20d5c03a90208ccb046c0938cc48cc7048c08b8ce88c932f043248bcc87ab166c209409981322852130c3d51e5225ca0cdc19b04c119360b5816f1811192626f8bc6846f049c11b46478232333231dc9f9020e25e231cc14f0829074e0e9826088eb024406242fb935a0bec50d42958c720c9c14a831708e918e6193832f119d18d6189831510d114f629e82608c67170c7c785de8c63157c70a847e8c5f30c40bf8cd081330264528462d81ae036452842a7854e08ac434462b996a30540b48d128c4f189c0b5816918a9189e67c816f18151896683816b1ba515ee35a8b388a2f0edc1d98c28809f34d40278c1e88fb15442bd441799e21894686816918d505e60be817908fa05b420b42178abe085a027c37d009d10ee28b8d8482fb04dc0be4141864605020f0c4a51ef102ce2a9843a815302cc05440b183c21a3a027c0b1009d027e2dc809e80ff16cc03f440d8bae103201cccdd00722ff40b58c208c4b05b40b88c0a81e710a407780f28b57370481e8d4887cb0f940f445138716144a296c52d0b5501a672c8e5b00d11886091811719d5186e444826b11b1185e6c38d4f0ae635f2053c0b5014e319a304cf8b0af1181e2a78553111517fe05e8eda8b57284450443b9939a274424789da86cb2edc1268bd2869b0ee46f2409381264142181c3650699029618180a486cb0d9468e8ce287730ee463241ed83da40ba154c2a90b55178e14b82c285530aa464a82a3191d0d4e3458ac2860702cc2ff41cb83960c0a060c3530bc6058c06045e39832058460344ef827a1ac2275c4ef09d6058c0b08bfc89d730840ba8cc286a7332c61581751a2d0b361a984eb059a3462281c16b02de30020f8cccf02fe30ba04ac1f10ae60252049c5e30a05020604080928c0b36dc6a3816d19b518063008d6287a70a5c15f42a98b560aa41528d88808700fc021439987323f621c7c06500c211b212ac06f00d611b20ebc56703ae09521a9c4eb1975059e0b3835303db0f4c0b681611a4907a61c781e91b1207b46d442438a72151c12146019a8e15cc6af45d38a763c6a04acd87179a35fc04a8d788ba314dc84e45ab9b16369c1538c968b4314ec83543db87b6141c4a1454b916e0c4c441452d8a0e13fc502451b9afa30ac1dc8d748a1705cc0b88c50890f121c65681851d66307a1bdc67b152229fa04ac09519a5085632a8e50815b02b4285417782ee08546f3837b1bc110b60b5816918a1010e0218600812b10b404a441b8a36106a1c7c1e9071d146e08b812319b215cc6764519899e145429640ad816602b2285c0ad016e02bc5e44021804240e2281cc6d02da303a0b3c50302c2059c6874503997e05b469543538ae60d4a280c63b0d42222a274c00301be) (q (ReplayFast.packedGroup 6 0x40c08384c704e2114c0538169106e2b6c61c8c630b5a0a3c2158ed3032e3a9204dc499208a051c3d887c501361c7c3fd83270cad026e3e287fb093241140a387b11c6a0e8c09b804b008a0d3404d8327021609c416e80a70eee163407d8caa8217397c39085cd008a012c02382630ad617943d88271064e15fc0b485f10be62b6c63186e30856410a01ac04b008a011c40f880b0952199c131401b8f8a1f543fd8495006a0fcc257838f003500d683187b10fe2035c3ca401b809601141a683f30036019408583fd06aa00d21acc049008a137c61c83b51b490d4e2a7835886a3118c12b434d869a12e21a7c15d0b02057a1a2c4af094a29e219fc5c31f823f8218ac2e11b4d04a6000829702510b36433831512210b0e01b83fd1ae6317c0b48cfe856f11241db83e112aa3ba2155c39b085a0aaa153cd49187a058c68f429b87c2112a14ace9308990a362978fd28503163c1ea41df83ca0b3c0ef42738712049c30a4265880a04a210cc0df0ba20862131c2811819097e14d813f1d8907de08381d283ab07dc0ea423186ba14147b641e78ab2079c32e823084af011c69c424793ee08fc4fc42438b5a170c844423f93e625b4196823f125227c478789f4847f25b42e7859313421f4400a840713be420c4f741f981a2131a0f9c15d02b63e2422d82cc83ab07d40ea41e78ab217da0edc0a91fad071e0fc8faa835f3cb407e40e984ca03a42538264832725ac06b899e81a312540688a0101a212544fe819301a2125424c848d04ae42b43868df50356261c2e1909b12f9064e0688495140503460688499091a064c0e389ea8327034424c81af07a21234253908308ee064a0d7c48d13ce27a408dc4a7035d034650f8499091a046c4f680d11431074e2e48f56838f286c09089da837b12944ee40d1a15a1c3473180d083730a3443f407b80f628520b3d08b0dd50566334899c81d312bc074400380060dd202dc00300b5055600184368253000c2d441218946183a08dc5ad0b6e294a08ac0b50d0104261c581e71c8103c6196862881db05bc67240e9895a288a070c5b90b6a24b2069c97301ae26a2065c1071cf2334202bc64d0b8a015a057c4a708f9022638b83d880fb189c645407b930218b44dc40578aba429a01bc0371b5a05c40b68c08806f34246c0403381260c0c1e385730a161892018c49b0a2d007624f8630801b15c40e9400b8b921482001c00300161314006400b8006002c26787f10fc213ec3ee400d8096011c1a7859f001a113c09487d101d2012426787f10fc2055422a8b5a80170114025834f15ba04543e24003803a131400e84cf09a200dc370801d099e000c59c8b31165e12ec59b83b313aa274c27d89d880071b8400e80570062118c1f9800b0a8a168c006848300060d2c80084cf00662e845cf852d008327cc4eb849d13f900ce00184cf008214b45cc8bad067e410483983508063003401886e100ae01ec2a285a3090600ca03dc5450b4600342418ba117322eb41d983b880af12ec00e40418006133c1e48a07141e1aa40ed86950cd62e62018c00d003a133c2688b3500161b8425d8037001a2ea45ca800d173a0ecc5d584cf0a5a000c19f8a1506ce13ec519401d8062048401884bd003a15142d1800d0906133c28a859f089e000c0198ba707fa0102018c01d099e14542cf800d089e000c1a5900100620d6c02b803316722e9c00583fd13d6278c4f289e70f9627a42d685c50aba138436d86df0d9a1c1c7bf855720c1015e0068545099e13446f9837680630034001801d099e14542cf844f082200cc59c8ba7173200c41fe8125067e107c25f4033899e0dec0aa9003056d00c6001834b200200342cf844f099e2ce45d38ba11732002c1fe833f13ca277c1a883630ca21a9c1e2401d806212f4090800d1752133c28a8bab174616642d18447172a109400e4031801a133c28a8bab01da2cd45d1812500060e1401884c72006126c22d8b05006600fc1ad86650372079c2118a7a806700342678515175616642d1844d01a63ff2018c4cf0a2a167c006844f0066100c0aa8031097a0484020cbad0b4600345d3859f089e16642238b99084a277a018c4cf0a2a167c006844f0066100c0aa8af30062002c263849b13d6278c4f489e701da01fc2c64033899e14542cf800d089e000c5d18bab15e210040aa400d801a012c02385990b46126425b8451071e032a018c5650d1a055459c400d898613041c184cf01e200c40a8800d0dc20cec0198b31154e090c5858b390a6601f429682271eb500ce370800b02b20e0c22d81c703e6198c02b400d806200cc0a880f109321b84070800d154e2ca45858519164a02bc593400d82b2151c29c824102360e0c0c686411d3a08fc00684330ace015c0208aab169e0224587400d82b214e42a3824102360e0c26784d31c8a06f41f2857b00f6015c1bd800d02120c4c39e40e18a721b842a3824100060d2c7fd84e90a02038425b845b0236059c03dc38300f615ec02b9003108500c60788499092a169401886e106760afc12f8ae50dfa090c25b83390992003426a8173170d00c63478383000600c41a585470b4a14e4269811b04821b8412382bf037a0f9425b82a715ca14047e484d501da129c3bd42478a721b842a3824100060d2c3058243099212dc19b84d501da05cc2538a4d13c1) (ReplayFast.packedGroup 6 0x73e31b815c839307241fe852a839333cc62781691ac907165d98bbb02d22f120dec5eb0515042e2f6810a835f050c0144197835e065c18b831310e906be43d8965062224420cbc2cd1211064e1978329133105f623182b6829327fc2478a1a827b1a8c32c413b802a023a002c2770c3a001209cc3a70752180a094c9ed1432153c49a85bd02521c348428a1e825304a41d289dc825327b450f8e63037a37da090c66d04e5045e2968092822308940a18e7682170fa41d68010820716e42d68931002a2852012ce5d1e2e044c0888415004a179a07dc469003502a62478f86814f086c815409f87b624c204dcf41011f27b404788d513d2026c7918192813727a449385b30b86023c46a89e70136267c19882211d12380c4f0896b050a167425382e1065a1b3c17e872109ee13fc33989e50d0a0b4a04dc92713d2170c4f3855f013e27aa047c9e913ce023c28389e2811f25ac047899f01ae27a2047c08f052625ac2e785fb0e42278c799844313d1023e4f3892712d60cac4f44077891a0122008c0110251019e00884188043004401040658022178a031c01103890186008822280bf0044205405d8022101a02bc011052d012e0088148809300441fc404780220fda022c01107d900ee008839e806b004413f4029802200a200dc01100ed00660b68c268027157c30440118022017c03283ca802300d442980350036004c00c849b10b6004427f8e850e421aac3c18dc90f51004627f849b1d0a1c8c36f84e30c321c7c735803b053e0054399881d100e019c15c83610d2620ac258883920be407482c813b0272065c00840358036004c00c87e9006a126c2a88e850e421aac39186bd0dbe12ec01d8045008e1fc42d688bf0c32418427f86130e560d7c1be8e2503b6073a01ac01b002600643f484bb09360124031801309ba006c00c80650fd214742a8849b1d0a1c8435587230d7a1b7c2e584bb0076011402380350b5a186483084ff0c260df42ee81cf04d202a4025837f09621ff439783b508b21a2a025c03b008a1cc4400835d08b20ed461940498aa23a1439086ab0e461af436f871f0b9600ec02280470e061fc43e287290b5a186483084ff0c260d741be8e250bba02a47204035906e12c4414401990c2018c00984dd0036019428e849b00c2215442e84ff006a20bc2588809013600543c582f3003100d6009885d10aa012440f80150069012615c8808806b006c009885d0b5a215427f85c50aa2157439a806309ba019428e84bb00760114023878b00320b6c19b833b1f42015c7988d0b0852072c0f1835f08ae3f2200cc01905c21eb200cc045008e0bc2009c7c500321f8400d87f10096012401a84f70d36295c279805d011e035c25b8013020e1eda047c4b70026023c3e0405d8b1e12ec25b849b0f5a1e6c3d287a10eb6122c009825d09960ebc15687230f1a084422a834b0f3a3bcc3cc4035893612ec25b804b008e00d42588523057a3af41e683e10ab6026c2e1805d0f521e746ff87988137040c42a405d80ba019e2d685b1103901762e485f90e420124022863305920b3c7528ac702d22c7a01ac49b0096012404d84f500ba0c942a187950b92029c01a80d701b221543b2881f002a1e2c0338860814f0b44259409b89361704009809b0f5a1e6c3d487a50f1a15ac2fc85510e4208ec35583130e121d9c00a879881371704047803480271674030805f00c601942598ef70025023e06b8107105d00d63e087bb0f6e1efc2b585f90b5a1c8434986ab05c21c243b580150f69006600d809b01f6006425d80350096011c427882f07c2148a01ac03508de12cc025804707c2148c3f040358096011c01a84b107c2148c4184035802a158424d882b10521ddc41185510b86122c11d87210e3e0c5c18986730c1a1d243db81470069006604d82470036026c07d84bb014e126c2588103011e212441880191021023e025804900c6019428f869a8033122c38f8e6b0b86018400c8045008e0e941e881211bfe11fc1ff884b026e04f415e808f0f7e150c0d7410390c220ec0e4881e81f712ec0258047104e211c50a84b10a46215441983e10b86205c841885281371fa43f8801b0976029c04d84550f99029e0258045008e341460483b51a01026e00d864b002a026c3b84013828e004a04dc01b096e029c3fd806100be018c0328e5f0e3e183404d80138026057204dc14701361cfc33e87be814f1fec72f8ea90b8e107c72f871f0c1a00d40a380a6806b081401a80a78f62026e06b82b50f5100d60248ef71bfa167418e83251eae1e8a00dc01b01361f141d2804b00920114023803501f6095c1a8845309820d34247881f0e5a206c25185ad0b86122c13182710e421c7c053811702c21aac73585e10bba11fc27b83df0d3605ac408823106b2077c6d140fb847e20ba01ac01b0f8a00d43fd409b8f8a218404d881d07a2011402580470946098c1d2885b04e2122c0b086c081371f144308351105600d625183a5008a011c72f83d70e3e39ac0be847e8037006c4308839006a125c82281470f7e216c06b87a8806b21843e2881d0096011402384af04c600d441581070f5100d6831885b0f7e03643d4401b803600d41a8881f101a206c83187b501ae1e6201ac7c5003600d42f2804b009201140238499013620ec39888231cbe1734254872104c6)))) (q (q (ReplayFast.packedGroup 6 0x21c0038cc91a7e079405340878692289c07740779a6633540b48c34805b00f40048131044e0cf40168f8901a601dc09482b3126101de19e81ff1f120a6415981b6807b0ce401e406588b638140ad403d866600242a98337007a116c1c0893105520c5c0d1899712062a6c105816d0bf6021c1198722807b0cdc1998009007a3514661811900ca12f425d8d4b1a9a0e2403b8f89039613ac0598107059e117c69e86b903ea030c69640b3932e0c5c0a78381126101de08c803f015a2f0c015822f1a5a07d469e80eb05d900f60328337066612f425d8647007a055c66f81691d2e30fa01ec4bb007a33840b081691a463a5c620403d816a06343218ea3001204c42a9845f08c200f408385d519b201dc42b8859153618fc0344077831a190c33a831700ee0d2417781c30cbd00f64cb8049021500260988227027a036c25e84bb066e0ce46d88db31b4e00246a380b5024e063432186751d46117c20f811319b6041c4cb8999118e02cc175402d818a00e40728d49187a12f425d845b1cf200f46dd8dbd1b7e326420f8df1005904f66d580710e16357462582f702c638146934131883a064c48240db8672351c3028db7151a036c0b88c3a8167082c2b1826b0aa619f42dc87190e2a079c84486610d7a06940d385cb049e02cc2bc8513027a0732094c3170622271a08ecd9702de34da072c2a701ca344415380e502f6308208ac95d134a26ac08a8915135a16d408e89a7135e26742b582e109f610c43198247094600c44d14115935a26bc4ce811d134e173c4d584fb0862091c0188727022a268a08ec9a9023a04a44d68015122a16e423c89af13560b842e780f1065a1c8417e867309ee122416a81c1020e22341234129935e26b44ce85cf011e3be44d18031048e023c4d78ec3135504764d589a9133a047400a89a9135e232c48a82e9134904764d689af0b9e023c77c89a300623b0c12341159df2023a016c11d005a045200cc1810031047e0c489fe822f0dbc29140ab807a02aa05cc1fb0172086203bc0771d86017447a870f094214a203bc5b7120a0d0c0d5807711e5042e4cc8343130d014e498810b1262045c029890c822f24c408b8909023e3b0c48d411f9262045c49085c3210600c428d41179262042c49880d71215042e491891301b224fa07dc6231cb103e63f587df09f613fc42040d381a603e45eb8229179d03e6117822d1b19034e6c98dab04562f82053c03f0232047a04fc3cf0b7606f204cc05b0535022e04f8cc5184605fc6a940838abe059c2ba4081868a28b42538a3e80cb07b474b8302809b0cc40fd4035850e16cc2f485c9020e0f5c0e986711cd60a3437b4031892a03e424a84b120c600c40be80990067034c50a4031896203ec7e8849520c6020c02f817d022e131c2328467073215042a4853b07de051401986c9069e162401a81cb00ca02040368655067a0ccc006819b009a0dcc64881e902ee010c1ab81d90c2e1804018808a80cb08f423a81b1003500d601a90328067114c29d83ef028a04dc08585d70066053c053852d011e1b6417d80850b6e05640dc828f095e38cc4d540338a2a015c0af8065057e16242b483370065045e25880fb092a0fbc26284b107d242a4224843d03f103ee24a80f989623ef480f83c31c0903b6283897081d30b7433881d281cb05bc0b28c12818b16ac062818502e63082062cc4302de353a04fc2bb02d203b2042c32d064e2572023c0471e2901d67d18ee280b7116c788404b8a6e14f2013c06d038d005e247808e801f129c163400381be003c04f819d07020874001859d1cda009c22d8f231d2e0bd400b859b0ba6385c05280d108b6037c0da829f0b36163c2e8805b010a175c025807501f2104c2628469018a006a03ac34100ea07e40728093006e18ac1cb407582623d447ed84f080b7116c28a81168097175c0744017853e089c50a897305c63a5c0528303002e10ea013c19d001e0874001859d1cda3c8c1c0845b1d2e3562007c21d000616747368e03063a166c0ce80df0482174c2e8852503be035422d80d10906050c00780750d923edc0358edb1ab20344047805b0252105c25382c2801f166c0688483001e116c09b854d0096009c0dd806d1db63564293805b058a17042cd858f012614b404285d709e2104c123835b08a612840a5404b81ee034406a80290362012c74b80fa82973af402d83d7085e1ab43578e6b0e4211fc2fe852f126a287c30681030bee0a8437b405b925625bc17089fe809713147f68280801f0804721905d1ea21b240a882808007000c068815c8007077c22d825f01be174400182c5001e1454025819d0bde0cf420d8305040a016a001c04b03be06742e880df1eea0a4c0d980031e46116c12485151e7e050c022805b04aa3b6c049405b83f217fc049404b8ba2037c2f784f70096003c27682c5033200047ba800300b60d1c0d7409f9e4607d2025c19d0ba6037c1bd8211013e3dd414981b30006012c79f8143008a023c296824714320d0c4fe404b8296012c24083ee842306740ef829f01a217bc12f845b067a106c0ae8305040a07e42ff852d09fa3562102cfb7081e09920efc0d102bd067610e80df033a0cdc70140859c860214278409f813e19ea07dc47501f607e20b6c45b02bd01f6645859117d605b403e4129825228320edc1251d35) (q (ReplayFast.packedGroup 6 0x24c402e800b126a046c495400b801616b42d989328017005c00580350b860bd4113807512661dbc495876d1216154425382e3065a096419f806901060c6405b812080eb002c01a82e112ee25bc253807f12e1005e0058507125a0b844b8400b806a002c4b7832d05f227ea005c03500ca002c00b83aa801700d403285070abe12341d5892d12e20cb407884a70cf21c8400584530ce6165c2ce809903ee091a032c55f094e18ca01aca0d126a287c4bc82e10b92154450180170cee123475e84cb0a0e0c7c03a847107ae0d2c00580c3048d002e07085511e0a3b1418e81370016280c00b833912f228342e482e1006a141c186824700ea068c231834b01ce037a005cf05063a03847ae8f0f0e4219cc355800b002e27ea005cf0506720cc418e82431e1e170c76283f30fb6236c3eb897100ca0cac0fb8441050e0b841698a0509ee143c2888247001607042eb8e4109e63a5c0518e3d039502ce08f8a1a816309d431740ab85ee025e28180968137311c1528bf280973d1406f82c50095025e7e68cc680cf00640b9818517ed013e07b814f01aa019c5df8d33012e33040718e57009d025e0bf8e57183d019e0338e5700f701dc0b7816b17f1019e1f98e5d083e395c033811d186d019e05a812507121ada030c20b0b9215442f285630e2a1c4c33086bd0d561b5412885770af2070c287809b1646351435f82e5076202aa026c33104f201346fe81430172027202dc4630932016a028c08f1112224424780af1125011e364830901f9010607980ee804f080c013403380a224ca00cc183003100961f58116800b28640808a150066009423180470c8e00142538973142e3d3c38f860d0e421aac339866f083e173c19680410bca16b403082870cfa11046e481d309fa0b64244838d08ba041435d86b318d2193c15780b1005e06440d6855503ba04e42b683dd204600f2030c727125d011e00284a712e600947a787210ce61c9c19680ff142a074c4974033893200cc22d8ed702b500ce00284a712e6285c0128f4f0e421aac2e7810305b628542ef87270ce6118c1f0841f065a011c291892f0066283c14384df0911011e012872712e6285c08182db142a107c1ad80338b9e00142538f4f0e421aac2f085df0ce61c8c352832d00821f8c3f3892f1e3a275c143856b07760efc244800b012e0422012c973065a00142538f4f0e4219cc357824702820e4c08a8453004a24bc0fb8a14804b1264023843e800b27f40308067000a25cc03d810701d601840598261142a12ec01280d71e9e1c8433981d31f26247a012c97300f6041c0308a17142a27140748f9312ad00164b9807b020e03ac03084930166098450b8a150b5a11ec0128cfb0672338c01989c501960cdc17f8ceb0c42001203dca1501d625cc4dd80d714d10186020807b008201844f0405b80b60a52080c04113cd03663448318808325cc020810b143101060808a171432036452a848f00820f4423b8a1481b301844b98a19020203644dd810b9d86285206cc97301b22852080c0eb142e25cc54c9083143103ae01889fc819f03ac0678c4d02de373a075cd5d184a06146b040e782a618e203ec07d00a503967c4815c819f05cc84f40c5819e031203ec43b1ab20a9403e40618092051c308806081b70c6430f904a819f04a449840c58a9624c2061c4630a190306060808512f1030619081148167121405940ad815a191405240bf8a92425a059ca69095628ea053c531011d027e7ba83912052094a04dc29107cd0236094854a810f132c04f40658aa217942e284ff0aba16cc7f083fb00d2020c17e833f00ca1c840f180b705ce0a84210868080cb179427f85b31fc2033c17e833f0e420fd415084cc807b161c2c186c6801300b4004893104d200f4246804911be25d450d814913fe1fbc136826f06520a1c2a885b9143a18a425387230e421c7c36b866f1cd6019406f815d02be068c504813701ce0abc26c84db070e0b7c284856e80cb00b44ba88df065200f424680491436287431487230dae002449885b91b3a047c2a889ff029208747c4806508b6053c0bc8e77066e12f40ba80c1054615cc26c8a0880cb25d419486290e421abc39186a50dae286c2a8826f04da158c3f787eb02b604dc032824708c610544ec834b077a28242b984d680cb129c2e78107030e0e4c1eb81db086900f650d8009126216e446f897506523fd450e400992ea09a4016803d143a3bf418e80090c521c7c3068065120623dc00a90651dfe005c479403d9eea000c0a7803d0701019677e831d1eea04dc24d8065143a18a438f8e6b0c1a0054832809b14ee3bfc538406580ca2a6c00a906520ee294a032c49b04de09b477e831d1eea04dc149829f05ea18a42e787210e4a19cc31e825f002a419419a808700ca19043218e9d0c3e19d418c8337097a12ec1c08647029e0bbc6e2808d17b5021e2e7836b147a005c5154065831a0404091818b049a0b5a01ec293018d00b64478009801209ac482855f1206231c10688cb044e01742ca800904d6241446385cf1206420c07888eb0e3e0054306867d126100260688131001200f4016833b00ca3e240e74065844e01c4043893102520a640328a2f01160a8c03b4087844e01c425a829f03aa043402c808b010e0a0c0fe823900ee08bc0a781c4810f028c05f81c50056) (ReplayFast.packedGroup 6 0x1c843558011042e0054001800f062e223c43b8f531115004e02e800c802316dc09d80e0801f21a40068007117a1c8c330865b1249003608a800d0016003c0a680d71261003600781151216002c2dc8313002225bc0028031001a157c2a882c1048d0046180800a801f001400a808f0016154400789750b5a170c3c78793053e03b404282fd010601a4104833e801f045406b83230b9e002c0028e590aa20054390871f011e18347c381490062091c0438a08801725dc0058a1b05f6000c003889111c200147f087230cc2196c4ed400b80120c8c08a40078662000600d81370012034400580070222051c09f8005053200a4000833d097a12ec76b8003001e3e2476d80bb002a0acc0698050801f0aac01c85730082003c10381f11c0237540e4813b08890006001801b000e18dc14c8111027e00a40058009096a004c008800100320cec25d808b0042005c01289310e22176c02040018022001c002801b002612d431b800b0bde0004149806302aa1c4400b833b008200b42ed808a8023006c0a384b30015001e005801104f609e479185251dde09f4068801b00120bd474484bd09760cec00e8647003e053c01180270ede00ac0038d531b8e2f7405a822f01b500ae6cc8d95009e00ca003c1eb0056015400380db045e2f941c48be2805700bc0158d690e362f8a015c02f048a0b2c5e240278c8e35746e58dcd19de2f846e18d93016a0e2401f802b0b7d008e728802180ee02ac151808a803f09e413e839c803b007c008400b81a2006c00e800b1c0a116c03580030739007600d801d1d2d006e068801b00b20c2c072401b88b6056a00cc3d3145e0cf2009ced71c0a01c419e4009801214d4471832912f100267448027004214942d3859d0976002422684b28013009c25d8f2301a2004c18582790036126c010827b0a4a169c2cb827d000a002418e8e51012e07c401a80f70032008a01ac0470192104a00dc01b0025009e010801306160c7472b800a804741dc04740218026007e22d801b84f203442044019863a0cb443b8971062e0d4c4984013863a004614c830b1e46088400840099e46088418e830b0532004419d8013003e0c2c72b831d053200140048f23145e14942ce813f028600a4022801b0976006401080970116005c22680250546176c1b6871100f634ea010c0d1000a002422d8408803f0c7414c830b027e050c0148005001214940098e891e46006c110839501020db40088a2f1cae00ec00580cf0256116c04d816f090d004619e82150021004e18e8013003b0c2c791842680133c8c004401384420c7400e8013061d0076744831d1cf212cc005401180220cf200dc95b065a244200cca9b065a265a009c0dd00b10046013824a801b00c4006805f003e006405081790016051c199400d892a003402f801f013a02f42638e670b12087c0118e89000a095400a8e3508f6150409b8011033e0a7413385a10025004624a800d00be007c04e80bd098e01b47a880108027181c18e82fb022a004c07086350d61004624a800d00be007c04e80bd098e0954002801507de01bc1b88589004617b405d8005002a096c52b85f50bb20812006c019003a017c24a81790016051c008801b0672003401081d1006a00141798d590876063c28a8197018a024c17083da806b05e40a3801d0afa1b24005833700f9008610f81a1017e3c8200dc011003205e40a3800b003a12541f88339017e15f4364801b03fe01f200dc019003a00440bc849507e2002c19c80bf0afa1b240a38021037e024400d844500f900860bc86c90351004600c849507de0084826804300be007c02b800b02f200742f68339060600342ec801107c61c1423681cb000a0cdc1bc83a11ab20afc04981ef029e03e41ab8094804312541f7805f003e015c14f801902f2002c263803706720cdc0068d59057e0ddc0a780430a2a3fb40528093087208da00ec05f003e01ac04e800b003a00d4010849507de017c00f805702660afa01ac05f003e01ac04e801d02f2051c005802108d604cc03e4021866e04d200ec179028e002c07b814f01ea04bc21d8d590672014c025808d05c2065a00cc05f0046043c096806b092a01cc1e584c68027045414484e68017002c0338012802f065429540138032300c0b88cc8801702c42d7400380160014791821d060e0ce404f81b503660a4c12f83351eea050c832829f05ea031c01080f5029e174400184bb097a02b474b8647005207d411384750036004c259856706f20d04014840d06da005c015864901f208d41b280cc802f159c1ab81d701b21802009c515001f0094259400b800a002602e80091406003c09b803501c2002450e800b01122772007c0090616287400580d103e5002600b803501c20124004832d12e900262f2825f00123c147438dfd053204442cb82850b3a169c09b8029001e02cc02d824701f6188c39089ff07ae416c00e400f9fea02bc4c340098abe15442f283310012034402e800f11be1fbc4ff87eb12ea129c2e780f1002601a4391872107161a9450484f903ba0f5c1ef83dd08e600f410782130b16276434e836903c1003e03c8ff503e61c344c38137001d0126026803501c214d47f0871f0c1a42b42468049001500d650d8a1f00ba005c2d98065075600d2032c01705c225da01ac06505fa0cb44c440179266))) (q (ReplayFast.packedGroup 2 0x14005805d14060ce44bc87f50ff200240068003112609ac50e8337001e023c2488935062e0c52007c5ad04d6154403080a8801b238c005c005001a001c00480130016129c4fd800313fe186c7b2400b80260034004800b0022157c18d871f0c1a42b4007808f014e27ec15889fe801f0034004800b0636) (q (ReplayFast.packedGroup 1 0x287c00081150016000c49a83c1002a0012001c005022a002c0608979000600c431d800b01d22872001c00b0aa20a242dc831309de280a000c0070002) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21283 : (runProg 6 (evenMask 217) (s21283,get4 s21283 0) p21283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h91 h94 h96 h102 h103 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s21283 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4524 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5685 u38 38) u102 102) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2151,(R Z6907 u94 94),Z2151,Z2151⟩,Z3237⟩,⟨⟨(R u65 Z206 65),(R Z5104 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R (R Z5856 u114 114) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2328,(R Z7070 u80 80),Z2328,Z2328⟩,Z3595⟩,⟨⟨(R u15 Z499 15),(R (R Z5309 u120 120) u127 127),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1471,Z6210,Z1471,Z1471⟩,⟨Z2672,Z7273,Z2672,Z2672⟩,Z3859⟩,⟨⟨(R u15 Z723 15),(R (R Z5469 u91 91) u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1828 4),Z6578,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2920 57),(R Z7480 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4590,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z5709 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2191,(R Z6934 u80 80),Z2191,Z2191⟩,Z3372⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5151 u114 114),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1289,Z5954,Z1289,Z1289⟩,⟨(R u15 Z2414 15),Z7122,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3647⟩,⟨⟨(R u4 Z561 4),(R Z5338 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),(R Z6298 u80 80),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u53 Z2721 53),Z7337,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3883⟩,⟨⟨Z859,(R (R Z5523 u38 38) u102 102),Z859,Z859⟩,⟨(R u68 Z1864 68),Z6666,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2941 121),Z7586,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4348 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4677 u114 114) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5765 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,Z6977,Z2224,Z2224⟩,Z3470⟩,⟨⟨(R u68 Z373 68),(R Z5207 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z6038,Z1338,Z1338⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7188 u80 80),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3735⟩,⟨⟨(R u78 Z632 78),(R Z5394 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),(R Z6362 u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R Z7417 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4149⟩,⟨⟨Z917,(R (R Z5576 u114 114) u127 127),Z917,Z917⟩,⟨Z2030,(R Z6780 u80 80),Z2030,Z2030⟩,⟨Z2999,Z7657,Z2999,Z2999⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4732 u126 126) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,(R (R Z5806 u114 114) u127 127),Z1178,Z1178⟩,⟨(R Z2268 u48 48),Z7018,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3540⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5256 u38 38) u102 102) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z6114,Z1398,Z1398⟩,⟨Z2634,Z7233,Z2634,Z2634⟩,Z3800⟩,⟨⟨(R u15 Z706 15),(R (R Z5425 u91 91) u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1777,(R Z6456 u94 94),Z1777,Z1777⟩,⟨(R u53 Z2809 53),(R (R Z7450 u80 80) u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4240 u120 120)⟩,⟨⟨(R u4 Z973 4),(R (R Z5664 u38 38) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2112 121),(R Z6839 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3075 u64 64),Z7806,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4496 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4552 u103 103) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R (R (R Z5695 u38 38) u102 102) u114 114) u124 124),Z1023,Z1023⟩,⟨Z2174,Z6912,Z2174,Z2174⟩,Z3323⟩,⟨⟨(R Z249 u14 14),(R (R Z5130 u38 38) u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,(R Z7076 u80 80),Z2346,Z2346⟩,Z3601⟩,⟨⟨Z517,(R Z5313 u91 91),Z517,Z517⟩,⟨(R Z1496 u94 94),Z6226,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2678,Z7284,Z2678,Z2678⟩,Z3866⟩,⟨⟨(R u15 Z729 15),(R (R Z5486 u91 91) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1836 4),Z6602,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2927 57),Z7501,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4612 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z5726 u103 103) u114 114),Z1087,Z1087⟩,⟨Z2198,(R Z6939 u80 80),Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u4 Z340 4),(R Z5168 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5974,Z1305,Z1305⟩,⟨Z2418,Z7143,Z2418,Z2418⟩,Z3691⟩,⟨⟨(R u68 Z574 68),(R (R Z5354 u38 38) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1570 15),(R (R Z6310 u80 80) u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2726 53),Z7385,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z3926 u38 38) u102 102)⟩,⟨⟨Z882,(R (R (R Z5528 u38 38) u102 102) u120 120),Z882,Z882⟩,⟨(R u53 Z1891 53),Z6690,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2945 121),Z7641,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4364 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4700 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R (R Z5777 u114 114) u126 126),Z1130,Z1130⟩,⟨Z2237,Z6990,Z2237,Z2237⟩,Z3489⟩,⟨⟨(R u1 Z389 1),(R (R Z5221 u91 91) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1344,Z6050,Z1344,Z1344⟩,⟨Z2507,(R Z7193 u80 80),Z2507,Z2507⟩,Z3741⟩,⟨⟨Z644,(R (R Z5406 u114 114) u126 126),Z644,Z644⟩,⟨Z1706,Z6382,Z1706,Z1706⟩,⟨(R u117 Z2751 117),(R Z7425 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4156⟩,⟨⟨Z938,(R (R Z5585 u124 124) u127 127),Z938,Z938⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6787 u80 80),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z3003 57),Z7727,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4474 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5076 u38 38) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R (R Z5813 u120 120) u127 127),Z1182,Z1182⟩,⟨(R u112 Z2279 112),Z7028,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3548⟩,⟨⟨(R Z461 u14 14),(R (R Z5264 u103 103) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),Z6134,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2648,Z7243,Z2648,Z2648⟩,Z3823⟩,⟨⟨(R u15 Z710 15),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,Z6501,Z1789,Z1789⟩,⟨(R u53 Z2819 53),(R Z7455 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4258⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5669 u38 38) u102 102) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),Z6861,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7824,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R (R Z4500 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5699 u38 38) u102 102) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2180,(R Z6917 u80 80),Z2180,Z2180⟩,Z3339⟩,⟨⟨(R u78 Z268 78),(R (R (R Z5136 u38 38) u102 102) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1256,(R (R Z5866 u124 124) u126 126),Z1256,Z1256⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),Z7087,(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,Z3620⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5325 u91 91) u126 126),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1505,Z6250,Z1505,Z1505⟩,⟨Z2684,(R Z7295 u80 80),Z2684,Z2684⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z5500 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z6622,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2931 121),Z7520,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R (R Z4322 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4632,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R Z5738 u103 103) u114 114),Z1098,Z1098⟩,⟨Z2212,(R Z6943 u80 80),Z2212,Z2212⟩,Z3415⟩,⟨⟨(R u4 Z347 4),(R Z5183 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R Z5990 u94 94),Z1316,Z1316⟩,⟨(R u112 Z2428 112),(R Z7173 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3722⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5360 u38 38) u102 102) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1581 96),(R Z6326 u80 80),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2732 53),(R (R Z7401 u80 80) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3942⟩,⟨⟨Z891,(R Z5532 u103 103),Z891,Z891⟩,⟨Z1981,Z6719,Z1981,Z1981⟩,⟨(R u57 Z2949 57),(R Z7646 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4376 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4714 u120 120) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1153,(R (R Z5785 u120 120) u127 127),Z1153,Z1153⟩,⟨Z2241,Z7003,Z2241,Z2241⟩,Z3498⟩,⟨⟨(R u1 Z401 1),(R Z5234 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,Z6066,Z1358,Z1358⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7199 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3775⟩,⟨⟨(R u78 Z685 78),(R Z5411 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1734 u38 38),Z6406,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2755 53),(R (R Z7434 u80 80) u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4173 u120 120)⟩,⟨⟨Z944,(R (R (R Z5655 u38 38) u102 102) u103 103),Z944,Z944⟩,⟨(R u57 Z2089 57),Z6800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3013 57),Z7773,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5086 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R (R Z5825 u114 114) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2296,(R Z7038 u80 80),Z2296,Z2296⟩,Z3574⟩,⟨⟨(R u78 Z472 78),(R Z5288 u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1431 96),Z6154,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2662,(R Z7254 u94 94),Z2662,Z2662⟩,Z3829⟩,⟨⟨(R u15 Z714 15),(R (R (R (R Z5448 u38 38) u91 91) u102 102) u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1813 u103 103),Z6526,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2845 117),(R Z7459 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4268 u38 38) u102 102)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5674 u38 38) u102 102) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),Z6889,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3177,(R (R (R Z4504 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4578 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z5704 u38 38) u102 102) u120 120) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2186,Z6926,Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u15 Z301 15),(R (R Z5142 u103 103) u114 114),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7109,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3641⟩,⟨⟨(R u4 Z554 4),Z5330,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6270,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7303 u80 80),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3879⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z6646,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2936 121),Z7535,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4644 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R (R (R Z5748 u103 103) u120 120) u126 126),Z1121,Z1121⟩,⟨Z2220,Z6968,Z2220,Z2220⟩,Z3422⟩,⟨⟨(R u68 Z361 68),(R (R Z5192 u126 126) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,Z6006,Z1334,Z1334⟩,⟨(R u112 Z2485 112),Z7182,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3729⟩,⟨⟨(R u15 Z612 15),(R (R Z5367 u103 103) u114 114),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6342 u80 80),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u117 Z2738 117),(R Z7408 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R Z913 u114 114),(R Z5547 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1995,Z6752,Z1995,Z1995⟩,⟨(R u57 Z2953 57),(R Z7650 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4723 u124 124) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,(R Z5802 u114 114),Z1163,Z1163⟩,⟨Z2256,Z7007,Z2256,Z2256⟩,Z3506⟩,⟨⟨(R u65 Z422 65),(R (R Z5250 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,Z6082,Z1367,Z1367⟩,⟨Z2582,Z7227,Z2582,Z2582⟩,Z3784⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5416 u124 124) u127 127),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6426,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u53 Z2762 53),(R Z7441 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4188 u127 127)⟩,⟨⟨(R Z967 u91 91),(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2097 57),Z6823,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7797,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,(R (R (R Z4490 u38 38) u102 102) u114 114)⟩⟩,⟨⟨⟨Z175,(R Z5092 u91 91),Z175,Z175⟩,⟨(R u96 Z1210 96),(R (R Z5837 u126 126) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2318,Z7050,Z2318,Z2318⟩,Z3586⟩,⟨⟨Z482,(R (R Z5301 u114 114) u126 126),Z482,Z482⟩,⟨Z1450,Z6182,Z1450,Z1450⟩,⟨Z2667,Z7261,Z2667,Z2667⟩,Z3837⟩,⟨⟨(R u15 Z718 15),(R (R (R (R Z5453 u38 38) u91 91) u102 102) u127 127),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1818,(R Z6546 u94 94),Z1818,Z1818⟩,⟨(R Z2883 u64 64),(R Z7472 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4282⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5679 u38 38) u102 102) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2140,Z6903,Z2140,Z2140⟩,(R Z3232 u64 64),(R (R (R Z4511 u38 38) u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4536 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z5686 u38 38) u102 102) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2154,Z6908,Z2154,Z2154⟩,Z3317⟩,⟨⟨(R u65 Z208 65),(R Z5112 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1231 u120 120),(R (R (R Z5858 u114 114) u120 120) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2342,(R Z7071 u80 80),Z2342,Z2342⟩,Z3596⟩,⟨⟨(R u15 Z500 15),(R (R Z5310 u124 124) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1473,Z6214,Z1473,Z1473⟩,⟨Z2673,Z7275,Z2673,Z2673⟩,Z3860⟩,⟨⟨(R u15 Z724 15),(R (R Z5478 u91 91) u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1831 4),Z6581,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2921 57),(R Z7481 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4308 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4592,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5717 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2193,(R Z6935 u80 80),Z2193,Z2193⟩,Z3373⟩,⟨⟨Z334,(R Z5159 u114 114),Z334,Z334⟩,⟨Z1299,Z5962,Z1299,Z1299⟩,⟨Z2415,Z7126,Z2415,Z2415⟩,Z3651⟩,⟨⟨(R u4 Z563 4),(R Z5339 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1566,(R Z6301 u80 80),Z1566,Z1566⟩,⟨(R u53 Z2722 53),Z7338,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3884⟩,⟨⟨Z864,(R (R Z5524 u38 38) u102 102),Z864,Z864⟩,⟨Z1871,Z6674,Z1871,Z1871⟩,⟨(R u121 Z2942 121),Z7615,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4679 u114 114) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5774 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2225,Z6979,Z2225,Z2225⟩,Z3471⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5210 u38 38) u91 91) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),(R Z6042 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7190 u80 80),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3737⟩,⟨⟨(R u78 Z633 78),(R Z5403 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1692 65),Z6370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),(R Z7421 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4150⟩,⟨⟨Z922,(R (R Z5582 u120 120) u126 126),Z922,Z922⟩,⟨Z2040,(R Z6781 u80 80),Z2040,Z2040⟩,⟨(R u57 Z3000 57),(R Z7688 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R (R Z4470 u38 38) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5059,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R Z5807 u120 120),Z1179,Z1179⟩,⟨(R u112 Z2269 112),Z7019,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3543⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5257 u38 38) u102 102) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1403,Z6118,Z1403,Z1403⟩,⟨Z2635,Z7235,Z2635,Z2635⟩,Z3803⟩,⟨⟨(R u15 Z707 15),(R (R Z5428 u91 91) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1782,Z6462,Z1782,Z1782⟩,⟨(R u53 Z2810 53),(R (R Z7451 u80 80) u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5666 u38 38) u102 102) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2115 121),Z6850,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3078 u64 64),Z7810,(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R (R Z4497 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4556,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5696 u38 38) u102 102) u114 114) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2176,Z6913,Z2176,Z2176⟩,Z3325⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R (R Z5132 u38 38) u102 102) u114 114),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,(R Z7079 u80 80),Z2347,Z2347⟩,Z3602⟩,⟨⟨Z523,(R (R (R Z5315 u38 38) u91 91) u102 102),Z523,Z523⟩,⟨(R Z1497 u94 94),(R Z6234 u80 80),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2679,Z7285,Z2679,Z2679⟩,Z3868⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1837 4),Z6606,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2928 57),(R Z7502 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4616 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z5729 u103 103) u124 124),Z1088,Z1088⟩,⟨Z2204,(R Z6940 u80 80),Z2204,Z2204⟩,Z3380⟩,⟨⟨(R u4 Z341 4),(R Z5169 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z5978,Z1310,Z1310⟩,⟨(R u15 Z2419 15),Z7155,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3696⟩,⟨⟨(R u68 Z580 68),(R (R Z5355 u38 38) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,(R Z6314 u80 80),Z1571,Z1571⟩,⟨(R u53 Z2728 53),Z7395,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z3930 u103 103)⟩,⟨⟨Z885,(R (R (R Z5529 u38 38) u102 102) u124 124),Z885,Z885⟩,⟨(R u117 Z1914 117),Z6694,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2946,(R Z7643 u94 94),Z2946,Z2946⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4704 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R Z5779 u120 120),Z1134,Z1134⟩,⟨Z2238,(R Z6992 u94 94),Z2238,Z2238⟩,Z3491⟩,⟨⟨(R u1 Z392 1),(R (R Z5223 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z6054,Z1346,Z1346⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7196 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3746⟩,⟨⟨Z645,(R (R Z5407 u114 114) u127 127),Z645,Z645⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨(R u117 Z2752 117),(R Z7428 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4158⟩,⟨⟨Z940,(R (R Z5586 u126 126) u127 127),Z940,Z940⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z6790 u80 80),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7735 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4475 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5077 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R (R Z5816 u126 126) u127 127),Z1186,Z1186⟩,⟨(R u112 Z2281 112),Z7031,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3550⟩,⟨⟨(R Z462 u14 14),(R Z5274 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1417 u32 32),Z6138,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2649,Z7245,Z2649,Z2649⟩,Z3826⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5444 u38 38) u91 91) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1790,Z6502,Z1790,Z1790⟩,⟨(R u53 Z2820 53),(R Z7456 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4260⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5670 u38 38) u102 102) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),Z6884,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7827,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R (R Z4501 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4573 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z5701 u38 38) u102 102) u127 127),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2183,Z6920,Z2183,Z2183⟩,Z3341⟩,⟨⟨(R Z277 u102 102),(R (R (R Z5137 u38 38) u102 102) u127 127),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1268 121),(R (R Z5867 u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2375 112),Z7105,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3633⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5326 u91 91) u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,(R Z6254 u94 94),Z1507,Z1507⟩,⟨Z2690,(R Z7296 u80 80),Z2690,Z2690⟩,Z3876⟩,⟨⟨(R u1 Z817 1),(R (R Z5502 u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),Z6634,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2932 121),(R Z7522 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4323 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4636 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R (R (R Z5739 u103 103) u114 114) u120 120),Z1099,Z1099⟩,⟨Z2214,(R Z6944 u80 80),Z2214,Z2214⟩,Z3417⟩,⟨⟨(R u4 Z351 4),(R Z5186 u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,Z5994,Z1328,Z1328⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z7176,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3725⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5361 u38 38) u102 102) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z6330 u80 80),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u53 Z2735 53),(R Z7402 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z3966 u126 126)⟩,⟨⟨Z895,(R Z5534 u103 103),Z895,Z895⟩,⟨Z1982,Z6722,Z1982,Z1982⟩,⟨(R u57 Z2950 57),(R Z7647 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4382⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4716 u120 120) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1155,(R (R Z5787 u124 124) u127 127),Z1155,Z1155⟩,⟨Z2242,Z7004,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5247 u38 38) u102 102) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,Z6070,Z1363,Z1363⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7200 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3776⟩,⟨⟨(R u78 Z687 78),(R (R Z5412 u120 120) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6410 u94 94),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2757 53),(R Z7435 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4175 u120 120)⟩,⟨⟨Z956,(R (R (R (R Z5657 u38 38) u102 102) u103 103) u114 114),Z956,Z956⟩,⟨(R u57 Z2091 57),Z6816,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3014 57),Z7784,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4482 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5087 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1205,(R (R Z5826 u114 114) u126 126),Z1205,Z1205⟩,⟨Z2300,Z7041,Z2300,Z2300⟩,Z3575⟩,⟨⟨(R u78 Z473 78),(R Z5289 u124 124),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6162,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2663,Z7257,Z2663,Z2663⟩,Z3830⟩,⟨⟨(R u15 Z715 15),(R (R (R (R Z5450 u38 38) u91 91) u102 102) u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1814 u103 103),(R Z6534 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2878,(R Z7465 u80 80),Z2878,Z2878⟩,(R Z4270 u103 103)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5676 u38 38) u102 102) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,Z3178,(R (R (R Z4506 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4580 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5705 u38 38) u102 102) u124 124) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2187,Z6928,Z2187,Z2187⟩,Z3355⟩,⟨⟨(R Z328 u79 79),(R (R Z5144 u103 103) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z7110,Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u4 Z555 4),Z5331,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6286,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7304 u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3880⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z6654,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2937 121),Z7567,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4648 u127 127),Z88,Z88⟩,⟨(R Z1123 u94 94),(R (R (R Z5749 u103 103) u120 120) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2221,(R Z6972 u94 94),Z2221,Z2221⟩,Z3425⟩,⟨⟨(R u68 Z366 68),Z5194,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1335 u94 94),Z6018,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7184,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3730⟩,⟨⟨(R u15 Z614 15),(R (R Z5371 u103 103) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6350,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2740 117),(R Z7409 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4134⟩,⟨⟨(R Z914 u114 114),(R Z5555 u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1998,Z6755,Z1998,Z1998⟩,⟨(R u57 Z2954 57),Z7654,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4724 u124 124) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1172,(R (R Z5803 u114 114) u120 120),Z1172,Z1172⟩,⟨Z2258,Z7009,Z2258,Z2258⟩,Z3531⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5252 u38 38) u102 102) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z6089,Z1394,Z1394⟩,⟨Z2585,(R Z7228 u94 94),Z2585,Z2585⟩,Z3786⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5417 u126 126) u127 127),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨Z2806,(R Z7442 u80 80),Z2806,Z2806⟩,(R Z4196 u91 91)⟩,⟨⟨(R Z968 u91 91),(R (R (R (R Z5661 u38 38) u102 102) u103 103) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2099 57),(R Z6829 u94 94),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3072,Z7800,Z3072,Z3072⟩,(R (R (R Z4491 u38 38) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5100 u91 91) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z5853 u114 114) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2319,Z7051,Z2319,Z2319⟩,Z3589⟩,⟨⟨(R u78 Z485 78),(R (R Z5302 u114 114) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1452,(R Z6194 u94 94),Z1452,Z1452⟩,⟨Z2668,Z7262,Z2668,Z2668⟩,Z3840⟩,⟨⟨(R u15 Z719 15),(R (R Z5454 u91 91) u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1822 4),(R Z6550 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),(R Z7474 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4283⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5681 u38 38) u102 102) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2141,Z6904,Z2141,Z2141⟩,(R Z3233 u64 64),(R (R (R Z4512 u38 38) u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4542 u103 103) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5693 u38 38) u102 102) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2166,Z6910,Z2166,Z2166⟩,Z3319⟩,⟨⟨(R u65 Z212 65),(R Z5114 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R (R (R Z5859 u114 114) u120 120) u127 127),Z1235,Z1235⟩,⟨Z2344,(R (R Z7072 u80 80) u94 94),Z2344,Z2344⟩,Z3598⟩,⟨⟨(R u15 Z505 15),(R (R Z5311 u124 124) u127 127),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1485,Z6218,Z1485,Z1485⟩,⟨Z2674,Z7278,Z2674,Z2674⟩,Z3861⟩,⟨⟨(R u15 Z725 15),(R (R Z5482 u91 91) u114 114),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1833 4),Z6582,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2922 57),(R Z7483 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4597 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z5721 u103 103) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R (R Z6936 u80 80) u94 94),Z2194,Z2194⟩,Z3375⟩,⟨⟨(R u4 Z335 4),(R Z5161 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5966,Z1300,Z1300⟩,⟨(R u15 Z2416 15),Z7139,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3684⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z6302 u80 80),Z1568,Z1568⟩,⟨(R u53 Z2724 53),Z7340,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3885⟩,⟨⟨Z869,(R (R (R Z5526 u38 38) u102 102) u114 114),Z869,Z869⟩,⟨(R u53 Z1885 53),Z6678,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2943 121),Z7620,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4356 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4685 u114 114) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1128 u94 94),(R (R Z5775 u114 114) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2233,Z6983,Z2233,Z2233⟩,Z3472⟩,⟨⟨(R Z384 u80 80),(R (R Z5211 u91 91) u103 103),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1340 u94 94),Z6046,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7191 u80 80),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3738⟩,⟨⟨(R u78 Z634 78),(R (R Z5404 u114 114) u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2747 117),(R Z7423 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4151⟩,⟨⟨Z924,(R (R Z5583 u120 120) u127 127),Z924,Z924⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6784 u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3001 57),(R Z7691 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R (R Z4472 u38 38) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5063,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R Z5808 u124 124),Z1180,Z1180⟩,⟨(R u112 Z2273 112),Z7023,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3546⟩,⟨⟨Z436,(R Z5258 u103 103),Z436,Z436⟩,⟨Z1404,Z6126,Z1404,Z1404⟩,⟨Z2639,Z7239,Z2639,Z2639⟩,Z3806⟩,⟨⟨(R u15 Z708 15),(R (R Z5429 u91 91) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1787,Z6486,Z1787,Z1787⟩,⟨(R u53 Z2817 53),(R Z7453 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u4 Z978 4),(R (R Z5667 u38 38) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2117 121),Z6851,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7819,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R (R Z4498 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5697 u38 38) u102 102) u114 114) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2177,Z6914,Z2177,Z2177⟩,Z3331⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z5134 u38 38) u102 102) u120 120),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u57 Z1250 57),(R (R Z5864 u120 120) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2348,(R Z7080 u80 80),Z2348,Z2348⟩,Z3603⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5317 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),Z6238,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2680,Z7287,Z2680,Z2680⟩,Z3873⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z5497 u91 91) u114 114) u126 126),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1838 4),Z6610,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2929 57),Z7503,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4618 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R (R Z5730 u103 103) u126 126),Z1090,Z1090⟩,⟨Z2207,(R Z6941 u80 80),Z2207,Z2207⟩,Z3412⟩,⟨⟨(R u4 Z345 4),(R (R Z5181 u114 114) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,Z5982,Z1311,Z1311⟩,⟨(R u15 Z2420 15),Z7160,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3718⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5357 u38 38) u102 102) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1572 15),(R Z6318 u80 80),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2729 53),(R Z7399 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3934⟩,⟨⟨Z887,(R (R (R Z5530 u38 38) u102 102) u126 126),Z887,Z887⟩,⟨(R u117 Z1917 117),Z6702,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2947 57),(R Z7644 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4706 u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1135,(R Z5780 u124 124),Z1135,Z1135⟩,⟨Z2239,(R Z6998 u94 94),Z2239,Z2239⟩,Z3493⟩,⟨⟨(R u1 Z395 1),(R Z5229 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1347,Z6058,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7197 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756⟩,⟨⟨(R Z651 u79 79),(R Z5408 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1715,Z6394,Z1715,Z1715⟩,⟨Z2753,(R Z7429 u80 80),Z2753,Z2753⟩,(R Z4165 u114 114)⟩,⟨⟨Z941,(R (R (R Z5653 u38 38) u102 102) u103 103),Z941,Z941⟩,⟨Z2083,(R Z6791 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R Z7736 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4476 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5082 u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1189,(R Z5823 u114 114),Z1189,Z1189⟩,⟨(R Z2292 u124 124),Z7034,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3559⟩,⟨⟨Z464,(R Z5286 u114 114),Z464,Z464⟩,⟨(R Z1419 u32 32),Z6146,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2660,Z7246,Z2660,Z2660⟩,Z3827⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1793,Z6510,Z1793,Z1793⟩,⟨(R u53 Z2821 53),(R Z7457 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4265 u38 38) u102 102)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5671 u38 38) u102 102) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),Z6885,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7834,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R (R Z4502 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4575 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R (R (R (R Z5702 u38 38) u102 102) u120 120) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2184,Z6921,Z2184,Z2184⟩,Z3351⟩,⟨⟨(R u15 Z289 15),(R Z5138 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1270 121),(R (R Z5868 u126 126) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7107,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3635⟩,⟨⟨(R u4 Z548 4),(R (R Z5328 u38 38) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1509,Z6258,Z1509,Z1509⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7298 u80 80),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3877⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1854 68),Z6638,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2933 121),Z7533,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4324 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4638 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R (R (R Z5741 u103 103) u114 114) u126 126),Z1108,Z1108⟩,⟨Z2215,Z6950,Z2215,Z2215⟩,Z3418⟩,⟨⟨(R u4 Z352 4),(R (R Z5188 u120 120) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,Z5998,Z1329,Z1329⟩,⟨(R u112 Z2481 112),Z7177,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3726⟩,⟨⟨(R Z595 u80 80),(R (R (R Z5362 u38 38) u102 102) u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1637 96),(R Z6334 u80 80),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2736 53),(R Z7404 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z3970 u127 127)⟩,⟨⟨Z901,(R (R Z5536 u103 103) u114 114),Z901,Z901⟩,⟨Z1984,Z6728,Z1984,Z1984⟩,⟨(R u57 Z2951 57),(R Z7648 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4384⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4720 u120 120) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1160,(R Z5792 u120 120),Z1160,Z1160⟩,⟨Z2245,Z7005,Z2245,Z2245⟩,Z3501⟩,⟨⟨(R u65 Z418 65),(R (R Z5248 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,Z6074,Z1364,Z1364⟩,⟨Z2576,Z7206,Z2576,Z2576⟩,Z3778⟩,⟨⟨(R u78 Z696 78),(R (R Z5413 u120 120) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1762 u114 114),Z6414,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2758 53),(R Z7438 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4178 u124 124)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5658 u38 38) u102 102) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 Z2093 57),(R Z6819 u94 94),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3015 57),Z7789,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4484 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5088 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R Z5833 u120 120) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2302,Z7044,Z2302,Z2302⟩,Z3583⟩,⟨⟨(R u78 Z478 78),(R Z5291 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1447,Z6170,Z1447,Z1447⟩,⟨Z2665,Z7259,Z2665,Z2665⟩,Z3833⟩,⟨⟨(R u15 Z716 15),(R (R (R (R Z5451 u38 38) u91 91) u102 102) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,(R Z6538 u94 94),Z1815,Z1815⟩,⟨(R Z2880 u64 64),(R Z7468 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4274⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5677 u38 38) u102 102) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2137,Z6901,Z2137,Z2137⟩,(R Z3179 u64 64),(R (R (R Z4509 u38 38) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4584 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5706 u38 38) u102 102) u124 124) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2188,Z6929,Z2188,Z2188⟩,Z3357⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5146 u103 103) u126 126),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1282 u91 91),(R Z5895 u80 80),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2412,Z7111,Z2412,Z2412⟩,Z3644⟩,⟨⟨(R u4 Z557 4),Z5332,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R Z6294 u80 80),Z1553,Z1553⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7333 u94 94),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),Z6658,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2938 121),(R Z7568 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4674 u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5750 u103 103) u124 124) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,Z6973,Z2222,Z2222⟩,Z3465⟩,⟨⟨(R u68 Z367 68),(R (R Z5196 u38 38) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1336 u94 94),Z6022,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7185,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3732⟩,⟨⟨(R u15 Z615 15),Z5374,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z6354,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u117 Z2741 117),(R Z7411 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4135⟩,⟨⟨(R Z915 u114 114),(R Z5560 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2001,Z6761,Z2001,Z2001⟩,⟨(R u57 Z2955 57),Z7655,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4728 u124 124) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R (R Z5804 u114 114) u124 124),Z1176,Z1176⟩,⟨(R Z2264 u48 48),Z7010,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3534⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5254 u38 38) u102 102) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1396,Z6094,Z1396,Z1396⟩,⟨Z2613,Z7229,Z2613,Z2613⟩,Z3787⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R Z5419 u38 38) u91 91) u102 102),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1771,Z6442,Z1771,Z1771⟩,⟨(R u53 Z2807 53),(R (R Z7444 u80 80) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4206 u38 38) u102 102)⟩,⟨⟨(R Z969 u91 91),(R (R (R (R Z5662 u38 38) u102 102) u103 103) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2100 57),Z6830,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3073 u64 64),Z7801,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R (R Z4492 u38 38) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5101 u91 91) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R (R Z5854 u114 114) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2320,(R Z7053 u80 80),Z2320,Z2320⟩,Z3591⟩,⟨⟨Z490,(R Z5306 u127 127),Z490,Z490⟩,⟨Z1469,Z6202,Z1469,Z1469⟩,⟨Z2669,Z7263,Z2669,Z2669⟩,Z3854⟩,⟨⟨(R u15 Z720 15),(R (R Z5456 u91 91) u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1825 4),(R Z6562 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2917 57),(R Z7476 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4289 u114 114)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5683 u38 38) u102 102) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2147,Z6905,Z2147,Z2147⟩,(R Z3234 u64 64),(R Z4520 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4548 u103 103) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5694 u38 38) u102 102) u114 114) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2173,Z6911,Z2173,Z2173⟩,Z3321⟩,⟨⟨Z228,(R (R (R Z5127 u38 38) u102 102) u103 103),Z228,Z228⟩,⟨(R u57 Z1239 57),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,(R Z7073 u80 80),Z2345,Z2345⟩,Z3599⟩,⟨⟨(R u15 Z512 15),(R (R Z5312 u126 126) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1495 u94 94),Z6222,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2677,Z7280,Z2677,Z2677⟩,Z3862⟩,⟨⟨(R u15 Z728 15),(R (R Z5485 u91 91) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1834 4),Z6594,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2926 57),(R Z7486 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4608 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5724 u103 103) u127 127),Z1076,Z1076⟩,⟨Z2196,(R Z6937 u80 80),Z2196,Z2196⟩,Z3376⟩,⟨⟨(R u4 Z339 4),(R Z5166 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5970 u80 80),Z1302,Z1302⟩,⟨(R u15 Z2417 15),Z7142,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3690⟩,⟨⟨(R u4 Z566 4),(R (R Z5353 u38 38) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1569 15),(R Z6306 u80 80),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2725 53),(R Z7353 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3886⟩,⟨⟨Z875,(R (R Z5527 u38 38) u102 102),Z875,Z875⟩,⟨(R u53 Z1888 53),Z6682,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2944 121),(R Z7633 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R Z5776 u114 114) u124 124),Z1129,Z1129⟩,⟨Z2236,Z6989,Z2236,Z2236⟩,Z3488⟩,⟨⟨Z387,(R (R Z5219 u91 91) u124 124),Z387,Z387⟩,⟨Z1343,Z6049,Z1343,Z1343⟩,⟨(R u112 (R Z2502 u80 80) 112),(R (R Z7192 u80 80) u94 94),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3739⟩,⟨⟨(R u78 Z635 78),(R (R Z5405 u114 114) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1700 65),Z6378,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2748 117),(R (R Z7424 u80 80) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4152⟩,⟨⟨Z935,(R (R Z5584 u124 124) u126 126),Z935,Z935⟩,⟨(R Z2055 u48 48),(R Z6786 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3002 57),Z7699,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4473 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5073 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,(R (R Z5811 u120 120) u124 124),Z1181,Z1181⟩,⟨(R u112 Z2275 112),Z7024,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3547⟩,⟨⟨Z440,(R (R Z5262 u103 103) u114 114),Z440,Z440⟩,⟨Z1410,(R Z6130 u94 94),Z1410,Z1410⟩,⟨Z2647,Z7242,Z2647,Z2647⟩,Z3809⟩,⟨⟨(R u15 Z709 15),(R (R Z5430 u91 91) u127 127),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1788,(R Z6494 u94 94),Z1788,Z1788⟩,⟨(R u53 Z2818 53),(R Z7454 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4256 u91 91)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5668 u38 38) u102 102) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2119 121),Z6858,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7821,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R (R Z4499 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4566 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1036 53),(R (R (R Z5698 u38 38) u102 102) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2178,Z6915,Z2178,Z2178⟩,Z3337⟩,⟨⟨(R u78 Z262 78),(R (R (R Z5135 u38 38) u102 102) u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1251 57),(R (R Z5865 u120 120) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2354,Z7083,Z2354,Z2354⟩,Z3613⟩,⟨⟨(R Z543 u91 91),(R Z5319 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,Z6242,Z1499,Z1499⟩,⟨Z2683,Z7290,Z2683,Z2683⟩,Z3874⟩,⟨⟨Z811,(R (R (R Z5498 u91 91) u114 114) u127 127),Z811,Z811⟩,⟨(R u68 Z1848 68),Z6618,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2930 121),Z7510,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4321 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4620 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R (R Z5731 u103 103) u127 127),Z1093,Z1093⟩,⟨Z2210,(R Z6942 u80 80),Z2210,Z2210⟩,Z3413⟩,⟨⟨(R u4 Z346 4),(R (R Z5182 u114 114) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1312,Z5986,Z1312,Z1312⟩,⟨(R u15 Z2421 15),Z7170,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3719⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5359 u38 38) u102 102) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1573 15),(R Z6322 u80 80),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2731 53),(R Z7400 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3938⟩,⟨⟨Z888,(R (R (R Z5531 u38 38) u102 102) u127 127),Z888,Z888⟩,⟨Z1978,(R Z6716 u80 80),Z1978,Z1978⟩,⟨(R u57 Z2948 57),(R Z7645 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4374 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4708 u127 127),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1151,(R (R Z5783 u120 120) u124 124),Z1151,Z1151⟩,⟨Z2240,Z7001,Z2240,Z2240⟩,Z3495⟩,⟨⟨(R u1 Z396 1),(R Z5233 u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,(R Z6062 u94 94),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7198 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3763⟩,⟨⟨(R u78 Z683 78),(R Z5409 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1726,Z6402,Z1726,Z1726⟩,⟨(R u53 Z2754 53),(R Z7431 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4167 u114 114)⟩,⟨⟨Z942,(R (R (R Z5654 u38 38) u102 102) u103 103),Z942,Z942⟩,⟨(R u57 Z2086 57),Z6797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3012 57),(R Z7738 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5084 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R (R Z5824 u114 114) u120 120),Z1192,Z1192⟩,⟨Z2295,Z7037,Z2295,Z2295⟩,Z3566⟩,⟨⟨(R Z466 u14 14),Z5287,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1420 u32 32),Z6150,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2661,(R Z7248 u94 94),Z2661,Z2661⟩,Z3828⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1805,Z6514,Z1805,Z1805⟩,⟨(R u53 Z2822 53),(R Z7458 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4267 u38 38) u102 102)⟩,⟨⟨(R u4 Z987 4),(R (R Z5672 u38 38) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R Z6886 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7837,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R (R Z4503 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4576 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z5703 u38 38) u102 102) u120 120) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2185,Z6923,Z2185,Z2185⟩,Z3352⟩,⟨⟨(R u15 Z290 15),(R Z5140 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1271 121),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u78 Z2381 78),(R Z7108 u94 94),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3637⟩,⟨⟨(R u4 Z551 4),(R Z5329 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1518,Z6262,Z1518,Z1518⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7301 u80 80),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3878⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1857 68),Z6642,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2934 121),Z7534,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4640 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R (R Z5745 u103 103) u126 126),Z1114,Z1114⟩,⟨Z2216,Z6954,Z2216,Z2216⟩,Z3420⟩,⟨⟨(R u4 Z353 4),(R (R Z5190 u124 124) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,Z6002,Z1330,Z1330⟩,⟨(R u128 (R u112 Z2483 112) 128),Z7179,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3727⟩,⟨⟨Z599,(R Z5365 u103 103),Z599,Z599⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6338 u80 80),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u117 Z2737 117),(R Z7406 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4127⟩,⟨⟨Z911,(R (R Z5540 u103 103) u126 126),Z911,Z911⟩,⟨Z1986,Z6729,Z1986,Z1986⟩,⟨(R u57 Z2952 57),(R Z7649 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4388⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4721 u124 124) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1161,(R Z5795 u127 127),Z1161,Z1161⟩,⟨Z2252,Z7006,Z2252,Z2252⟩,Z3505⟩,⟨⟨(R u65 Z421 65),(R (R Z5249 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1366,Z6078,Z1366,Z1366⟩,⟨Z2581,Z7220,Z2581,Z2581⟩,Z3780⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z5414 u120 120) u127 127),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6418,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u53 Z2760 53),(R Z7439 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4186 u127 127)⟩,⟨⟨Z966,(R (R (R (R Z5659 u38 38) u102 102) u103 103) u120 120),Z966,Z966⟩,⟨(R u57 Z2095 57),Z6820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),Z7791,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R (R Z4489 u38 38) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5090 u38 38) u91 91) u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R (R Z5835 u124 124) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2316,Z7047,Z2316,Z2316⟩,Z3585⟩,⟨⟨(R u78 Z479 78),(R (R Z5300 u114 114) u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1448,(R Z6174 u80 80),Z1448,Z1448⟩,⟨Z2666,Z7260,Z2666,Z2666⟩,Z3835⟩,⟨⟨(R u15 Z717 15),(R (R (R (R Z5452 u38 38) u91 91) u102 102) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1817 u103 103),(R Z6542 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2881 u64 64),(R Z7471 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4280⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5678 u38 38) u102 102) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2138,(R Z6902 u80 80),Z2138,Z2138⟩,(R Z3180 u64 64),(R (R (R Z4510 u38 38) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4588 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5707 u38 38) u102 102) u126 126) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2189,(R Z6932 u80 80),Z2189,Z2189⟩,Z3359⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5149,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1288,Z5923,Z1288,Z1288⟩,⟨Z2413,Z7115,Z2413,Z2413⟩,Z3645⟩,⟨⟨(R u4 Z560 4),(R Z5336 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,(R Z6297 u80 80),Z1564,Z1564⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7334,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R Z5522 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),Z6662,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2939 121),Z7576,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4676 u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1125,Z1125⟩,⟨Z2223,Z6976,Z2223,Z2223⟩,Z3467⟩,⟨⟨(R u68 Z372 68),(R Z5206 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),Z6034,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2491 112),Z7186,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3733⟩,⟨⟨(R u78 Z631 78),(R Z5381 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),Z6358,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),(R Z7414 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4136⟩,⟨⟨(R Z916 u114 114),(R (R Z5573 u114 114) u120 120),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2003,(R Z6779 u80 80),Z2003,Z2003⟩,⟨(R u121 Z2982 121),Z7656,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4730 u126 126) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R (R Z5805 u114 114) u126 126),Z1177,Z1177⟩,⟨(R Z2267 u48 48),Z7013,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3536⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5255 u38 38) u102 102) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1397,(R Z6110 u80 80),Z1397,Z1397⟩,⟨Z2623,Z7232,Z2623,Z2623⟩,Z3789⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5420 u91 91) u103 103),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1773,(R Z6454 u94 94),Z1773,Z1773⟩,⟨(R u53 Z2808 53),(R (R Z7447 u80 80) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4208 u38 38) u102 102)⟩,⟨⟨Z970,(R (R Z5663 u38 38) u102 102),Z970,Z970⟩,⟨(R u57 Z2102 57),Z6831,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3074 u64 64),Z7805,(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4493 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5103 u38 38) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1219 96),(R (R Z5855 u114 114) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2321,(R Z7068 u80 80),Z2321,Z2321⟩,Z3593⟩,⟨⟨Z493,(R (R Z5308 u120 120) u126 126),Z493,Z493⟩,⟨Z1470,Z6206,Z1470,Z1470⟩,⟨Z2671,Z7269,Z2671,Z2671⟩,Z3858⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),Z6570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2918 57),(R Z7477 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4290 u114 114)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5684 u38 38) u102 102) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2149,Z6906,Z2149,Z2149⟩,(R Z3235 u64 64),(R Z4522 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21283 ok21283)
