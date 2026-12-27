import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s24274 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650460065850) (lf 286725) (lf 286725)) (node (lf 11611234467) (lf 1080976072969388086) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 1022431475628900388) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 8560081975002093977638) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 95663149137950) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849705) (lf 1144040761672384570) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396576851988690042896) (lf 7010429357724455305228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13872483031964266987576)) (node (node (lf 1677910037) (lf 16913268766) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 139653412601940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 6789122473134578204686) (lf 1794139) (lf 1794139)) (lf 3408183)) (node (node (lf 123156108083344) (lf 131953072963630) (lf 123156108083344) (lf 123156108083344)) (node (lf 1144019321196298414) (lf 1022438071088152588) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8707908163813707907236) (lf 6789122477532624715798) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391859))) (node (node (node (lf 1597603) (lf 16912539732) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 1026943872557416502) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1022420481854636088) (lf 13893198019) (lf 13893198019)) (node (lf 1085498367919587504) (lf 8117540266714912718896) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927837190347636870) (lf 981884780365135902) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 8043744298613848326220) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 7969714092754625363980) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1148555360443678910)) (node (node (lf 12416458905) (lf 1144013272941756460) (lf 12416458905) (lf 12416458905)) (node (lf 101717040857240) (lf 139654084608086) (lf 101717040857240) (lf 101717040857240)) (node (lf 123160135155916) (lf 8117414147233648443406) (lf 123160135155916) (lf 123160135155916)) (lf 3342663)) (node (node (lf 125906229502117) (lf 139654889586734) (lf 125906229502117) (lf 125906229502117)) (node (lf 499745) (lf 1022405086275698708) (lf 499745) (lf 499745)) (node (lf 132506789404901) (lf 7010609507207108591638) (lf 132506789404901) (lf 132506789404901)) (lf 100064484048926))) (node (node (node (lf 1368199) (lf 17047486597) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1008918479199895610) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 972880880249536572) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 7969876248729490063420) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 139650459451422) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1144039663368699980) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 7969822179145682452492) (lf 48933972254741) (lf 48933972254741)) (lf 3277079)) (node (node (lf 499725) (lf 139649520140332) (lf 499725) (lf 499725)) (node (lf 499771) (lf 138553767755876) (lf 499771) (lf 499771)) (node (lf 139653010899158) (lf 7231844334202947633172) (lf 139653010899158) (lf 139653010899158)) (lf 3359063)) (node (node (lf 6715398561535624495238) (lf 1008918478797242420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 1022420479572934678) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133264657432618) (lf 7010555469509138186272) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 139649520541740))) (node (node (node (lf 1384593) (lf 17047715973) (lf 1384593) (lf 1384593)) (node (lf 131404458762415) (lf 1144031965579231290) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 1044959921408114758) (lf 1695823) (lf 1695823)) (lf 974903)) (node (node (lf 46732801155093) (lf 126450682986526) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930775) (lf 139654889848910) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384919) (lf 6124985643284297842702) (lf 14564384919) (lf 14564384919)) (lf 3391789)) (node (node (lf 4228128799) (lf 139654889570348) (lf 4228128799) (lf 4228128799)) (node (lf 138551150149804) (lf 1022398488668962828) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 7010609506107596963860) (lf 843875) (lf 843875)) (lf 3424613)) (node (node (lf 11342766245) (lf 138553498959924) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1022424878290599968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 7969876233336327274528) (lf 7315693645) (lf 7315693645)) (lf 139650057412660)))) (node (node (node (node (lf 1138821) (lf 131955086630988) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 1135020368009478198) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 1022413883576811558) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 7305766428382346068006) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 139649654046750) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 927853679062138956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 8117234002149041668108) (lf 123709085573325) (lf 123709085573325)) (lf 2089211)) (node (node (lf 2214797333) (lf 138553766739998) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 1008926177660452950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569931) (lf 7305631307199385174030) (lf 14698569931) (lf 14698569931)) (lf 3522871)) (node (node (lf 12013838499) (lf 1008926174976098350) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 1022399588314824718) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798918) (lf 7305631311597431685142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539315))) (node (node (node (lf 303109) (lf 131955757736022) (lf 303109) (lf 303109)) (node (lf 103915460059277) (lf 8486529194683838267446) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 1022425979412856888) (lf 14698504331) (lf 14698504331)) (node (lf 1085497268139327664) (lf 7969840217733447778360) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288473615) (lf 138550679355422) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 1080981572004003916) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 7010510422517748121612) (lf 6107603027) (lf 6107603027)) (lf 3547567)) (node (node (lf 745503) (lf 1144014372453400620) (lf 745503) (lf 745503)) (node (lf 4228358203) (lf 138553499271258) (lf 4228358203) (lf 4228358203)) (node (lf 138553499295948) (lf 8117450176030667472910) (lf 138553499295948) (lf 138553499295948)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 1008906384169156660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 401441) (lf 828743701940862996) (lf 401441) (lf 401441)) (node (lf 1080992019110461640) (lf 7969876227838769135638) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 119855827861534))) (node (node (node (lf 598033) (lf 131956697243748) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 1144026468021010490) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960662733) (lf 1044959920737026108) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224480056518695862450) (lf 8560262135479863541828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 981896874993221662) (lf 14027071633) (lf 14027071633)) (node (lf 134702859493557) (lf 139654084526156) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974708232082422267924) (lf 7969840193544191967244) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3490077)) (node (node (lf 4093911061) (lf 1144031964639707180) (lf 4093911061) (lf 4093911061)) (node (lf 4094074925) (lf 139653413601382) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 8560009907512451268628) (lf 15101305049) (lf 15101305049)) (lf 3490135)) (node (node (lf 8486322024707295297670) (lf 123157382594612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 1022435872735952918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 7010591498306157215776) (lf 1941707) (lf 1941707)) (lf 131953073365038))) (node (node (node (lf 1646761) (lf 837764092583575582) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 1135026965347778618) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 1022438076188426328) (lf 114912858300559) (lf 114912858300559)) (lf 17114783975)) (node (node (lf 98966046916740) (lf 981902372551442462) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 139652338729044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 7969660050658608447502) (lf 14430036119) (lf 14430036119)) (lf 3408175)) (node (node (lf 4228112399) (lf 1008906383766503470) (lf 4228112399) (lf 4228112399)) (node (lf 4228341791) (lf 1022407284762116108) (lf 4228341791) (lf 4228341791)) (node (lf 1859779) (lf 8117423157731438084116) (lf 1859779) (lf 1859779)) (lf 3424615)) (node (node (lf 11879653541) (lf 139654084329524) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1022435873407041568) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 8560181050895361425440) (lf 16980517101) (lf 16980517101)) (lf 1026920779524898870)))) (node (node (node (node (lf 1138823) (lf 138552290615374) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 139650191228982) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1022425978204897318) (lf 15638143177) (lf 15638143177)) (node (lf 132507192074449) (lf 7010591507102250238000) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81604190059559036492267526) (lf 98961684070430) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1080961228892078224) (lf 1144027568740614220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085556937) (lf 7969669056758351577100) (lf 123709085556937) (lf 123709085556937)) (lf 139104127525053)) (node (node (lf 5972959257) (lf 16913399838) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 1026943874704900182) (lf 3825655861) (lf 3825655861)) (node (lf 6241869909) (lf 8560009904213916385294) (lf 6241869909) (lf 6241869909)) (lf 3473723)) (node (node (lf 55528357437477) (lf 1026943872020545582) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228325425) (lf 1022413881966198798) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 7010510428015306260502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633))) (node (node (node (lf 1351813) (lf 138553095921754) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 1135033562149208118) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 972878682836893752) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7969876246530466807864) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 102260219002910) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 1080983771027292236) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 7231916387398939181068) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 6107389983) (lf 1135009372221947948) (lf 6107389983) (lf 6107389983)) (node (lf 9224227824150620029098) (lf 1080990369036681306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101255887) (lf 7231799298206673846292) (lf 15101255887) (lf 15101255887)) (lf 3293521)) (node (node (lf 56628003266595) (lf 8043618184630142189620) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 1022424877485293588) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 8117540252421261557782) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 16912539678))) (node (node (node (lf 1253511) (lf 139653278654564) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 123157785247802) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 1044959920871243838) (lf 130305886822541) (lf 130305886822541)) (lf 958517)) (node (node (lf 10134659219) (lf 139651667558430) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1135024767666667598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8117450174931155845132) (lf 48934106488855) (lf 48934106488855)) (lf 3178789)) (node (node (lf 6241624097) (lf 1144034163662995500) (lf 6241624097) (lf 6241624097)) (node (lf 103916399665325) (lf 138554573095012) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272225) (lf 6936768486617095995412) (lf 15101272225) (lf 15101272225)) (lf 3359067)) (node (node (lf 3825541159) (lf 1008923976355463220) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 1022408385615937568) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958091) (lf 7969840204539308245024) (lf 1958091) (lf 1958091)) (lf 918833288956182580))) (node (node (node (lf 9597722763) (lf 123156845395998) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 131956429242426) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 6124958620587021942796) (lf 131405666967695) (lf 131405666967695)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 123159932780574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 125359358771284) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 6789077437138304417806) (lf 5973401685) (lf 5973401685)) (lf 3309873)) (node (node (lf 270367) (lf 1135009372356165678) (lf 270367) (lf 270367)) (node (lf 34638576148511) (lf 1022418279878557708) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 8117459186528457113620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359083)) (node (node (lf 15637815465) (lf 1080966177364590646) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 1044959918857977888) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 8560280130087163756576) (lf 15906676941) (lf 15906676941)) (lf 102263507550266)))) (node (node (node (node (lf 1335435) (lf 15033475156) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 1008926175512969270) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 1022424879364341808) (lf 13893214411) (lf 13893214411)) (node (lf 132507057856689) (lf 8117414165925346115632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 783705509597364358) (lf 131953475354654) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959873587) (lf 1035940071327039564) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 6936696424625011425292) (lf 132506252353737) (lf 132506252353737)) (lf 1139548160517701820)) (node (node (lf 14563877015) (lf 810742496564248620) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974313) (lf 8486529212276024311894) (lf 101717107974313) (lf 101717107974313)) (node (lf 139103322218715) (lf 7674674275065304383502) (lf 139103322218715) (lf 139103322218715)) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 1144039661355434030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516129) (lf 1022431474152505358) (lf 516129) (lf 516129)) (node (lf 1908841) (lf 7010591492808599076886) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 319495) (lf 125359358771207) (lf 319495) (lf 319495)) (node (lf 130304812884109) (lf 139654889652278) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1044959920468590648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023651) (lf 8117504242315940200504) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 1026922976333217822) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 1035951073288568908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 6936804511016068513804) (lf 48933972369477) (lf 48933972369477)) (lf 3244303)) (node (node (lf 761889) (lf 1144026467081486380) (lf 761889) (lf 761889)) (node (lf 1126004372998078634) (lf 139654084640858) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114554583) (lf 6493974571253223391252) (lf 17114554583) (lf 17114554583)) (lf 3424597)) (node (node (lf 88859811120682653817520134) (lf 1144016572013559860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 1022438071625023508) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 7010510433512864399392) (lf 892971) (lf 892971)) (lf 94566926155820))) (node (node (node (lf 1253509) (lf 139653412601861) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 8043744288718243676218) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 972885279906660420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980549861)) (node (node (lf 14161207443) (lf 117653516222494) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 131956429406286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 8560262104693537964044) (lf 14564384979) (lf 14564384979)) (lf 3211559)) (node (node (lf 6241624077) (lf 139653010522156) (lf 6241624077) (lf 6241624077)) (node (lf 103916332548268) (lf 139654084739174) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709890896033) (lf 6936804515414115024916) (lf 123709890896033) (lf 123709890896033)) (lf 3539291)) (node (node (lf 7046766629) (lf 1144034164199866420) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 1022420480244023328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 7674701306558673305632) (lf 2056363) (lf 2056363)) (lf 131953476018228))) (node (node (node (lf 13624270987) (lf 139649519812638) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 1080989267377553466) (lf 3288719377) (lf 3288719377)) (node (lf 16040714383) (lf 6051198665889813790732) (lf 16040714383) (lf 16040714383)) (lf 860249)) (node (node (lf 963853893275631750) (lf 139652607197214) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 131956696973396) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687640) (lf 7305586271203111387150) (lf 123159866687640) (lf 123159866687640)) (lf 3473717)) (node (node (lf 10805772432) (lf 1008918478394589230) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866551) (lf 1022425976460066828) (lf 140200551866551) (lf 140200551866551)) (node (lf 134705812644005) (lf 8560262109091584475156) (lf 134705812644005) (lf 134705812644005)) (lf 3539307)) (node (node (lf 3959791659) (lf 7896125297933001785398) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 828752499644497956) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 8117396144929766834212) (lf 15906480301) (lf 15906480301)) (lf 1026922978548154426))))) (node (node (node (node (node (lf 286739) (lf 112159112200268) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 1135019268497834038) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 1022435873675477028) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 7010591501604692099110) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 981880382318559262) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849681) (lf 138554572750906) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513254010252525584) (lf 7231790286609372577804) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1007707)) (node (node (lf 2214797335) (lf 17047486494) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 16913399892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191374922) (lf 6936696425724523053070) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3424567)) (node (node (lf 123156108083344) (lf 139649654358062) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044470) (lf 1130524462145044492) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003074083391570215076) (lf 6936696430122569564182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 17046741076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 131956429209654) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 846777893270290488) (lf 14698537163) (lf 14698537163)) (node (lf 8892402629997261095088) (lf 8560280138883256778800) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1187857) (lf 123157516566558) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1008923977966075980) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 8117288045344570212364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162371)) (node (node (lf 14563942553) (lf 8043600165833586163756) (lf 14563942553) (lf 14563942553)) (node (lf 101717040758936) (lf 139654889914454) (lf 101717040758936) (lf 101717040758936)) (node (lf 138553499295962) (lf 7305766415188206534670) (lf 138553499295962) (lf 138553499295962)) (lf 3440973)) (node (node (lf 6641602578041397330052) (lf 819754093865517108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825606689) (lf 1022407285298987028) (lf 3825606689) (lf 3825606689)) (node (lf 132506789404841) (lf 8117414151631694954518) (lf 132506789404841) (lf 132506789404841)) (lf 102263507337246))) (node (node (node (lf 1630343) (lf 17047486599) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8486421110491804434490) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1022435875286089788) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 8117450201319434911804) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 927853678659469342) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 1135033563625603148) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995510293) (lf 8117396131735627300876) (lf 51132995510293) (lf 51132995510293)) (lf 3326231)) (node (node (lf 761869) (lf 8043744281021662281772) (lf 761869) (lf 761869)) (node (lf 33539064504365) (lf 139653279383652) (lf 33539064504365) (lf 33539064504365)) (node (lf 139653010899150) (lf 7674566191972782178324) (lf 139653010899150) (lf 139653010899150)) (lf 3408215)) (node (node (lf 8486285992611741450374) (lf 1144026467618357300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 1022424877619511318) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 7969786161343779700768) (lf 1958125) (lf 1958125)) (lf 918829990421299246))) (node (node (node (lf 1646737) (lf 17047715975) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 1008926175781404730) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1022435876628267088) (lf 44535523106831) (lf 44535523106831)) (lf 7986798679)) (node (node (lf 5704687637) (lf 16106815518) (lf 5704687637) (lf 5704687637)) (node (lf 31339772698647) (lf 981902372551442516) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 6789068429939049660430) (lf 119311441649815) (lf 119311441649815)) (lf 3440941)) (node (node (lf 18144022421519) (lf 8043591159733843034158) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 1022399588180606988) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 7231970434992514236436) (lf 811043) (lf 811043)) (lf 3457381)) (node (node (lf 11879653543) (lf 139653010587700) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1022425977802244128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 8117450185926272122912) (lf 7315693613) (lf 7315693613)) (lf 139650056749063)))) (node (node (node (node (lf 1204357) (lf 138552156397644) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 981884780365381686) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1022418281623388198) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 7969849215037097885734) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 819754091852234782) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328744) (lf 7896134317226884448332) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595533) (lf 8559955859918876213260) (lf 132505178595533) (lf 132505178595533)) (lf 2056411)) (node (node (lf 3825410069) (lf 139653278367774) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 1080983771698380886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820241098) (lf 7674566188674247294990) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359035)) (node (node (lf 11476983971) (lf 1080983769014026286) (lf 11476983971) (lf 11476983971)) (node (lf 4228358201) (lf 1022405085873045518) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 7674566193072293806102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619))) (node (node (node (lf 565253) (lf 138552827486294) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 1080989267109118006) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1022431476971077688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 8117414170323392626744) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 139650190983198) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1135024767532449868) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8117315066942334484492) (lf 6107619411) (lf 6107619411)) (lf 3383707)) (node (node (lf 483347) (lf 8043618180232095678508) (lf 483347) (lf 483347)) (node (lf 94905178124558541550665770) (lf 139653010899034) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288663) (lf 8117540248023215046670) (lf 15101288663) (lf 15101288663)) (lf 3490127)) (node (node (lf 8412526040113757855876) (lf 1080963978207084596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806195463340117327904) (lf 1022418280415428628) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1080992019110461608) (lf 8117450180428713984022) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 126450682544133))) (node (node (node (lf 335897) (lf 131956696973319) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 1008919578711539770) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 1022424880303865918) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007157) (lf 8560280149878373056580) (lf 2007157) (lf 2007157))) (node (node (lf 14027202705) (lf 123158993141790) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 139654889832524) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 8117414146134136815628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3522845)) (node (node (lf 6241394709) (lf 1008926174841880620) (lf 6241394709) (lf 6241394709)) (node (lf 499765) (lf 16913400032) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 7231862348601457147924) (lf 15101305041) (lf 15101305041)) (lf 3539287)) (node (node (lf 1384489) (lf 131953475616820) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1022438071759241238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675)) (lf 138550143131694))) (node (node (node (lf 7379454317793767374980) (lf 918828887084204062) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 1144034164602519610) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 1044959922616074328) (lf 14027448519) (lf 14027448519)) (lf 17114783959)) (node (node (lf 98966248267908) (lf 123159664312350) (lf 98966248267908) (lf 98966248267908)) (node (lf 93696104730989123407757334) (lf 131956025802836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 8117234003248553295886) (lf 16577650839) (lf 16577650839)) (lf 3440943)) (node (node (lf 34636696838159) (lf 1135007173332877358) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 1022408384273760268) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 7969876226739257507860) (lf 1859747) (lf 1859747)) (lf 3457383)) (node (node (lf 12416524453) (lf 139654889635892) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 972865488697360416) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 8117504229121800667168) (lf 16175177933) (lf 16175177933)) (lf 138550680002614)))) (node (node (node (node (lf 1204359) (lf 138552290631758) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1008923976489680950) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1022431475763118118) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074417) (lf 7969822198936891752496) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370723245044590043142) (lf 981883680853491742) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 963882476215369804) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 8117243009348296425484) (lf 132505178579145) (lf 132505178579145)) (lf 1139548161054703836)) (node (node (lf 10268893333) (lf 17047617566) (lf 10268893333) (lf 10268893333)) (node (lf 466999) (lf 131956429471830) (lf 466999) (lf 466999)) (node (lf 6241869901) (lf 6936768483318561112078) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 55528894341157) (lf 131956429144110) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325409) (lf 1022418280012775438) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 6936768487716607623190) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251))) (node (node (node (lf 1613957) (lf 139652607549530) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 1144040761403949110) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 990893079735795768) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007267) (lf 8117450199120411656248) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 963872580610506782) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1135026966555738188) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 7674638245168773726220) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 270357) (lf 918828887621337132) (lf 270357) (lf 270357)) (node (lf 1126004373065261234) (lf 1135033564565127258) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17114603735) (lf 7969669061156398088212) (lf 17114603735) (lf 17114603735)) (lf 3342673)) (node (node (lf 56628540203047) (lf 1008908583192444980) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1022425976996937748) (lf 13624713411) (lf 13624713411)) (node (lf 1080992018976014504) (lf 7010501426313609642016) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 17046741022))) (node (node (node (lf 1384583) (lf 131956831461478) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 1035930175722389562) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 1022425980218163268) (lf 130306960629901) (lf 130306960629901)) (lf 7852564565)) (node (node (lf 12013707411) (lf 113255335444510) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1008926177123582030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 8117459182130410602508) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195173)) (node (node (lf 4093812749) (lf 1026943871886327852) (lf 4093812749) (lf 4093812749)) (node (lf 139100906021045) (lf 139654084722788) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101206689) (lf 7231916391796985692180) (lf 15101206689) (lf 15101206689)) (lf 3391835)) (node (node (lf 7046766631) (lf 1144031965176578100) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1022413883174158368) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 8117414157129253093408) (lf 1958059) (lf 1958059)) (lf 98964972666932))) (node (node (node (lf 11476770955) (lf 1026915279751708702) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 138553499009082) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893198023) (lf 7010402336126691033100) (lf 13893198023) (lf 13893198023)) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 1026940568519524382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 16107962452) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691760790363645214744) (lf 6936651389728249266190) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375413)) (node (node (lf 2214846481) (lf 1144016571610906670) (lf 2214846481) (lf 2214846481)) (node (lf 34638576082975) (lf 1022420478901846028) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 7969930269934786052116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391851)) (node (node (lf 15637881001) (lf 1135009372893036598) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 1022408385884373028) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 6789149506826970382372) (lf 15906676909) (lf 15906676909)) (lf 102263641767994)))) (node (node (node (node (lf 1597579) (lf 125353251864660) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 1080983769550897206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022431476434206768) (lf 13758980291) (lf 13758980291)) (node (lf 132507057660081) (lf 7674728336952530599984) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 927820697673220230) (lf 139650056749086) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691405331) (lf 131955086229580) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353681) (lf 7010483400919983849484) (lf 132506252353681) (lf 132506252353681)) (lf 9335178535360133824700)) (node (node (lf 10805780629) (lf 8043591158634331406380) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974297) (lf 1144039664039788630) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103053766861) (lf 8117396132835138928654) (lf 139103053766861) (lf 139103053766861)) (lf 3162439)) (node (node (lf 88255274414894044227608580) (lf 1144040760867078190) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4094107697) (lf 1022435872199081998) (lf 4094107697) (lf 4094107697)) (node (lf 7047274597) (lf 7305739397988488773654) (lf 7047274597) (lf 7047274597)) (lf 3219847))) (node (node (node (lf 581639) (lf 126458870415365) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 918836584202731578) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 1022424880169648188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023635) (lf 8117540271112959230008) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 1035930175722176542) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 131956429389900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 7010591487311040937996) (lf 51132995625029) (lf 51132995625029)) (lf 3260687)) (node (node (lf 172045) (lf 981879282807242796) (lf 172045) (lf 172045)) (node (lf 1548349) (lf 139654889947226) (lf 1548349) (lf 1548349)) (node (lf 17114554575) (lf 6789122476433113088020) (lf 17114554575) (lf 17114554575)) (lf 3473749)) (node (node (lf 88859811120685952419553286) (lf 918833285667848244) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161633475) (lf 1044959918052671508) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 8117315077937450762272) (lf 811083) (lf 811083)) (lf 1026915281966759980))) (node (node (node (lf 1384581) (lf 16913399941) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 1008923976758116410) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1022438074846249028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549813)) (node (node (lf 945853788350218387) (lf 119852807913502) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 138553499172942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 8560280119092047478796) (lf 119311441748119) (lf 119311441748119)) (lf 3260711)) (node (node (lf 10478164998020239884300) (lf 1144039661221216300) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1135011022429913260) (lf 139654890045542) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622460577) (lf 7231952420594004721684) (lf 123709622460577) (lf 123709622460577)) (lf 3318163)) (node (node (lf 3825606697) (lf 1026943872423198772) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 1130506871300915232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1663147) (lf 8117423164328507850784) (lf 1663147) (lf 1663147)) (lf 138550545784884))) (node (node (node (lf 909820592747806859) (lf 810743593928343582) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11215841098488869093392) (lf 1144039662160740410) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781587041621250719886) (lf 6493920523659648335884) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 860217)) (node (node (lf 7896026202252887867526) (lf 125359358771230) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 138553766740052) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374549144) (lf 7674521152677973508110) (lf 119311374549144) (lf 119311374549144)) (lf 3506485)) (node (node (lf 123156108083344) (lf 1144026467215704110) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 1022431474018287628) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 8560280123490093989908) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 3020251147) (lf 8043699250522946633782) (lf 3020251147) (lf 3020251147)) (node (lf 7047094345) (lf 1022420480512458788) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 8560118002699601379364) (lf 7449927759) (lf 7449927759)) (lf 131953878671418))))) (node (node (node (node (node (lf 548899) (lf 963882479369502796) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 1144026467752575030) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 1022438072698765348) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 7231952430489609371686) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046280383705464964) (lf 123156979630110) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 139654084378682) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513254010252492816) (lf 7674512144379207122956) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1007675)) (node (node (lf 3825410071) (lf 1035953265466703902) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 17047617620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853203) (lf 7010483402019495477262) (lf 14832853203) (lf 14832853203)) (lf 3473719)) (node (node (lf 2617548835) (lf 1008923975952810030) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 1044959917515800588) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 7010483406417541988374) (lf 1892455) (lf 1892455)) (lf 3473779))) (node (node (node (lf 106501) (lf 981902375437156438) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 138553498976310) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1022421581366280248) (lf 13893197963) (lf 13893197963)) (node (lf 1085498367919390896) (lf 7010609525898806263864) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1140973581) (lf 1035927976698888222) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 8412679180088710447180) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 8560009903114404757516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293443)) (node (node (lf 14564139161) (lf 1008906383632285740) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 1026943874973335642) (lf 101716906541208) (lf 101716906541208)) (node (lf 1135030266232520908) (lf 8117423154432903200782) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3457357)) (node (node (lf 8412490009117514285188) (lf 7896026217641687826484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 466993) (lf 1022408384810631188) (lf 466993) (lf 466993)) (node (lf 132506789388489) (lf 7674701301061115166742) (lf 132506789388489) (lf 132506789388489)) (lf 102263641554974))) (node (node (node (lf 204817) (lf 1035953267547095140) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 1080976073237823546) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 1022438074309378108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 8117540273311982485564) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 112155823800350) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 1144040762880344140) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632900) (lf 8560117989505461846028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3440925)) (node (node (lf 761917) (lf 1008923975818592300) (lf 761917) (lf 761917)) (node (lf 4094124085) (lf 131956832206950) (lf 4094124085) (lf 4094124085)) (node (lf 139653010866382) (lf 7969714097152671875092) (lf 139653010866382) (lf 139653010866382)) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 1144027567130001460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 1022425977131155478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 8117360113933724549152) (lf 1941731) (lf 1941731)) (lf 95666437783598))) (node (node (node (lf 1384601) (lf 810742494416699422) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 8486484160886587736122) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806735) (lf 1022438075651555408) (lf 61028331806735) (lf 61028331806735)) (lf 7986798647)) (node (node (lf 83572884127876) (lf 16912121886) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 131955757334612) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 7010429358823966933006) (lf 135804250415255) (lf 135804250415255)) (lf 3457325)) (node (node (lf 2080563215) (lf 6863008546213539004462) (lf 2080563215) (lf 2080563215)) (node (lf 4228341815) (lf 1022405085738827788) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 7969840197942238478356) (lf 1876195) (lf 1876195)) (lf 3506533)) (node (node (lf 12416524455) (lf 1144039661758087220) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 1022431475360464928) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315497005) (lf 8560172043696106668064) (lf 7315497005) (lf 7315497005)) (lf 837769595174993974)))) (node (node (node (node (lf 1335429) (lf 139651668025420) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 123157516812342) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1022420480646676518) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 8117423167627042734118) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603766799) (lf 837768490630152222) (lf 25840603766799) (lf 25840603766799)) (node (lf 1080961229026328720) (lf 1008919579919499340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353743) (lf 5903633720499123699724) (lf 132506252353743) (lf 132506252353743)) (lf 2056379)) (node (node (lf 5972893717) (lf 138553900974110) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 1135026967226826838) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 7969714093854136991758) (lf 1810525) (lf 1810525)) (lf 3391803)) (node (node (lf 1351717) (lf 1135026964542472238) (lf 1351717) (lf 1351717)) (node (lf 4228358193) (lf 1022407284896333838) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 7969714098252183502870) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375481))) (node (node (node (lf 1155205) (lf 1035947767908483077) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 1144039661892304950) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 972878681226281016) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 8117423177522647384120) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 918836583665713182) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1144031966787190860) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 6789194529629104635916) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 483339) (lf 1008908582655574060) (lf 483339) (lf 483339)) (node (lf 105016045559979) (lf 1135032465053483098) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101288655) (lf 5903633724897170210836) (lf 15101288655) (lf 15101288655)) (lf 3211601)) (node (node (lf 1368103) (lf 1135007173735530548) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1022420479438716948) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 8117459187627968741398) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 16107233310))) (node (node (node (lf 79791760605869320014184452) (lf 138553767010404) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1135020368277913658) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1022431477373730878) (lf 130306155323533) (lf 130306155323533)) (node (lf 958565) (lf 8560280160873489334360) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 131955086163998) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 981897974504915022) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 7231979437793722482700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3440927)) (node (node (lf 4093911053) (lf 8412697176895033917484) (lf 4093911053) (lf 4093911053)) (node (lf 499757) (lf 17047617760) (lf 499757) (lf 499757)) (node (lf 15101304993) (lf 7010510426915794632724) (lf 15101304993) (lf 15101304993)) (lf 3178841)) (node (node (lf 2751782949) (lf 139650057011252) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 1044959918186889238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 8117396142730743578656) (lf 1958115) (lf 1958115)) (lf 139649654759470))) (node (node (node (lf 1006739467) (lf 94563637493790) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1026943872825851962) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1044959922884509788) (lf 114912858267791) (lf 114912858267791)) (lf 17114783927)) (node (node (lf 1237015) (lf 138552827101214) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 138553095569492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 5903633721598635327502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457327)) (node (node (lf 10551816850933027094542) (lf 1144014372587618350) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228309023) (lf 1022413881831981068) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 8117450179329202356244) (lf 1876069) (lf 1876069)) (lf 3506535)) (node (node (lf 15637749925) (lf 7527109351664846848054) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1022438072430329888) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 8117540257918819696672) (lf 16175177901) (lf 16175177901)) (lf 139650191630390)))) (node (node (node (node (lf 1597575) (lf 139651802243150) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 1080981570527608886) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 1044959919260631078) (lf 6107537483) (lf 6107537483)) (node (lf 132507191877809) (lf 8117396151526836600880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198713999) (lf 123157382332446) (lf 113811198713999) (lf 113811198713999)) (node (lf 3691421747) (lf 981896874993287244) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 6493974566855176880140) (lf 132506252353741) (lf 132506252353741)) (lf 1139548161054703804)) (node (node (lf 10805780631) (lf 17047715870) (lf 10805780631) (lf 10805780631)) (node (lf 3825655833) (lf 138553499238486) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 8117360104038119899150) (lf 6241820749) (lf 6241820749)) (lf 3473729)) (node (node (lf 88253503491431971867082756) (lf 138553498910766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516153) (lf 1022424877082640398) (lf 516153) (lf 516153)) (node (lf 8781695141208057757862) (lf 8117360108436166410262) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473785))) (node (node (node (lf 122887) (lf 139652607197191) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 138554572718134) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1022438074040942648) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007251) (lf 7969885253729721565240) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 981886979388424222) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 1144034165810479180) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 8117360102938608271372) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 270349) (lf 7896125292435443646508) (lf 270349) (lf 270349)) (node (lf 1126004373065261226) (lf 1144040763819868250) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 17114603727) (lf 8117243013746342936596) (lf 17114603727) (lf 17114603727)) (lf 3375445)) (node (node (lf 88858040197222780681601030) (lf 1080966177230372916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 1022431474555158548) (lf 14161584323) (lf 14161584323)) (node (lf 893027) (lf 8117306070738196004896) (lf 893027) (lf 893027)) (lf 810742499852582956))) (node (node (node (lf 1646727) (lf 131956831477862) (lf 1646727) (lf 1646727)) (node (lf 97318524510375) (lf 131953878270010) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 1022431477776384068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564533)) (node (node (lf 14161191059) (lf 123159127375902) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1080983771161509966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 8117504218126684389388) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3309861)) (node (node (lf 6241296397) (lf 131956429127724) (lf 6241296397) (lf 6241296397)) (node (lf 139100906021037) (lf 139654890029156) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961617) (lf 8117360107336654782484) (lf 123709890961617) (lf 123709890961617)) (lf 3440987)) (node (node (lf 3288670245) (lf 1008926175378751540) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 828750299010629664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859787) (lf 7231979448788838760480) (lf 1859787) (lf 1859787)) (lf 981883683739484212))) (node (node (node (lf 13624254603) (lf 131952938418206) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 139653010636858) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 8117206980551277395980) (lf 13893197967) (lf 13893197967)) (lf 1144050110474928310)) (node (node (lf 84023517546404981246148614) (lf 131956025802782) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 16913268820) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 7010438366023221690382) (lf 123159866687688) (lf 123159866687688)) (lf 3391797)) (node (node (lf 270361) (lf 918829987132964910) (lf 270361) (lf 270361)) (node (lf 34638307647519) (lf 1022421578413490188) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 8117504222524730900500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 1400875) (lf 1144016572147777590) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 1022413883442593828) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 6789194542823244169252) (lf 16980484301) (lf 16980484301)) (lf 963872583764852794)))) (node (node (node (node (lf 1335443) (lf 16107216980) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1135026965079343158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1044959919931719728) (lf 14698520779) (lf 14698520779)) (node (lf 132506789224625) (lf 8117450194722365145136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7600842263877932630150) (lf 927841584031383582) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282405043) (lf 138552155996236) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 7231844329804901122060) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114783935)) (node (node (lf 12416393365) (lf 1008905284120641580) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 1135033564296691798) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103322218701) (lf 7010609502809062080526) (lf 139103322218701) (lf 139103322218701)) (lf 3211591)) (node (node (lf 125906229436579) (lf 138554572652590) (lf 125906229436579) (lf 125906229436579)) (node (lf 499769) (lf 1022438071222370318) (lf 499769) (lf 499769)) (node (lf 7047274569) (lf 7674674279463350894614) (lf 7047274569) (lf 7047274569)) (lf 3416479))) (node (node (node (lf 1171591) (lf 16107962373) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 7896125300132025040954) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 1022425979681292348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023603) (lf 8560280143281303289912) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 131953878056990) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593222676) (lf 138553499156556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133264076869) (lf 7231952416195958210572) (lf 51133264076869) (lf 51133264076869)) (lf 3162391)) (node (node (lf 499733) (lf 123156845723692) (lf 499733) (lf 499733)) (node (lf 4094124085) (lf 1035953273654001764) (lf 4094124085) (lf 4094124085)) (node (lf 17114521807) (lf 6936696429023057936404) (lf 17114521807) (lf 17114521807)) (lf 3490133)) (node (node (lf 127005875314855) (lf 7896125296833490157620) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1022405086409916438) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 6789194540624220913696) (lf 811051) (lf 811051)) (lf 131952939147308))) (node (node (node (lf 1646725) (lf 17047617669) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 8486466146488078221370) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1044959921273897028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829)) (node (node (lf 1220629) (lf 15033073694) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 139653010800718) (lf 1499191) (lf 1499191)) (node (lf 14564384967) (lf 5534689832924518449166) (lf 14564384967) (lf 14564384967)) (lf 3309863)) (node (node (lf 2214846487) (lf 1144040760732860460) (lf 2214846487) (lf 2214846487)) (node (lf 138551150198964) (lf 17047716080) (lf 138551150198964) (lf 138551150198964)) (node (lf 1013430876934635680) (lf 7969822183543728963604) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3514795)) (node (node (lf 7046832169) (lf 1035951071677956148) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 1022421579755667488) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023323630321834) (lf 8560145022098342395936) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 138550545801268))) (node (node (node (lf 1155085) (lf 819750793317302302) (lf 1155085) (lf 1155085)) (node (lf 97318524526737) (lf 1080990366889197626) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 6789068428839538032652) (lf 1712209) (lf 1712209)) (lf 729145)) (node (node (lf 963870386017198214) (lf 126458870415390) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322663) (lf 139653278367828) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905540248) (lf 8117243010447808053262) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522869)) (node (node (lf 15033704600) (lf 981880382318870574) (lf 15033704600) (lf 15033704600)) (node (lf 140200551833775) (lf 972854491970469900) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074085041039229124) (lf 6125039690877872898070) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3482023)) (node (node (lf 3959808043) (lf 1008918478931460150) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 1022424878559035428) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 8117450188125295378468) (lf 7449927727) (lf 7449927727)) (lf 138550948438074))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026932874152804428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1080977172481032246) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 1044959919126413348) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 8560118003799113007142) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891447050372) (lf 138550142418974) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833297) (lf 139654889685050) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513254010118275088) (lf 7969660049559096819724) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2072827)) (node (node (lf 5972893719) (lf 131956696973342) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 17047715924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853195) (lf 7231844330904412749838) (lf 14832853195) (lf 14832853195)) (lf 3506487)) (node (node (lf 11208532131) (lf 1135024765519183918) (lf 11208532131) (lf 11208532131)) (node (lf 139650796011694) (lf 1022398488803180558) (lf 139650796011694) (lf 139650796011694)) (node (lf 57731273252903) (lf 7231844335302459260950) (lf 57731273252903) (lf 57731273252903)) (lf 3506547))) (node (node (node (lf 172037) (lf 1026938371710943318) (lf 172037) (lf 172037)) (node (lf 95119232770189) (lf 139653010604086) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 1022424879901212728) (lf 14698504387) (lf 14698504387)) (node (lf 1085498367650955440) (lf 7231970454783723536440) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214731791) (lf 131953609588766) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 8486466156383682871372) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 8117306059743079727116) (lf 5839167571) (lf 5839167571)) (lf 3449251)) (node (node (lf 483359) (lf 1135007173198659628) (lf 483359) (lf 483359)) (node (lf 1531963) (lf 131956429504602) (lf 1531963) (lf 1531963)) (node (lf 138553297944780) (lf 7969876223440722624526) (lf 138553297944780) (lf 138553297944780)) (lf 3490125)) (node (node (lf 8412526037914533249156) (lf 8043600170231632674868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 466977) (lf 1022413882368851988) (lf 466977) (lf 466977)) (node (lf 132506789388457) (lf 8117423158830949711894) (lf 132506789388457) (lf 132506789388457)) (lf 8926167070))) (node (node (node (lf 335889) (lf 1035953267681312868) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 1135019268766269498) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1130524465366270012) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 8117459212916736180292) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 963882476215304222) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 138554572898380) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 7231970430594467725324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3473693)) (node (node (lf 2214764557) (lf 1135024765384966188) (lf 2214764557) (lf 2214764557)) (node (lf 4094124077) (lf 138553901973606) (lf 4094124077) (lf 4094124077)) (node (lf 139652608213198) (lf 8117288049742616723476) (lf 139652608213198) (lf 139652608213198)) (lf 3473751)) (node (node (lf 8486322024707362447494) (lf 981883680853753908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926090784102505085681668) (lf 1022431474689376278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056429) (lf 6936804522011184791584) (lf 2056429) (lf 2056429)) (lf 981880385204600878))) (node (node (node (lf 1646745) (lf 819749693805658142) (lf 1646745) (lf 1646745)) (node (lf 105015105872015) (lf 1080983769819332666) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920480632667160590) (lf 1044959922079203408) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7986667575)) (node (node (lf 810731505810817156) (lf 17046339614) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 138552827101268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 7231790287708884205582) (lf 14430134423) (lf 14430134423)) (lf 3522861)) (node (node (lf 4228112407) (lf 8043600166933097791534) (lf 4228112407) (lf 4228112407)) (node (lf 4228341807) (lf 1130491476795719692) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 8117414150532183326740) (lf 1892579) (lf 1892579)) (lf 3408231)) (node (node (lf 15637749927) (lf 1144040761269731380) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 972865487086747680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 8117459193125526880288) (lf 16175177957) (lf 16175177957)) (lf 981884783251111990)))) (node (node (node (node (lf 1597573) (lf 131955220865102) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 131953609834550) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 1022424878693253158) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 6936804530807277813808) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863667727) (lf 918833285130780702) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961229026295952) (lf 1135020369485873228) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595473) (lf 6789077436038792790028) (lf 132505178595473) (lf 132505178595473)) (lf 139104664395965)) (node (node (lf 3825475609) (lf 139653412601886) (lf 3825475609) (lf 3825475609)) (node (lf 3825655861) (lf 1144034166481567830) (lf 3825655861) (lf 3825655861)) (node (lf 51133398294605) (lf 8117288046444081840142) (lf 51133398294605) (lf 51133398294605)) (lf 3440955)) (node (node (lf 55528357404707) (lf 1144034163797213230) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228358177) (lf 1022408384407977998) (lf 4228358177) (lf 4228358177)) (node (lf 128108608413863) (lf 8117288050842128351254) (lf 128108608413863) (lf 128108608413863)) (lf 3408249))) (node (node (node (lf 1220741) (lf 131956026155098) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 1080990366620762166) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1022435875017654328) (lf 51132727140421) (lf 51132727140421)) (node (lf 111830139851395718072385586) (lf 7674728341350577111096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 927843783054671902) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1008926176989364300) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 6936768482219049484300) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 745531) (lf 1080966176693501996) (lf 745531) (lf 745531)) (node (lf 103916399648939) (lf 1144039664308224090) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114603739) (lf 6789077440436839301140) (lf 17114603739) (lf 17114603739)) (lf 3244369)) (node (node (lf 56628540153895) (lf 1144014372990271540) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294659) (lf 1022421578950361108) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 8117504223624242528278) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 16912523294))) (node (node (node (lf 1187975) (lf 139653278638180) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 981886979388637242) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1022435875420307518) (lf 121509793800333) (lf 121509793800333)) (lf 958549)) (node (node (lf 188435) (lf 138552155930654) (lf 188435) (lf 188435)) (node (lf 103915996881045) (lf 131955220447310) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8117423153333391573004) (lf 1761367) (lf 1761367)) (lf 3522847)) (node (node (lf 6241394701) (lf 1080983768879808556) (lf 6241394701) (lf 6241394701)) (node (lf 4094074925) (lf 17047716064) (lf 4094074925) (lf 4094074925)) (node (lf 15101272273) (lf 6789194534027151147028) (lf 15101272273) (lf 15101272273)) (lf 3277145)) (node (node (lf 3288670247) (lf 8043744285419708792884) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878448541828) (lf 1022407286104293408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056431) (lf 7010609512704666730528) (lf 2056431) (lf 2056431)) (lf 837768495663366196))) (node (node (node (lf 122891) (lf 981879282806915102) (lf 122891) (lf 122891)) (node (lf 8781505959783715651726) (lf 1035951072080609338) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448463) (lf 5903597691702104670220) (lf 14027448463) (lf 14027448463)) (lf 16577781975)) (node (node (lf 47832447049751) (lf 139652338728990) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 139652607197268) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 6493929531958414721038) (lf 1777753) (lf 1777753)) (lf 3522863)) (node (node (lf 1318945) (lf 1008908582789791790) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 828739303894351884) (lf 4228243487) (lf 4228243487)) (node (lf 57731139018789) (lf 8560172037099036901396) (lf 57731139018789) (lf 57731139018789)) (lf 3539303)) (node (node (lf 12416589993) (lf 1008908583326662710) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1130524463487221792) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 8560262115688654241824) (lf 16980484325) (lf 16980484325)) (lf 927843786880041018)))) (node (node (node (node (lf 1204363) (lf 119855693643860) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1135024766056054838) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1022418282294476848) (lf 6107553867) (lf 6107553867)) (node (lf 132507057856721) (lf 8560118009296671146032) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113811198697611) (lf 1026919677798285342) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959857203) (lf 1026932871938080844) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 6789122472035066576908) (lf 132505178579089) (lf 132505178579089)) (lf 1139548161054572732)) (node (node (lf 12416393367) (lf 1144009974406823980) (lf 12416393367) (lf 12416393367)) (node (lf 466997) (lf 139653010866262) (lf 466997) (lf 466997)) (node (lf 123709890977997) (lf 6936804512115580141582) (lf 123709890977997) (lf 123709890977997)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 139653010538542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516145) (lf 1022425976594284558) (lf 516145) (lf 516145)) (node (lf 9076870067985174806694) (lf 6936804516513626652694) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321))) (node (node (node (lf 188423) (lf 125359358771205) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 139654084345910) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 990893081346408504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007219) (lf 8117459206319666413624) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 123157785034782) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1026943874033811532) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 8560081960708442816524) (lf 981902380672499858) (lf 981902380672499858)) (lf 3326217)) (node (node (lf 499745) (lf 1008918478260371500) (lf 499745) (lf 499745)) (node (lf 1126003273486450858) (lf 138554573013082) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14698602703) (lf 6051252713483388846100) (lf 14698602703) (lf 14698602703)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 1135009372758818868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1022435872601735188) (lf 13624729795) (lf 13624729795)) (node (lf 1007725) (lf 6789149504627947126816) (lf 1007725) (lf 1007725)) (lf 918828890909671468))) (node (node (node (lf 1187973) (lf 138553901228134) (lf 1187973) (lf 1187973)) (node (lf 105015240155307) (lf 139650459664442) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 1022435875822960708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461)) (node (node (lf 12013723795) (lf 138552290164766) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135026966689955918) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 8117540246923703418892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162407)) (node (node (lf 6241624085) (lf 138553498894380) (lf 6241624085) (lf 6241624085)) (node (lf 139100905971885) (lf 138554573111398) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961569) (lf 8560081965106489327636) (lf 123709890961569) (lf 123709890961569)) (lf 3473755)) (node (node (lf 3825541157) (lf 1080983769416679476) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1022418281220735008) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 7305766425083811184672) (lf 1859755) (lf 1859755)) (lf 1026919680013271092))) (node (node (node (lf 11476787339) (lf 138550008184862) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 8486529196882861523002) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 5903624713299868942348) (lf 13893165199) (lf 13893165199)) (lf 974953)) (node (node (lf 819738705199775878) (lf 138553095569438) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 17047486548) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 7231799294908138962958) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424565)) (node (node (lf 270353) (lf 7896125293534955274286) (lf 270353) (lf 270353)) (node (lf 105015911309487) (lf 1022424876948422668) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132933) (lf 8117540251321749930004) (lf 130307766132933) (lf 130307766132933)) (lf 3457387)) (node (node (lf 3154485291) (lf 918834385179476022) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1022418281489170468) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 8560081973902582349860) (lf 16980484269) (lf 16980484269)) (lf 981886982408585274)))) (node (node (node (node (lf 1597587) (lf 16912523348) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 1144034164334084150) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 846777891659677752) (lf 13758980235) (lf 13758980235)) (node (lf 1085498367919587536) (lf 8117504237917893689392) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 927837190414786694) (lf 963870381587218462) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 139651667624012) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 7674566187574735667212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114718399)) (node (node (lf 14563877013) (lf 1135006073687015468) (lf 14563877013) (lf 14563877013)) (node (lf 101717040857256) (lf 138554572980310) (lf 101717040857256) (lf 101717040857256)) (node (lf 1135030266232520908) (lf 7969840194643703595022) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293511)) (node (node (lf 99517413531813) (lf 139654084280366) (lf 99517413531813) (lf 99517413531813)) (node (lf 499761) (lf 1044959917650018318) (lf 499761) (lf 499761)) (node (lf 7047274537) (lf 8117396137233185439766) (lf 7047274537) (lf 7047274537)) (lf 3383707))) (node (node (node (lf 1237127) (lf 16913268869) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 8043699252721969889338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1022431477239513148) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 8117423179721670639676) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 138550947823646) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447603) (lf 139653010784332) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133264076821) (lf 7674674273965792755724) (lf 51133264076821) (lf 51133264076821)) (lf 3211543)) (node (node (lf 761877) (lf 131952938745900) (lf 761877) (lf 761877)) (node (lf 4094124077) (lf 131956697989220) (lf 4094124077) (lf 4094124077)) (node (lf 123159933796558) (lf 7010483405318030360596) (lf 123159933796558) (lf 123159933796558)) (lf 3539285)) (node (node (lf 127005875364007) (lf 8043699249423435006004) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042021443) (lf 1022418280549646358) (lf 55531042021443) (lf 55531042021443)) (node (lf 614443) (lf 6936768493214165762080) (lf 614443) (lf 614443)) (lf 138550008913964))) (node (node (node (lf 1253521) (lf 17047617671) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 1135024766324490298) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1022431477910601798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974935)) (node (node (lf 5704458261) (lf 125351037141022) (lf 5704458261) (lf 5704458261)) (node (lf 34638441930791) (lf 138554572914766) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577667287) (lf 5903624714399380570126) (lf 16577667287) (lf 16577667287)) (lf 3375405)) (node (node (lf 2214846479) (lf 139654084263980) (lf 2214846479) (lf 2214846479)) (node (lf 138551150198956) (lf 1022395190134030348) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 8117396136133673811988) (lf 827491) (lf 827491)) (lf 3375461)) (node (node (lf 7046897705) (lf 131956429193268) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 1130507970812559392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 7674728328156437577760) (lf 1941613) (lf 1941613)) (lf 139650056749061))) (node (node (node (lf 5167751181) (lf 837765192095219742) (lf 5167751181) (lf 5167751181)) (node (lf 132503030849709) (lf 1135033562417643578) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513254010252525640) (lf 6936642381429482881036) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 7047159865)) (node (node (lf 963870385950048390) (lf 16107962398) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322647) (lf 131956831207508) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866572952) (lf 6493974567954688507918) (lf 123159866572952) (lf 123159866572952)) (lf 3359031)) (node (node (lf 15033704592) (lf 123156979941422) (lf 15033704592) (lf 15033704592)) (node (lf 105015844192430) (lf 1022435872064864268) (lf 105015844192430) (lf 105015844192430)) (node (lf 9003074085041039229092) (lf 6493974572352735019030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359091)) (node (node (lf 11745468587) (lf 8412634131997808754742) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1022425978070679588) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119)) (lf 138550948454458))))))
set_option maxRecDepth 524288 in
private def p24274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165a72ec02f1cb903e601f80f881f700fc07d40ff807e03fa07ec03f01f9027e01e809e813300f404c409b807a026a042c02d01090226016808881cf00bc07340f7807e03da075c02f01d515fe2b2857e8b2b159c2ca45938ace164a2c8c5670b21068e01881a2835700c40d541a78062069a0d4c03103510f2e01983ca879300cc1e443cf80660f3a1e6c03307990f4601983d086631a3419843338d1a0cca19ac68d06690cde34683368b0315942c045838aca160a34dc6870d351a6634386988d2b1a1c34a46938d0e1a4a7a6c03d1e993c4e2f68f129d9b1a2c7664ead80823ab2351c6a3000d3d6605b8f589eb7154427b4f5987da3b7a7abc09900ee01e42ee4f5587c615a41dc86489ea7192406d8f52895f175c107820d0c9212bc25880229ea7175c2ea807b1d493d467a88dc7074a36fa7a8c3a70752383a7a7c01f002e10aa1ddc3bb0856005c25b4f4d817e11a47a44f4b83fe02fc062826d1cce08f27a4c07901353d1e01e804104d9086e2f1819304353d162b585d7034e08f27a1c3a71b893d061d383a9026a32b279fc12303053ce679c8a9d0a222aca6c3cc6f0276337a683cd0702ca361a79ec515078a3cda79dcd8f02ca343a79cc5150a262bb279bcd6d0276334279ac17112011c2e302848b0c49123e302848f0c49162e2b085fd0cca06cc2c546ab8d561c2a799c6f90dcb1df43724f31805a00cc24a845e9e5f05c4796cba102762d92795c55103013ca669c813b192937ce1b58295061e157c2fe8665036637cc17385990e12162c38b876e9e4f07f4749477383fa1dca792cd8102ca3402791c2230bb93c86302848d0c493c7e30086209e3b0de478047298efa1ca278dc1330276326278cc29705713c467678f109e2f0ae43b1c7630efa1be278ac1f9067e3a4a789c02d006209fc0ff823c8dc71d843c986e29dfb09dc77e4f11852a0c3c1734f0f8ba61892786c35d0481397e72f862e9e17156c0c14f09839a3052783c605091a187a782c60704120ddc1394f0380ae016c1444f018c061a82702c02d006218842e9823c9be700c40198df31c0e15bc7024eff8c02164a77ec1f704993bee3be87628f171a24346825f07091ac63c586b100993b7e2428edf00993b860268ee103293be612d81c28d7b1e6435e4ee782423b9a3c0c79d0f0218ba77bc0cd01e53bd65948abd0a1e2bd2779c11901ed3bc624d806a9ddf0a5c14c89ac8e071e4c381491f86960d3448f4eed8d1a0d7a775c6550f071e4c3c1862e8deb1e7437a4e99870609aa2c4c66309a63a642c44ee982463b9e063806a9dcb03240354ee38e6a131a770c6d30d5d3b7e358878b0e5d3b76143806a90a3213c428806a9db704940354ed9845e0d7a76bc27f1dab181c1374ea9855a0aac7544eb18d1218347584ed38d1219a430486a085db199c1764ebb9d761a823a2c7930e891cae3ae872a9da3032c0354ecf8e0a1dae3be876a9d271a141b28e929d931a347644e9b8ac23a6a766c5d50c86142a176c0ef05d93b2e1eb85889d930cc431b86949d8f17a434a4ec583de0c92761c07f078a10ea760c48b08f53aae20c84549ca31a3472783371ca20aac1568eaa8d671acc0264e4f8d1a176c106820f1c9d3afe25584d48d571aac36f4ebd8bd6187a75dc63d06611dde3bb85c0884b17b4211842482db05c4077808f02d93ae610485dc8ea31e7c3a84eb786f20c7a75ac68d041e0cda27cc06300ce05ea27ac4f500ce13e2146c1f105110a2e14680610515109630285dc8843109421080228b1b15842c64eb388323a8a758c37b0d413abe1be86a09d5b159c2b581c28ee31aac3b885c09d0317b4740823b04fe070a3a9c79d0ea53aae214842700453aa620f841b00453a9e1aa85f704753a962b4856b00451c963be87249ca714747294ea38bf239fa750c4a90a1e140a377c5650cb217bc2bf46a98d521bba74fc39b05cd1da63c987689d3b07f412643218642170274dc3d70b193a663b5877d0e8d3a5e061828e9d2b17043ab877d0eed3a4e14c832a9d23049419246ed8efa1bb2359c77b0d650b6e01881e1030e069a168c2d10c6e0b6a747c0c703053a3602081e304b60702040c02d045e0202745c0d501a61922744c29f06613a1e3038089010217ac03a820b0bb905fe338817e9d0b154c31244d989b2137c3244e77805e0474035458f8b1e101473b4e83830e0692740c1e303c208ea1dbc473076e0f7a73fc68d0406177273ec4190bb939de0208e769cf707fc2fc8e79883a177273bc1c500420f8a73ac12102f139ce021840500d539c611782909cdf159c34486690c9139b611a879a9cd703040bc479b805a0202369c79b0da5399e0f08e669cd304840c04e678082061c0e24e658082078c0e3471b8f321c6a353c193069e1a9a731c6870bde196434a4e61881e01aa2dac5b50b7218bc1958e5f8f061e4c3874e5d81a203a2353c515078a194c03f855f0aea1d843538e5b8dc61c8c10f85bf0875128e3cf870a893b127403184a2843f179410f4e59853e0b622bec5650af9395e345841d0a15395634385f5083a1a6c31a850a9ca717d434c470d8f3a1c3210fc07f043d1dce14b832a86431e743b9431f8642019418f4e518a16191c19b4e4f8a1612cc25a802282ff159c30581bf0b2d05f60be805f02fd16ae02f8065052116a62d480690b55) (q (ReplayFast.packedGroup 6 0x5c43468dd70d9a18341bd82090f0e2f7434885dc8d9b2c4c5798fd313be1b341a58fde9baf196c1a9829f0d2a2cc62e5833695ab04a40b88fe10a9a14cc29a8aeb16162b547d982c106da03bc7f18ed31b0a2cc407e83d700ce0f946eb4fe396160b0433384a706f6262c0b686cd0e8a3e427f0c129164d3f7e37b8fdd8cae3f6e18782951fb3038c15d4fd782522d2c297854d0a6614d456a8b0b02e23f5c7698b3107ae3ecc160836d01de375c6c283e7003e03fa7ebc129169614bc299853515aa2c2c1bc837b0582262c0b686cd0e8a2bac1608fd18cce3f427e0c36d1f813f561bd82091d6218f419c4fd395b205b44c94fd1894e3e427e7c333066a18f42e986a09f9b0a941bc83329f3717847cd4fcb80be0a3a7e4c3771f8f082419c443b882a10ea265c0e309953f1615283369f87277c59f819312a93f0607786671f751e1e1bd87869f7f17dc1aa86949f7b04c45414fb3854a0de47d98fb49f770c3c14a82e89f730dbc7dbc1f7049d3ed633683790d413ece2e983389f630cec0c682bc9f5f0a943244fad80be03927d5c1930caa15ca7d4c2950f053e9e32d86948eff19b4306877e9f4b07fc11f4fa383fe09ba7d0c65d0c913e7e0ff85dc9f3b064c15c4f9b878a15d27ccc4170bfe119a7cbc7090c5d1cc635485c08de31bc439844af895e0cda7cac65d0af916ee2dd85029f2701c40114f9181de135627884d49f1f044c07b4f8d853e0cda7c5c1a10afd3e260d9824c9d9f3b3c1734f87853e0cca740c5ff1d013e162cc8592849f023c2ff824e914f229c26a4ebf81de3afa7c1c0ef0cce3afa7c0c11901f93dfe06084589efb17c40d24f7b8dfa18ba7bcc4190a7d3dde0f281c69eeb0184032817a8f0f183410487869ee704841914f71853e0b527b7c11501ed3db60d085f30b050cc610183309cdf0a7c3244a2f866e28ae1048386943701dc0504a1584063a22503c0730f351d4e1da83c885830b043a98a2294033bec2b847538a6a28da160ca37058214bc51146bd87620f7a160ca071436288c7b68a150a8e0b0451a87530cbe192c2558f6f0cb2283c3aa8a2b09e228bc4d587450d1e280426983d31ee2018c03386bd092239ba160c2c11469229e3a4877885831d4c7b68547142a288c50d88a7058228ac3cf8a011356283a737c1790ab926ae32684ab09e23aba3cfc51d1eb11af63048669080610442c842c18c123b4c3448a1b142a12ac2b3879f0bde398c3aa86930e72283c286851d0d7a193c27885dd098a131c1dd83bd01c639bc2c182c113553dc630486690b2e16440f385b29edf3d5c5074f6d944614cc51b4f6b83ce07027b4c5ef0cb21a4a3a9c753146d28be7298e6314023abc5154753945e229c51185330ea628527aec5ef1eb93abe1e28eae8f1307cc2d6476d83e616c23a9c6630ac214bc29a8a1b140e12ac2fd83d70e561e2433c859b146a134c51587430ea61e7a395c41709561db4395874908ce059426b4f6784de09c410381c49ecb134c7b1c7450ea93d8610483309ebf166c750c5e11d413abe2878eaf0eb927c63a9875c8d7b0cb409889f08d4b1af43524f5d8cb215f23cfc6590bde1e7c3494f598bea1a4a7abc5111d953d2e2fa851b0d253d1605f809e9e3b1ca43ab4ef989ba13f277bc1e903553b9e0f885ac9d9712a475dc4170a053abe26287390ea93a861e285709d0f02f404f4e8183ee1d82738c3b107c51a8e35186a48f3f147428c8a01141e286c3aec4150eb91e7601d8f5882db0db40b64799807a3d5a13ec27d1e951e4e2b28f448b1315842c4479180823a022dbc02d1d0d16d62db85b48f13198c76547878d123aea3c2c6891e391dfe3448eae8ee71a143b9477d806e3bda3bdc0411df11dde0f78ee68ebb1a0c7504741818639c22b8c55f0ae1065e0148196833300a40cc4195805206521e3c02b078d03d601b80f481e700dc07940f1806e03c2048c0350121024e01a8092836f00e40db41b9807206e20dac0390369066e014819a837700e40dd43d980760f621edc03b07b51b863ce86e08e6f1e7439b46b78f3e1ada38cc79f0e811bfe3cf86fe8e2f1dec38c46db8ef61b6a35dc77b0d751c2638b87088dfb1c5c37e46e78e2e1b9a367c7170d9d1b2e38b86ca8e931d743a4473d8eba1cf2393c75d0e4d1b263ae86c88ec31df43bb475b8f261e4237bc7930ded1ce63c987388e671e4c3b047138e261cca390c7130e411bc63ad86f08dbb1d6c36e46d58eb61b52351c7990d451b5e3cc86d68c5f1e2431747798f0e18ba3bac7850c5d1ade3bf862e8b831de42e046b58eea1702026c6b700991abe35a804c8d5b1abc02646a58d5a0132003c6a5000d0cae342832a8a071a0c28145738abe15ca2bac55f0ae91a9e2f286a69e9300f47a44ef3807e3bca780c6891e013bfe2b38efe8e1717ac3854f318bd63cc276bc1ff1dad3b1e3438ec68103030c0404ea784063a9a729c6871ca53a263468e88876f010c1db4e8383c23a0a2c7c1e70b1d070602081c0838701040e141c5808207120e4c04103910f8e02183e287cf010c1f343e180860f821efc04307bd0f9602183e48d431a2435041c78082071a0d2c03103490ce634683388a171a2c2854e558a36395234bc6870d2d021e0168086810700b404140e9805e03a2072c02f01c9027601e809c814300f405045978ace) (ReplayFast.packedGroup 6 0x42a609a8b72a00315942b59000a14f047c27f50a5822603440724bad8236060a159c2e313450ac61598bad05622e8a159c2b3056a2fea84cc44b01053fd618f8ff506453fce0ec81d317e5066e7f9819aa11f0fec1fb8c549dc306147705083826e04cc5d65081815a02d45bd507d889e0f3a831d06316e6051c5d650638292418a83bc011009e020a837c2cb20d50276038809ca0c705345b04c09981230740e78c14981307740e98c0882ef100c841417582ee05d431985f70a921a4a82fc13317c12e960998be4906f18743c4417786ae05dc41b8197174a3a465f4867917e12e961ab8177032e41d40998ba4975f018402f8324974b2edc33c8bba967b019c034832495e3156434949dd822a05e24c8cbaf0982312a47ec11b01d520e654c859b152d05de0bb883782ea18cc2fb87938a9a1a4a0bbc17717ae418411781b1826a2dc20bbc67b02ee0e9c5f8417782ee15942b385af03e241920bbc411074e20da0bac5650ace05d40bb81b102fa2f5c5f887930b5e104441bc67d17d11e4e0ba8177036205f45f881f120c5167e1f686ac8b3b0c4c4d441b182ee05d41ab85f70b3206c45eb90770f263cfc84641b18aca159c0d8859b062e276a0d8c31713b905de0ba83570b9a15942b385f720be41ac5e7819717e205dc59e856f168a2f8430f8407210905de0ba85f706ae417c0cb817717e1065e2b2856703e616bc033832482ef17342b290a10cf241f47488be882eb0d5c2eb85650ace15ac2fb8211214a41bc0ba8177106e41ac11e81ef1ff20c9403390851a9623f42cd859d0b3e42844ed883915e21ab413f80e30da6070c4c88ba3174a06c40cb506b8aca15ac83548fd82e2159c47e4837a0de05dc0ba90a502de0d5c2b3908f20ca3fbc115883713ba0c5c5b88147175520de2b285670ad608442cd859d0b3e42844ed8839106e1ab4142827f062e1b4c0e1899117ee065c0d88c0aa0e330d433f8c68a0df429484083570bee2e14838909903de3fe483750718bae15942b5823d20d641c2852d0810bee08bc85283a9183942962e685650ace1884851cb452143166c59f509f89461bca840c3570b9a17542b285670bee16a484085af00ce103c20583250c4a08bc22c909f02e2232a84fc3a71856309c2188b70a13b005c041509b8ade2f8284cc3a718712f1601d80371789425e0419095802e039a840c5650ace42042d450938c72190c2b3856909da424623583e0a11b4234847c6790cf630ba846cc390cfa31aa845c5650ad607b40d3508988de4012843c2870c4942162b285690799420e2b3856909ba0f8a788c66506d6162c0d98f10a1030184032828503e6060c8324445888a41fe20383caa0fb0a1483dc1f30c4141e61718bbca0ef015c02c8182a0eb04740755073a0e62e040a38bb8a0e7052c0a78b60a0e330e41d18c1ca0bf417c0908057030541be0a38bbaa0db031424f506b83d6069a834c6550ade0ae2833cbd7179e0ad45d05065a0c2418e5eb83a517a541861d383a9182d417e3c98e688f3b118c3ce479380c2031c0608792a0bb18cc3494f8b8cba3e2a82dc5c30b9609ba82cc5f30af91d3e1d883cc8e2f1c5c3a7505783ca071282ac1870345414e061879a9ed7165c7b58590a0a3160c0f6857ca09f030c06584589eff03247bf504d8bd6125c060845aa097186c30a85dca09307ac0d550478196187a7d3c5e90c530d4c7d346278c52170c31350458bd6125430f4e4f822a03e2323c6470a0a393c19c5043822e03f27d7c68d1f5d41060f48288a07f1d443ae4f19862e3c6281ec43708fa187a81dc5a10c02187a81cc679098940de3b08774a06b3ffc14a8f7aa06710dc818c7270ec940be0f681aaa05b102c1e8502b852a1ada814c40b0795409e344866d204b0a74324502383f20caa810c1870381407e06481809f1717cc7c5501d81923c2a80dc24b0369117e06c80d70c91115e03880b90f36020c80280990832183c806445388be172422b444388a6110c2ee42ab8556083419b4e7d823603920dbc587036d17c61e683c90be239f280cc2430131185e2e585db08b5184630b86110bb90bde20585eb05ed405e2f385ae8e4319742c146c38e421b0a80ac0692027019c1914fcb80ca3f2a808c40507c9403e2e185d108b540362fc8f9ea01701a414750098ce2182c0df8592889b17242ed823a887f17dc32d869a861310fc22685dc86030c2431e83008aef043406684d101e90bde2bb83ca831306240d342ef85ee0bbc32450078af60f326e0cdc9074a3702802c0710172026a801c6450c720c1a800c1e9034d3ffe14a830f05713ff60638e689ff7198432f8a169ff3047416383249a97009c01580291a95120e0e781ba88ff11fc02484829fef0fe46334ff5823a0b623c5c0bd04be1e2c3cc4ff38daa1aba7f8c2f301f93fae179811706453f963278651139939c61ff8e70832b06140ca422d845a06927e9cbbb056e301a7bbc25f017a0a2212dc2f104b63dda39fc4c702b61b2c39f4fbf84063fac7df46cd9fa63f9428c86cd16993fbe08f80ea9fdb080c19a4feb8c6e0cda7f4c07f02b53f261528fc89fcf0ab419b4fe58d9a2d727f1c0c101113f8608a80fc9fbf02ec04f4fd78dfe1bca7e9c1290d9a2ce256ac0b901111b367eb8ad50a32141c29d85390d9934160b28d048d9b3ecc160836d02fa))) (q (q (ReplayFast.packedGroup 6 0x42728c4ce8b01d1081e39e86fa8047082c10380229cbf1a1414c8f150cce397a818c31723111a8e81886a2a31b131439e8778a293179419e864f03260f1478c87630ae91a8e287843a85530aa401143c380fe45221dfc3c3077e1a8a211c60f084617728c4c2971fb145be00b80e484df0ffc13682f104dd32fe65f842f197945b603380650b65452670c915b1995403609788f89f0b198c3c146d5835a3e1235ac7330d69001e36a80069f17182433485928bf313c426345f3a2de45b48a443b38b92176c12041a183fe0ecc2fc81ff0aca3db40d0900c876715942f98f6d0766462a390c721231215fa1dacf6d1f163e841da918889ab197c26a449189220f328c5cf6d1f16462620583c8a30f106422d5185a30a22fc1b38886a30b0da41b789709cf317ac73c5183986e1bca8c0c0c305113ea63308fa8a2ff0ec42c0517d975e39d210ec07f0bca08728bdc06500be0a228bccd671996051c6e9517789e22c8a8bac5e3226145ce0f78288a2e3054c0aa8dd2a2df452425f84c31c6145b66ad84bd1ab945ae71484bf1c5545a6101829f06a20cda50ac3511429459e0ae8d98a2cb018402f8322935b0c4c4d64b5196a2166c5ab4d55921a22a40d9888688a3355409d8cb48883110422885dc9f8f0dec7e351638e020ba28b0cdcd026a330a8afcfcb22950ab615682a501d20c7c6ac515da186020a1d9c3b30bb9456e0618088a2b3170c8abc5d108a945560f78322a29f10241e65141869a0d2c4904d399a72453a87ec37721f9414682891410791454e1d983c8945f28bc1994481809a1c4c240515180c6019c0bc4d39827e04e469c514f9b8a04cc6aa499f933e257a8a6cd5f0276330a2d5c5ab2297031c0bc499f84ee267a61bcc3718661ada8a4ce3b1abe13047195147862e0c4c4d7514581c627a28a1c01b0135450682880690816068c2bf472b8e560dac1b688868e5722a41b7896a8b1b17ec1eb872b0b1944fe34184a90f0126b618b89aca27b0c8c16b50518b0641440d1513b8ed61632710ce211aaa130470e51398bda1892126c2e7049a44de3768704a26b0824744513381a203e2898c5ff04ee07dc898510f84ea189a751c41d1d450ee6018805b005e016419182d0804300841dc910ea263105c398c731049d44be2f48f010c621a5284fc33d0326408c84f8f18a25b0d2413b81f7043544ae0d98ecf0b36162a894c1ff0bda17720bfc17f2012449e20283de9d9317dc1018ec89de312647785023852e0d0c81144af8d1a12ba1e3c3f5078d1abe0e986ae9f23199c7c84f5580863d52125c1d30495445e2828e509d5f194c757510f8c12443a87dc107222d3b9601f8ee49f4315947d040f3820e03ca870c42721f542be0e690aea03b046c80e41b783a606da860c40909f540ee0f690e0a04311bc7a24ff18a9e43020cac1cd03293efe2f3903a8f0b0d547df422d83d208b23bec1171fe11dee080877c8ee7078c3bd474183de1d023a7c66d0f090ffe038877283c3078481040b987fe1d3a04ec0b90139449620490849edb19747b646bd87fe1af2741c0311d05443e3348f6a85470a8c8874f198ca23c62806d00d088208f27d2c27f1f49448e1d88590a24319c42cb4edb83de3b6a88fc40f0c3a07c42d9511d8f021c0417342cd823a03ac16690c6a23703140445119881a13ea883c33d220d438620590e0a22f134406780f4a22b00dc08386b09f2b068c7ca81a4a22701a403182890c0e0a42888c60f08f539860f88e60a21f0a84011510d80420692885c605083244262f585dca20f0a5c21f909f05753b9608a8ee48e2f0fcc25e842f078f1c5c1e351058cd63c02737c68d1cdd440e1109101817a1e6221bc413086d43fe20083e084e3046c0bc426984e2174c13450fd854a3d8206ac11b01ca035428550fb8966142a2c4c3d70b36162287cc51115e943de08b82f301ed439e04d80fd0a620602125c24b21cd089e11385dca1eb01940308178a1e70c2404150f1880601aa877c55302f543b6200846d07bd43ae2a6817ca133031484c50e988de02fc04d50e78b0e06ea872c55102f93d6e201812309ba3d6a871c46d01351b0e07a86c307b143862bd85aea1bf005c3cd47178e2e13ca86ec40b0799416620283e2834f068c82c81a6a1b7113c04150d9824a104427d50d781821e6a7d0c29d1f410ec61d883ff079143563bf860d1da6415c13550d38cda1a82868c45f01f1433e092832285f30be417f8648a19b01c405c80829ce707b473950cb8016004c03550c98012004403550c79d160392862c1f30b5d430e03980750bb943062068119217f138427b50078816401a82ac1e120a9421e2f690868ee702e43cd45b9805a0304035446988d211c42ee443f867a0d9c3b9426386ae10fa12cc3b5079d088612c82630bb903ce26880f2843308642dc8220a17b15340bd45798af20b6a85dc11909c203e2357c03907e2161c35786dd8dba06e285cc4e701b203e285bc47707bd06660e68185033142d60f981eb0afd39860658e60a16704cc09b8c7e82eb17dc31981750d2942a609b90a89fa73f4c6244bab807e010480142b7944e0d9453a42b185622fdc61082b7175542c60538b98a11f2e840868be881e3040406680f09fe7423c62e83f318cd3c267f98f09180d42be15b8194976f04440848bb6a15b02e4855c0710131) (ReplayFast.packedGroup 6 0x374239bc3dd057a193c46a8abd14e6255c34285e503f214e427a8b15094e13c46208e5f144a1dfc8c28901132a14ec13b8adb08261cc62ff8730896b12d439b4745822644ca2ddc2bd0c9e27048df89fc8a370d344ab43dd8a360af41ee85bb169e2d342f487450f0a25623a2c62913c614847b486a7168516ee1ee851b057a1d144f0894b0b7627542fb8ab68b770f744a5850f09521a0c4f087450a360c9c15e864f067614842dd8f690c061d3c2f491d9063e16747198c33078a276c8df8a2093ab12a4341864f1f9a398c4ea8a2313be2cfc7e189550cc2157c1a4903493ab398c2878683057a193c30185e923b240f44ed895306923eda4a5c9e10e8a0f7428d82bd13aa2c9c2f48aaf12960d5455bc5210d312abe2908f690d4e2c924f0c74507ba146c15e864f1dea147c5a58b2913c21d3c34184a9062e0c7c5128c331f522a363aa875c8e8b146c6eb83dd0a362ca48b48b4b0e9e289414f89570e8a3f1c4ca474584ee07dc480875d0eae1d543768745049e3f4456d853d162925e613b8fb88cef180433b43dd8a360af43278abf155e12a41ee833b15762af43a7835313fa0c7c2ce8521138219847ed82950a22460a1eec2bd155e12a43418abf0a36193c3c38fcd15762af44bc89fd0c0617a4731866106260dac34c86290d2a2adc28689c10c62157c46582951f5244fc88e912b0eaa1d0c0d68ab91d963f442cb8a8d07ba2a8a33bc5a1224615f228dc51b201515c62af87110e1e3bec3c186770ae1146e28d91db14e20af45208a632366193c81e8a6d0a423da28eec5990d01476e0938b08a07b17841e284150c0617a43ae87571df61c9481e8ea09f6f12a42ce831f0c9e307c7138fb70eba0f143aa8a211f52276a7dbc59d057a193c4e089fd156e0a548158661206a1bcc3c6856f1f6e0aea8ecd02d07a2101c30f503d8b3240f28e6c955238f09dc4c951a783de3dca595c34114e5235646a8a728a372ca48e38a7286571a14386832a80473b34011850a857b146c59584f5057a2c5c48189e309e20c5c75cc17d02e2038c8e6469b8916469c8c3451b9d72196c2fa8b2b057a47641a9869b0a3615028ecc2bd2143240c0938a749f5f159432c8fae91f705c447d4b2b965612b420e82bd169e146c2854e7b8d16181c73d4b2b857a2cac0948902a01729d40978b2a9f6f13043404eb9857a2d3a751c33d13c12d1e3038eb8968b181c89448d5867e255a3a8c4f11ab90af675184f5168e0af42ce831f11aa193c4ef8a231626198414a84a709e230c461687790e923f4447f473792de0dbc45b42bd8cda2d1c3a888d50c9e277c18b8ea31626129c278865f1696146c15e87430f1e1a042cc8f6921422d1426983d323750af646a8b471d462c4c2788b4b0bea129c4ef83170c9e1cdc37a8fb714e20cc44aa834901c60af4264818d1f860ef432c85829f6f1bd446a8b4713be193c19e90309d4714e43a84dc382e2370a617c06320152d1e3a888d513122d2a3a8c8d5185e2d1c2ddc64f13be2c9c538834b0d0612a42888fb314463f6c37987510b7640aa617c8d5168e2d2c53885f50c512d1e46a812f164d2c462af8e5e91ab235420e8b471f6e2c4430188d50a7213d44f08a73162a0c5c1a5874f09e20c7c6178e291d460d827dbcb1111aa14e427a898914e62c543a784f1144a0c4c4808f8581de05c40be8d8d9b1a410c6e54b1191aa10745888b478a36467c7a54b11824e24024c4c65b1e9523c632f83690d0a27844ca8adb062e0a5c7db81fd087e17fc04786e90f1e1c3c12986811f0a06b42cc8eff168d2356327898916222c248e788f10d0612a446a84f50b3a0c7c32788eb112a228c278834b1fb630b481586f291ab133c46a889511460d2c7ed85110de61d4476551d79fb6129c27886f3185a30c48154b11931217ac58889010c5222da588c989161304bc4784ad393a22c4484f89449433225447d909f10e126262f58989024e04a40be84f51652298c58481710e9e18a4278831f0b3a372a4c4c5eb0a7a4414093812902fa2ca45698a6302e21d3c1bd8a1913120c4c047862913aa0c7c0718d011a76475604f805f01d5474e18b9106a3a314e447551cf8c063ed445b51cd9b9641d46a2462b8c560ce27dbc70d0d0a0cf414b836906570cac3c044b586ce0da444244b392de3edc5254023896612d401185dca30f17ac245918691ab235429e88eaa397122c20c8458a393101c1e851c7826224028e2c0e31129470e1a6834b123944d61a99134a383459473451bf8cc20a547bd8fda86630a941bc8355066146f637387589ec30dec7b0502b8cc240aa8ddc6090b213e7e2fb81751f3d46e620483d0a36f19642f78582a36b00cc0188582a26b0dec89a459d862e1672757c4a91d5d46ce520850f14c546c68598c988bf3129c2fc44d5894e13528d7c3671111061e0c3823ca35b12542f58517083a116a8d5c1ad1dfd46a63038386a34f0ffc23d51a583ee09dc10e51a3a186021a1d8c3b10af910e623e84388923116c248845c8c57080c1b042a385461922195c5bd0c560caa8d0c339066a0a7c1b0519f8c6a142a8cec13b194510de1e28436a337038c3f05199831a08f28cbc0410086165a8cac5db0479464e0da86db8db61b027dbc2771f6d093e1b7824e9f0b15847c25191a28e0c7c6af88fd01d603a48b0918f80be)) (q (ReplayFast.packedGroup 6 0x7f61da859d0c9e3a8c5128eef1ff62c541b284a706561c0417480ef1201038634282a709ea0ed415683dd057a193c16e866d0efe14ec25a85790b760c5c19e82970e62129c278865f0b6a0cac37487430f1e1a042cc84071576264c41e88ff15b2441c0fe84130bfe023c12780e1206e134c12982790ac61aba203c1750bee14ec34586030c42187c143849f00ce2cf420380eb1c5217cc11185070bb91cc615489848b77049c44a4579876a193c5a58b151202129c27888f0854f0f74153853914e90a9e1da82ad07ba0af432782a70b3a28842fb81750b7627542bc89e28b771a2c0ff84230a722d3413f86070c4a1884207906d093e08f413e80bf0b420b6c13642a793aa19cc1ee84ad076a0ab415e864f14422d344f1884310820c5c1538579932e0aa60719106854f05d42fb868b03fe181c13f84231f3e188431284270852103c836849f054e08f405f86490af209b2153c2a705510ed615684b3055a0f7415e83b506a205f42948995144213d458a84f11c8a0e846f643b5857a26545958529076a16ec27a8a25162a0c4c2788e3b1c8a0b1c8b28e691aee04cc6f645bb94420f721dac2ad09662d3c15683b50967196c2fb83570d290ed615683dd0d160af433683b50a5243841e7817d0a522af45a08f350a2a0f0e1e28de2855b16ec4ac85bb078612cc2ce831f055a0cec327873109ea278c58b91d7144d1cc62dd83c309660ab41ac836106760f7434582bd0c9e292c5a689e3157e289c4ef8fdb0aca3da437c86e5234a265c2838b468b770f0c25982ad06760f7415e864f0b7624dc492891d0a2a3f6c07186fb0e7a14e42fc89448b770f0c259859d063e0ab419d83dd057a193c29c84f50e62129c2788c31185a16ec03f8cc122b63f8c70983a91b951cc65098aa313a201fc28a8fdb01c61bec8e886c902e2056a259c2ad07860d6425989550e9e2562259c73109660f0c156833b0c9e21c458b807f0a2a129c27889e31206038c0b8873e90e30af455f4731855a0f0c7d9835889670f7429c895907ba0ab41e1836106b214e433984ad1f5e0af44ef4439810e01d428543c3887213d43988a190e620ab42598353087213d415e864f078629d455f8a2710e22c5a1e1c2ad0966193c21c83530e6213d415e83c316262aec5388a2310e3129c278807f0626397c5be88d518590f0e32782bd087212cc32d82ad06a61cc443886910c0629b439882ad09660d4c21c84f5078627bc52d896f116d0f0e398843913fa01fc0be84f50c9e0f0c25384f116fa328472f8171114521c67b486930bd22c4c4aa8a7114462cfc2538b108e630ab425983530e6224b409388708e630ab4259835321420af41ee84b30cb60ab41a987310d2210e427a877f02fa232c03f88fb16260a2c8e388ff09e2370a47dc17d0cda0a7432d868b0c0614143248fa123b229b45bb8b65078a23ea465ca41024e232a398cf690d2617a45a68a710efe14ec25a8730896710e427a82ad057a0d7c5a7852916962af44ab8b150e9e01fc28a84f1144a335c18989e088730ab419d83dd057a288432d835314961a4c28684b3155e10e429c89588873292c29c8a75157e2d340fc8f150bca01fc38887250dca469410e8537132e09d456e86070c4a104c21c4aaf8a72289a259ca4b095a1a2c33984b31f4215a42e683cf0a72256455f8b4d168601fc1e28b7714db446c8ad8624949717a429c8b4c944314e45a749e191aa38ea475c66b0c91146e2f486928787049c475432185323f44253832b0e850ab619083c30a360ab44f091c2929707dc13b8f88855b292c4a5859d063e0c840be8dc714420ab40b891c49443252c190851b145d278631485e91699146e1e1894b06420f744f091c30a3613d450c834d13c1146e34584ad0cd6146a4f0c3dd12960af429c8a2102fa27f4525831f1ea2456c4f04a4b8786375c1904a2187ba252c29c84f5143324944a2831309e23e1443849fd89ea0af44fe8aa3119625be18984f11f09146e14f865b12de19221e1c51b07862d3a4cac51515790f0e15e832112ae14a44a589d509ea28647b08abd132a09dc28a83c294330a7c18f859d22d60ab24eac53907b9252e190894b069a3f344ac494b86423f344ac82bd06420a9475a8fcd010e252c4ea49e189ea01fc6648c9909e205c447549d589ea2afc58b807f09e233224a5c2bd07ba0c844a58fcd095a19cc7d789d513bf2afc5a186a713c5275615284b312df175c19b494b86423f345a748d5a2ca0222259c68b095a19cc2594737806200bc16c44b38cb64092190c2bd06422afc53a8b4f12b22d3473185e916861a548a4865b13c50c861ee82bd0e6e398c19084b3148227bc5388a6d0626180c2f483c50a721a548ec84f514b6196c278831f1c6112ce73183dd057a193c34284b312aa288c55d8b3f0bca0a6478a83c50ae2129c29c8b128967398c1ee85e9225e14e434a836309ea196c1a0831f0b3a2b4c2788e2886431cdc73183dd057a1dfc25a853b11aa29044968a7114da473c4b784b31496104c2f286030bd2157c1e281f70bfe1ba429c91d9064213d452d84f118b123561ee853b1cc60af4398834111a91cc6342895515762cfc47f899315b217940fc84130abe09dc39848d587ba14ec731868b0c0617a429c86990d2a13d428386330cb605f42ee8ad31432286c2788d1f02be) (ReplayFast.packedGroup 6 0x2bba2b9c5eb12b115c637790550b25128e3468b4688470d348d24407828e45c21d8c68b1cf10eb63298f9a86e317ac8e543458ca63a82195c5e31f550c861aa8ec885d310443b642bd867a3c643b18572857716642cd859116b5087e03085b2843b178c7d581931e2d081e84f8afc8343081c2ca400781c206842978006834303841a0821d000e0c8433082990d0a0c9c16e821f0a2a0aec18981a113d60d7418f80e3183e0af4173c52b164506861908007043a087c15d82e916aa0d9418983410cc20a6432e81a113423c9c388870f0ed61c0c1738423035a0ec45ad41a1864e0c84003821d043e0aec1748b550cba179c18983410d160b7430381a112c20d7c536807f197242d41918f73023a46c20d0c60704fe0682174c321000e087410f82bb0a2a0d0432783c50bc2101c7938f151d2626844b085bf0c0e17b413f86210c4a166423e90331d410aee28a82dd0bd214647b490e10d260f3c32d812d078a27940719190843f0c8409388d0843b001c190866105321a145ae8ac90a2a038428c8f6916a61a6c253852b164104b616e8313063e38ca003c0e1025a001c097853305d104b6070812f000e14cc09684a7043d04b61a0864f0cc20a64342812d05761bcc25186b70b7a3a4a096c0070a6604bc10f821d025a224a10ec3410c9e198414c832a825b1a1414c8661000e087432d851b0a1a04bc1a083450d36180c2f48321096629b4278864f05ba04b4479831300fe397c5b78b7d216a433a1a2c3210c9e198414c88c906570c4c1b280ef0655087e09388e8843b04bc478412d90de12cc449412b8a660382003c371025e2cec1908ab50ae225440fc83450bd2145441a864f0cc20a6418983651e2a1c4438786e5043a1bdc381812b025a087c59782bb05ce06340c280070cb227641d687208ae30d142f48321156a193c108890305761be43798efb09463c9c4c7860704fe188431285991d422cbc7b4854b01c10d161a2834712050dc60978b3885d32c3418988f7112a0dc4253866105320ba438387491f21101e1908acb0bc20f141b2831316ba193c33082990d0a1c4438785711df61c0c2538ea1080e0b9c59185990b162d6a34dc64f0abe1a6c1e285e10ebd0c8609389b3130a26a4301812f06420c44327866111ee0aec29c86fd11da1e5c27886810b32411407049b39352261419082af064e180c4cb80e09353038409789850a5e23c24cbc5eb092a394c28e862506b23da4117896e932b19a48dd4985930a264e0938914930b0384097851d0f3e18d40938e5711f125be24a845b08a6403c20d90dd20891de6254864f0abe44fc3bc86b70f1e1cf4379868120d213124abc495208a189c303917a864303844b7812f12ae14cc29789cf11260d04190496f825e255c4f5889b13b2395419d832113a614ac070495792ae03824acc4950c49255e48e89570c9e198414c8533025e14bc47b8b0d112a0dc41898341094e0caa4abc91d0c9e24541b8812f167614ac59184a701de198414c831306820cae195916286430dc432786610641255628a8511137d251628a89c2926f196c7ac492d8a222cea250c067094124960c581c8923b196c3cf45ef8bde46d2357c5a10b01128602f84a0889b17b45a281ff1e2609fc7a386210c4a1abc226490392a212cc4ec48fb803e0392100c20103810666302847a800f00a4003819891e3049c47a45bb8d0e16ea46ac5eb092a104420488cba2ae41121d8c6010761225647b80ef161915ce32685e10ae521c60708af2908707fc303827f04d520f6303826c8eeb17a4790475f8eea19e450044d38c0a134a3a1c0b70d590aee327829905751cfe65c81351b8d1cc60ff826c8dc717242e886208d5f07b4778469b8abe0f148c64113822603ea307c5b513e21d0a2fcc20305110ed620c83b48b77183c7cf42bb8622038c1a282ba84f3180413c85a10cde3a3477f42b78c9e0ada2dac66109e23afa2cac64f0bf10ec62f385a10761162e33791aa8af31e3434045638c623c021d8c3b10b2913d62f486590ced134e2458ebc896b117c07f443da2761d1a211c6610366162c33d82e684d309a40f38f6684f3179c13c44078c9e3d7a0e3c1e7038d0f76371821a876b1814245869b0172115210ec07f078a178c77d87250dca3a8421e821d0b3211f488742bd8c9e129c27886b71dc50ade1e290391d410ab632d8696854f17a434c427d89461d7a13cc5a10c41093e2f6823c83fb17b411f40e1855a03843c283b503fa167418f83dd057a288427a8b1509e214a44ca8e3a83fb0ab4070817f8f0a2d3c3a78b4a81c303841538a5b09e20ed44d9831709ea3ae445b40e1854e13d41da82ad07ba0af432780e1169e2d3458b89e30bee05d425384f10cbe0c5c19e82970552265c13f860702fe188415b859906561e3c340417f962e1a2c0ff842304fe181c2ee8add0c4a1884213840f02fe127c1ef8b49175e0f5c71a40e18d0a0a9c27a83b5055a0f7415e864f01c20c7c2ce81fd049e0cf414b8279094e13c432f8c2d0d6e1bcc818427982ea17dc3458b130e62180c0ff842304fe44a43108625084e103c24f83df20da09f411e86690b420b6c2cb424f855a17dc1da859d063e1a1427a82bd0c9e27044d489d10cc20a6425384f1185a0d043c086b71c5214543c787351c761314340868f077a0f142cc857d13b5)))) (q (q (ReplayFast.packedGroup 6 0x196c5ae849515962c1c28a84650cb62c1c24a8acb0bc21234570847d086e1c8c39c8733056e196c58384a9094e0b9a35bc65b0d6e0d344b046b78bda187a164c4650b3616641e2842d0cb62d745ad86270c02187c2f6896122b601fc66382c90cf632f215dc59b16ba2d6c30082ba8b6b16d432d8aca8b6b16d432d8a9d148e03842978ab30262233a2dac65b15962a7430486b70d922acc379853315563ed429a88cf14062a3c2da8f631d951bce32d80e115391b2632d8a9d01c214bc56546b78cb62b2c54e86b70cb63ce235bc52f01c1063e03f818e837f06fc42146a38eba3abc3ab86791df60d1234dc5e31d01198627884a70b1118be061828c8c33181c13f85728aff1534285457d80fe33422bac5970b5d13368bd80fc899316bc313443d887a135a263c685053203bc33388a6837b165c2c88f6b037a16ca262c6190bb912ee2f584a28973145c72b44658cba196c57d80e10cba196c5aa865b0cba2424297812916590efe516800714f50ed657c859b15fd0eb653f8a6f075a3da453b8a5314fa17a4349865b150214bc301853314ca29744d5899714850eb6537851914ca04a445d431583c6062c12a81c085371ca42334293839a3b82036c06d012109e6115905483f7034c4e641a1810e02248ad8fe3002e017c0738d388323030c148412d992e055469d40d38342034c070812d0a322764094889a831f0d141e286a2825b0684069818f128a270c13c8f6913ca40b41e2812c831f034c0d089e90bd2038413c85990526081c4dc835512421f8c3ef833b0c9e0b7418f83130cc214743cf84951ed218d44f2902f12de0ed42af85e300fa0ffc4e283ad13b21a0c2548511082e37e471c8d1b0322063c055846508c63b2c71b87570eaa1d6405c87610eb61e0c365812d03f60c5414d83be875b147472b42bd81de366213cc1a101a60a4c10389b906aa0cec16e831f062627a42f482bd0a1a2514288869304f2276215ec0e112420af471e851d138601fc662911b22b6189a15ec5e901c224843278679075a19642bf857d1ed21e7c0c683bd0a32270c15e89d90e7212a426243ad924227942cd89e70c02187c822911b1386476403f83c519790af603f85e51cb5068614a80d30526193c16e831f0626081c33080e103420eb425c8f6906763f6437982bd0952144461b42bd8676131c10e84bb06aa0af453044c7965e14ac58d44bb929214ac4a844b9852a0cec286851d0a32038c7ec86f30df61b2425c8a6b156a0d544a8807f02b605c447c44b98d0612a425c86b711fa03ac0748bd500be005c09a808316dd0eb614980d301c20a5419d864f0626166433c83ad0a1a147428c80e31fb21bec39e84c7099a12a41de8ab51eba0f1459743ad8b32081c14980d301c20b747b483ad06aa2a1453d80e30b362a043009045099229221d6c0d31ed2166407082dd075a256c4af859b01c625743009045099224e21d6c0d31ed219e414981a101c20a5419d83130cc20eb45908b530a562ce434185110ef10eb60698f690b32068407082950c9e0b7418f83130cc20eb458d80e309762b04264c515232112ee2958957165e03ac25c43ad8b32038414a80d305260cec32782dd063e0c4c10386610b36064c2f18fff0df21bf477d86e5075a15d489684bb158a266c3039044897717a434986311ed2166432786011dfe4114741862f097637e20d0c4f1052a193c189866103421a043c786f50e21068614a82930676193c18984c901c606847ec44c981c20a54069829305ba0c7c18982070cc214342cc84a709e20cec32780e31fb2144428a86fb0dfa1cf426483bd0c5e17d42de8b39092a232a317cf690b3229245648ac106aa17a42af859b0ade1a4c3178ac517f218c482a8efe8b7b1e7c13cc41d233d034e149833b0c9e0c4c1b080d309e2129c4f5829501c63f6437d873d0b2a1324286892d0a2a0ef45a78b5d159617b424a841d08a9034e4f580d305ce2d3a069c29505260d741b082030c9e0b7418f83130cc21a0c254871109721bcc07480d32056007419c855f0ac22d545ad8b5d04f22c8a25cc4a90d06038c3888ba91ef50b9e1738b3a857b14ac535429385260b7418f8313040e2a1c4f5834b01c6356407480d3145d0a4e10384b9137216f421682dd063e0c4c34d82930f0a2484381834d05791a6e25c85bd040e26e416e831f0626198434d834d0f0a248234dc42d128a38ac61180e10a32398c4ec89e509521a6a388c34b1fb112e614a85bd085a193c16e831f0626398c1a580e31846307c7ec8d590de63fbc47e80eb01d240ac7148dc700ce017c00b84b9026a0f440418cbc8b7b0b7418f87110b7a270c72980e08b7b193c189834b052a038c7158c231ab2307c7ec8fef11fa03ac07486f31c52371c02f8017205604d425c85bd21b6389a388c50d01c21a6472985e915911c1e1a982ac8e073ad40434653802e017c07345bd997204dc64b43158cc20c543408111021a056a2c5c4ab1d7510ee289843a857b01fc65c4207800e2bdc0038365064e2c1c2de89cd057a0d644a08e63040d0af60038b070b16001c5838175160a17a42de89cd1fca0b7418f868706260d941938f6915fa04bc57782bd0702260c716813f220d0af630381ff04fe2d1473d86250c4210a454f849b0b32020c8cc82bc8b7b001c32d8b050bd21a4c2c5c519025e) (q (ReplayFast.packedGroup 6 0x21dc25783848ec309bc2e685c50fee07b43b0419f84de17342b285c50ad61dbc0cf865d0c41067e3b7826f0b9a1714310819f0ede227e2e685c50ec1138e2b2856b006207a476e81a487c7159c2b484e307c521de18286450c6640043b7874505a9210e5f9856f181d1f7e85282d6850b18e4322827f050a08bc75687df060520d613787f78b9a171431047ef8b362c023b9c5650ace1d2a182c6390c8a159c2b583050ee6400a3f1d09b179d1f7e2eb85c5047a09fc1c247978bae171411e827f050a3ab23cacb55032625823c7cbe50752306a3c6c1e71d5916b62b2856700c601842d642c98ace15a4164478398720e9460e47798c72191412f825d06051dbe2b2856b04561d9e0f481a484df1d9c4f4826f150a17143148b5c8ecf0abc3b3906b0aca2d4c2b38b590b52166c5ae8c0702ea1db60c9895e84df09bc3b3c7670aca2d4c2b38b590b8a18cc2cd908d18722d7434983a717e2155c5a647678ace15942d4426f8ece15945a9856716b21db43b7826e85730a5c32a81f90326086c79982b88edf1d040f7856516a6159c5ac85a91ff2166c5dd8b5d170a05d414880c7028e2fc2137c3270aca2d4c2b38b590ede16a42cd856516a609bc83589e9180e064c4af817506b909be60e85cd0bae0b146038b5d02ea257c4cf821304de2e123b7c7670aca2d4c2b38b590edb166c2d48c488ecf0cfc4af817516b91d96230809e8ec7451458247618c4a1d7e20786608e972d6c2cd8b548e9327ac0718b068e7b172c2e986208e67038457b4727818e45ca374c40d1de213fa370c6e10dd118ae31583328e47038440c431d858e0c7238cc605008600f420c8ec085770aec028805509fd0aee15d87190fed0aee15d85110fe513be3048669232d0aee028805505761fbc29884fa85771e942a785490e461544021803d09de1c9c0ae82ba8e3314ac38c472782c6379c2318dea8e47010c01e803f1b5a36bc2318cfc8e33014402a84fa8e1b00c4739457d878a15f2384c083011217b486146fd81a23e3a354c04321e10a662ff829906ca199c0d984290ece1dbc38686a90e123c9c74f8e9c8df73cec85c850a8de738fc66781531ad1094e176913704a51b9e7218d6709823912355c43f0d5644b236ac1f70b83170437384228d9f038c6b64467882e162c78e84668b6b10041f144298cc616d2151c12b0d16175421482a28cc3159c2b285ae8cbb07b40d2465ba1860202325ccbb026a37222dac5fb1d35162603f8193194d15e67f380e889ab090c04780a11a0111961a08a8685d704ac018802f05ad0956095805b006200bc02c913c82db22cc003889e825705b4330812b01c109466b284c31c8105b633080e102da095432d82ea82db094433082550cb603840b6852f0e9e29a2128c66101c2095432d825085d714bc59b42518a5e049c47b412b84aa05b43bf86310a6a198409584a709e2119432d82eb0c063c043a783630d4613542638579025e15cc13a83ad117e25c404782510eae3d5a128c5ff0dda1ca41288f99035a0f4c89045798cb616d456144d588ca198412a865b025614d40b682eb0e9e235c0988a4c85d7244456f84a709e2131c1758b56898f17ec2c442eb8c123ed47de416d84aa18c429a86610256196c2638eb105d60b044888adf133a03bc26a874b0d9e05b2175c65b04aa18c4758872b0a6a1984232855f0c0614bc2bc86830d460bac504896b115245a48ba892685d71a0c12a86310c063ac429a86610256197c27884650cb6192c18982eb11ae233c4438417208a166434087950cba45a443b42eb84aa18c4301812b0cbe198427884650cb6192c0778f830e961c64384878d05d61a040d685990b3641142c98ac28af3196c39586610256129c32f84f1099e1194325863111ee2b5c4c68a1d112a3f442ff83130e961c642c487090f1a2ccc17586d50d01131e12a86610256129c27884650abe196c32587110c0614bc2bc88f714d2131c50e45798e221a8c2bc89f3026222a22bcc65f09e2001c18988bf148e3e0c82287190b3215e2095c65b02562c7c32d866102561bf412a84650abe18c4780836311da038429a852f15a22c3434186f322ea251a379c6610cb604ac37991690df504ae12a812b0cc11bf6379866104aa196c318812b0df91c8645a800711411bee37d8a168e2328d40038a828dfb261c50b8eb10df7001c52f429380720a4a379c2550de60de433080e10cb61bf437d852f16191bf629982548df7297c09888ec8de7095433080e10c6214cc780865b163d1b261b791308d37180c75e466184aa196c330852f15e9198632d8aed0252239212ac2550cb62c1a164c40507c1095632d825515c2198459d852d0591198632d82b68cbb157c34d42558cb609542bacb3b056f04a448a42558cb62d3c32d8b5d08c2119432e86330c620adc2f5847d0a2e14ac05c896f04aa26842ff86610c02165c1d890450ae6079c112918084ab197423e80b90c6618c430383b1208a15cc205828104aa15d215bc65b056e2a1c32d89928d6f17b47d242b7856e119432d8acb068a1d9439384130bc21454761916912c119865708b5b0cc22c8a23ec5eb092a10de20e851708a90b9e11290528593196c5a742bb9a1e154469542b78cb62c1c070865b08ca2d742cd8b5b0c0216645839045159618c415b865d057602e435b82c8856f) (ReplayFast.packedGroup 6 0x9b40e2806100ca05e423fcbbd02ca2e2a13dc1fb13262a1a0d7c567032a15ac2eb85cd0c5206bc13681c500ca01840bc830f033e41845eb41af84f606bc2cc87f7106909ee0cf85d50c86159c487830f025205c459a8bd70afe05f20d7c2af03f61b441fe86290fde0d841338b4f055e067c18782110bae171460b8c391816422c0d7823d219a4014216848908c230ac05b847f0de209ea3f7c2af03f61b442eb864506720d723b6c127201918a61fe89a103f70c4c36881fb033e30941a987ee83f707ec0ba80d3128107ee2b28175033e15ac0d4831317ee0ff40fd8917184a18a43b688a711961fda453c5650ad605d40d4819f032a17342eb88411242229c1ff826c9243067c465c25f1726067c2b2890b02e205945eb88cb177d1db62b28175033e15ac0d4876d17ed245e4cc8193122d227e0a38b689083159c2b581e703891b46368819f062630823f7c19507051b4636886d702ea450236bc34b13d51b4632285d707fa0cdc0ca85670c66067c1698e670b9a0d044b98a8702ea08fc74c46a9a0f22f421fec19504860ff41c0819f06263092314c30f03262fda1fec1950486175c32283870671067e0cf9085032a405218ec31d17c50fee31483fd07f6318a314cff718d511162b2856908890c765e8858717e10ac61fb83fd18ad067e3f781950562067c08e831c856318a436b85cd0b8a0ac21dfc5670ad6415a0cfc7ef033e18a436b81950b9a15942e285670ad618cc30f8621202a07bc065876f038a249c34983bf024a155442888431692161c49088410d510efe0ca86d70c5217142e68621063e249c7d387ef0ede067c2b286d1077e227c33c8c56924f159c0cf85650e952486629856f17fd227e2b78c0309822e8a431cb7716fe13045b047ef833e15942e285670c661a543a546d18aca159c3f78afc833f1b5c62e8629032a17342e286330c4240540f7831f033e05d434a8fa7058e3dcc5dd8bf10da231ac2608a57040e2842368c1ef0dae049436881471709067e314889f10c6067a44fc6d70b8a18a42e6862103de065430f901518ba159c2b48c6b169e0c8c783811d022e0f845dd8bcd2126318426084d115d1067e36b85c50b9a18840f78125033d20de1639074906b15945a985670b362d62314c1950b8a0c7c5ae8629146e2a140038b048f2f1f8c5f8476d96a61db44f4479587522f823c9c5650ace103c41b4727822e432c87b46d78ace15940f98195202616ba13ec32b04fa408a368c0c304df43243cd421588220b2a0cac1950b8a18cc39986930a961b5c13781950e661b442e286330f3e08540ba80890d2a173430f81f10596015402e87270ee63fe485283048ee704d449347278c72190c322863f0c662d941d3839916e22dd47fc8f7705e63d4a36bc1950e66171431987928da317342e2863306ce2bc431243678b9a1714310862506b7419419fc1f30ebd0b2e0f88660847f15942b58766842b018c2b3856500c216bc13785cd0b8a411c03185670aca01842d78834833f17342e286d70c3d065611f8863032a067c3b9826f0b9a15942e2856b0c42187c0f7822d0dae0c6c08e89eb042a3f4a11fc195033e09bc32285650ace15ac31981f3032e16bc031840508220b2c116833f047e0b6219fc5d70c8a3fe419b86390c8642942328bc109da310c61e84d116450b2e0f9889e856307bc3104215818608bc10a835a847f08bc10bd1731f920d7a10acfc922e506562b58565033e08541588319032a0694162826f0d6e1dcc2b38a8713420d9c11f903b042d08fe1c28c50842f0854543856b0aca067c1588319032a069413782c50d6e26841b385c50bae08fc18d886309c60b2c20886d0832b067c10a82b106321dcc2ea85650b8a159c0ca87271ff2085c2d7875f081611644b08a8715960cfc5b98c3b086230fa10bcb85180e312410b89608e4f065410a82b10c8a18cc16c821506bd1b5e4308ef1169d06560cf821505620c6413785d70aca17142b38241047a0b1c13f81950b5e102c2088a8713420d9c368c385189e2644583419584de175c2e2823d04fe0854158819f0f2e0844157877305ba301c60a8f09032a061436886d7036a1c9c1798c5106de0d9c46047278c7219141c2830a8563067c2eb85c520d63c341ad8794842b240c10a42859e261f0210acfc9033e1dcc13785650ace0a14108821500c643142e685c517e21c9c0648622842b08448b9821506c20b1473a821396ca2f4c1098bce842b39d45b28bd9042a2f4a142c19f0bae1714142833b069625844f58241047e0b2c3ef8ba102a62d92142c19f050a1f7c15848b5834a0b1411f47df8242452a158c26f0b9a1714742817c850b067c3b98bf117b225841a88196833f22d4832819f060a0a14319864505a6397415889ea850b0c1445a819f0fbe08bc14283511cba2484797889a924f04ec5d04921a0ce240e0b88914850b09bc3ef819f050923ce0f18eac8fbf0c140cf86450c661f7c1b047958aca25844f58a87067e1e545fd48b5916a0c14465c115229522ee1368384916b09bc31c85cd0c8a171431280c9116a277418348b58b9a15942e285670c4a188420781e70b5d229e60b8bf704262dc243bc5cd0b8a18923b0c40f0c41067e13785cd0b8a067c800908b0c41067e0188bab04de18e432285650ad618cc0cf876103d2069413f8ead0606))) (q (q (ReplayFast.packedGroup 6 0x12e09f8c5a800b001460c87951cea03045bb817d02aa012a036c0c11ce9001600286f08097153462d4005812602545ca81ef000a1b4c0258c0f011a00e403680270aca15ac11680c317fa0734066822f0512090c0378e7517c204240af86b10d720242066c13d187502563ef8be1012a09ec0a48c3a812b1f7c5f08093828e2dda046cc550aca15ac05b80ab016230645ca8b7704f608b41b28c3b17fa0844857404b80da31540f28ead009602dc0558c1904ba2e52036c3e90219012e02583bf05ea2f0c08082f118960ff401386b30d82096c0da404b83ca3ab412183bf05e2312c17a8bc30aca15ac02586c10d76023460c825d172a05ac036809316ee1184231822d18a62ff416481d918b902361df82f1189615940ea8bfd05b60b141c68c3a800b1afc002804b877e0bd417882dd1786312c0b380f0800b009c6078039009602545e18101047e06143568005036e3152002c005181e02545e18101047e009c01c81850d5a028c06681630486028c35f871d081a10042078c5718a6317407984d10b0e02341ed87651729001660780951786040411f80270072061435680a3009606dc0028c54836f02dc05a8c19234e2f82002c095030a2f0c60786d90e3a058c2068401081e315c6298c5d09a206dc2c3800507b1058e60780951786040411f802700721afc0c286ad019a18e4322863f0ace18cc0dc8c5721263d5462980f302c63064059870c8373303c04a8bc3020208fc01380390d7e061435681250372133c125c54f09ed06e6092877b02c630640598f0b17c106162b3856907d2043419f8c5d07e24244629410d8aca159c1254095812a061460c4095822e012c6078039004e17342eb85670ad209d40e7810d04da03dc00b83230372018c04a80bb017e0f845f08c5518a604242cf41b98096045c0dc8c4b0bae173413a810d04da03dc00b8323181e073c01c802707aa2f8408482b10d590f5608b804b0bae173413a810d04da03dc00b90e68647028c05b809b08de3152086c10d014602bc05486d116ed043660781cf021a0c8a158c3e9056231740f987268647303c01c80270aca159c19186ad07d20f8a191c117021205e45f0410d981e045c0258027064631741588485021a315c27080fc8647015c030806304ea16b443b8ee50f29092e8628ff2837306140dac397183106160f781170646012e60783d505e6312c16e86d90aca159c0c2804b021204345f08c571eb642ec6298017036a317420890c4836b092c2c38b95037602ec80c418585e6312c16e86d9004e15942b583f9047e138c62e82b1090a06d40c28bfd20d607ac0d282c5142a30ec0dc8b950152029424141b98ace15a419483ad0b0e314c23b84e907cd06d680d81b9036a2e542c38243013e11dc62944e387f20bcc6258117007e0b7401c86d903e6138c5fe8185203606d45ca8243048a026460c800900e243245bb83e90d521ab2271c1f30aca15ac018806b0ebe0fa462a86ad016202dc241cb77045a306211fc047039a073c0e98bfd183231743b78793047d0fe608b803f0aca159c03183f9039a073c0e98bfd18323174271878887f3028c03180390aca159c35683e38562431462e43d585ba303c01c86d90d7e009c31c86450c7e159c3198bc30202033407880f5099e058c60c81cf0aee0fe403180a307c63d543568b9518a6091c1ea84828aef040406680f5099e18e4322863f0ace18cc03381251eaa315c2bb8c5287c718e4322863f0ace18cc03180a3017e3d541f186ac87f30fe40ae8be087f306042a8855318ae31541fc874282c7058c5ca80bd02ba1c3673a8be082c7058c378c7df17c1096e0f785670ad6071412d8ead05ea097416e8c4b17862e540b580f0890b00e40e986ac87fb00e401b8c0f05ea2f0a11fc0dd18761cb41d08be102423b14063812118aa19142b285670c660b642d483fd047e1c3413f8c53090a11842318e8717291b468558b948d5302c40528c55172a00f473046298236452a1f1cc5507da314a158c3e905620fc41f18c5289131914319876f05aa40021b1c3630596104423fc67d18ad0ff61f482cb1fe50d96038905286c719ec62e427b80e202020fdc3a317c106be05380b31721065623f815d02be2e220c7c18f06c6175c0ca86450672067e1b68365118106560ca8a39031e0d8c2e685d7032a07ec10981af12da09cc2b28a2d033e19143198175125208fc1fe8bf703260e644d78bd705ae0ffc08d827b16e10ff61ca818e84f701fc747879f140907ee0c78363033e06542e685d70b8a06bc4b6826b1082188441a8782835f06540c7836f1155063e0fd8195035e063c51341fb832a06bc51c418f8b8a18cc34981fb0b3206542b281af145a05d449485e30a321e7c50f8a05031e28420fdc195035e159c5198565145a067c2cd908d18720e9c513855717e106be0fd81af033e15942b3874b062630e20d7c1fb07fa26840d782cb00ce065410986d10ede067c322863304f6451c1d382d722961bf4354427b835e0b2c20281fb16ba18740cf85d5184a30ac614825f172644442318ae08427159c2b581e3038906be0fd81af13d618a4368827b06a225840cf81950b9a175c32285650ace15ac319891502e2084c16b8e67034a09b4030806507fe05e47964213859e1bf424483ff042609c605d8270891317342eb85670ad6) (ReplayFast.packedGroup 6 0x2ac05b8b8b17a602441ff827b17a205d45ec8337077e2f7418582e5065227ca023c1950aca2422022c02d0ad615a40c2400380e205cc00180af00762f4c0518bad015e04ec5d3400382ee029c0c0804b02e601c401d80a3000a0ef42b28567035e060c00182dd042639a45de8be917e20c745f184d116321f8c83787728007060c0b98071014a00ec0518003012239a45c54003830605dc0d780a70302012c0b9803b008a012402380a3000a06e47348be917a20c745f183af09a20f64361871f00061b720dcc18302e600ec0518e691779060e0bb80a7035e42320c0c6390c8606e42764177814e05cc03880af014a02c401d80a3000a19143198be5178e2e6460d8c630122304c7348c2b060a0b8c0c0811b176a122416b84c118020ad44d140a782ee01c4058803b17ca05cc0534177814605cc79f8176814f048c0534177881a01c405780a50076028c00283bd0aca159c5c58bd3007a0c340d78091063a05dc76d80310f2e21120bbcbf10cf62f5a0b9c07102e6153c058803b0aa22f920b9c1730a66063a0b9c071007605cc0bb82b306ca060c2a98bbc86cb154c5f442b3800a0ef42ea85c50a9611720c1c0af014a00ec0228049000a15942b3855317162f4c5f181af01220ebc268831d07b22a9c58c871b078a1d34279417782e601c4058803b000a0ef42ea85c508b22f945e38c5f18c613442a68c63000a319421a84bd152505ce03880a50162159c2b4804b07ce11dc5cc407196c601c45bc818300762d9400283bd0baa17140bb854d0aa62dfc22e8b8116f610bc25e8173118906e62009092830701c45bc85670ad206e4025818307cd06e60388b7902ee00ec5b285670ad213e41f09093030711dc5bd80ab16bd05ce051816702ca2dd45af830d08ee2dec04f80b704be2db2038c071000a0ebc5b1803b16ca01141de817316be060c5bd80b716da02445b582b3037215342a88b8110c62dfc21784d1078d0ace5b08b63000a0ef432286330242048c2448b71060a218c5b482d7056a0aca0dcc03b014e2d920c1c03b16ca154c0be417380762d9405180ab01522dec5b68553030606bc5c2812102460fe2038cb6300762d9403884d116fe154401d8b650236029e051818080e300141d7807116f600ec5b2811b008a028c00280a717021c5c7958b7e814f046c85e407180762d9408d80a321dd00ee03880ad0076029c5af809116d642040d78b85061a2de42c385d70c8a159c0b98b73066e0eb419481b882e701c4056803b014e2d7c0488b6b210206bc5c2830d16f2161c00285650ace1dbc5b4856f02e624120dccb75016b097c8104071807602d40518365071a09ec0388c3f03720e3c62643bf80e206e21b2c0a721120d945cd803b035e19e45cf4365814e42240e58b97000a00ec0d78b9f0ad615941168b8d0ade00b40518567081a3fc45c48365171e161c4238edb060a2e4c1718a2886cb01041098edb0609072e23581ca861b11b40e5c5670ad243fa0dcc25f013106be20782f4807702cc0d783bf016a422460d4005800a449400285650ad2437400281b90aca15a483e803a836f15942b58c09045a3c2201dc1b7061a00ec23f81d907fa072c0ee836520c61dbc44f8ba286cb175c2b285c50ad62fd445a906a861b00ec1fe8005037206dc2b2856920fa0fc483781d9026a2da201dc005037206dc2b28569007641f405cc13516fd00ee00285650ad20d9400281b9088a06dc24181b9000a11141fd83fd017206dc2278135007606dc088830d07d201343898484889f113c0024485800a11142438b7a87d3009c014802507d22d8201dc03b05922f12241c0a3071a420403890da88ff11fc1f8c3f1170911fe00281b9089f15942b4907c87fb00140dc85650ad20fc41fe907d17090ff600281b907e215942b483cf089e0fe65bf867f16e102e605c800487e304d40db43e996d241bc5b843e382662ee21edc139026e31121eac07107fe09fc04c4109807e04220dcc1b7037204e40da41b9837200121dfc0b3015a2db2081c11102062f2201dc03b007230421c6c0b521610d9621683ce86c707cc73b43238aa603ca17ac5650ace187477342c985ea0efa0bdc53302f5096e060825a856318942d440b98aca02e20dac1b518d109d62a9901e84b7154479f423f951e144c56b41fb823639aa0f2c5cd0aca17142b385a9059618920e6cba117da05545b241b7800a06dc8a89084836f001489281b6837315942b490dc836f0014842840b1d2106d633c8c6c81e3019c072408d8a1e23da002c0f118b600145d881b5002e050c0a28b77187620dc040808c836b03c40028bb118b639f409c8be081e303c40da854d17c106d6078854908fe309c0028bb1074220dc61d4185807a3e4a0b5c44b0a51043608f840d09f903c60028bb10b9a17140788c5d021a19e430f8c5702c7103485340f18b9a00145d885650b8a159c2d4816318ae19f461390c503e6103c3128ffd1ff203c20b1c5670aca10441658661218a3dd4832410d8aca159c851410981a23a92080d16f0f3503ce08d901e81e330ec1d08be0819b171431988370d290256225911a8127171482e404b8ace15a42da4005800a309c0498c1903f605f42a6804a812700141b18c268123078c12e8eac811b30641d28c2680df09b41bf4005800a04ec5bb4005a0be00140628e690ab2)) (q (ReplayFast.packedGroup 6 0x3614a831103790026053800d10160024007812b005e00c472c83510f7e01fc07d87cb04ee028c02c8057005a1ebc0bc81711929003e05387fd001e081c40f400f8d0a029c41f80a710b6029c006880b001e1efc2f2886101f61f2c1b2852f0a6a20c43d786c91021003e004829d05d6029c430866d0146003c019805b00ba3db442d86030bda14cc7808e051e420bc42d783df2241028e0538861001206e441f80a306a21ff4297817a837303ec781400d814e218442d8603001a15cc41f400d814e2184004885b00ba016c00680a30cc2180c07d8f0304460d441d887fd02f704bc418400d814e218442d8603208a20fa004c009014e216a005c5db08b1002605387db014e218402d8059064a029c07d800b001a00c401987cb001221342f383290b02160c0e188570b3218c431b8f1103720c1c0bd80f88013029c18b805b00b20c9407d87cb00121ff421f870f052e1a14147821310550a3e053865f04f6129c40f4213814e05ee299883e8013029c07d87cb04261efc2f6860300b2015c004800d00b601743a781c10fd637cc42b85670cd23dac73f8473076e2044299817b0f5e3cd426a421381f600c4108827703263c0c6fa40a7814e1c8a0dec6551f3906160d98428814f029c02c8057005e002c007805b00ba0614428852f037a0d6c29988071036209c25b84fb09e2084c03f830d09661f5c19280e3062e3572109c0a71036016c02c805700ba2144017802d0066218c64380e30fae04ac7d3902705e906f60c280a7109106160c280fb0f9203ec3e6852f0f8e19341ad87c3071a1f120c2c0fb00b2015c017805b00ba06f41478f0306b612cc1928185101a200c3e8831d0a660c5c27d87511009061607d81bd1e0612cc0ba805700b60a3c2f4802d00620aa4109818510461fc43018355076639fa0c2c4b30c9a0e340c2421384260f140c2821300b200bc019805d05690aa607d81bd1e0612cc3268059005e00cc02e812f04260f1415482b58a5e14cc3ea84fb104a038c2788d6a85531f848cd91d28427208c2978816837b1934053803100b601741c78277037a0aa42f48693077e04ac2d786010c4a0ad441187b90a5e3a9c40b812f04250ad61c78277037a193415485e90d2604ac34c835b014e0d141aa87b70a2a0ad21a2c64d071e09dc15485e900ba029c02d83bf0b5e18043128059037a1a4c095832506b6084c1dc83448427016440082130a6644621dcc02f005a00cc79e831c868b19341d2802f0066356c88383c50fa10aa601887bd09663a9c3ec87fb103a0c5c15441bd806214641dc8005037a20bc3de812f1d4e1fea0dec5190a3a157c05386870012003c02d805d0bd21dd421583bf0b3216bc0de8601101a208c40a88330bba17841a285ff08261a0c0fa86b4877f188470286030f810ee628e83be837b029c07d800d001e017429a86090cd214cc2a583df037a17a4312438f871e14741dc83bf877e17a41e3860307b3152c31243c7901a0f1441143bf903a0f1440443b9805e00b40198cb10276354a1c7c0a700b200bc016803300b60e3c2f4835b0d2604ac19283b91962354c0aa8e1c87730ee418b87d1078a1f4a1dcc02f005a353c6568e15086a0c721c7c00f00b601742d9885d071e166c4298995075f14d429983de871f00bc0168cb71aae0554711438d8a1e40f20b9c5e302e50d962af8561109a0ca442b435b8a3a3cc218ec31d10050cf62198e1a86570cb42ee421380b60164192802f00661f3c10987f08653179c01880330d5d0c7607187d0861b1efc05387ba85eb206c3f480070ff10ad60168033056a1ed42be87d6856b00bc01982b505730f1436742b5805e00b43dd807f01c63222159c3c5032637f2142c5e70b0509ee2af8eea84ab351409d8ca08147028c1dc41839a0a36120bbd19d1a8d03ee07d81770256208c4308733014e247442e884f101a17a435186930a3220ca0bbc183067605dc07d88010fc20c5c43080a710ba213c142909f072e0ae20c1c0fb02ee060c05188010fc20cf43f0882300b200bc02d8325062e466c6ac421b98fe04d469e4213862e17ca07dc17701f61fc440c87a70a5e04c440b40fb8efe016402e80e10a6613ec07d80070f4214bc09887e681f7016400580fb005e00b43f287f50f4613c40778d3302763242103c7eb000e1ff20dcc7e9014e1faa0bbcfd502ee43f40c2835310c10616411805900b61f84192919b062e016402b802f0f6605e40b88d3a82ef208c3f6817701a5060e3f68823000e20020bbc7ed04aa081c14f880082e7157c3b886df043502ae195834307b9029e32c85ee814704ac14e873680970da44b940499fde04ac8634047844a281a001c047000600ec0be8bbc800700ec0238bbd000600141de85d50b8a154c5e380ab171243342a68454808f011c0258553009101c687c8b288097011c001804b000a0ef42ea86430b8a11547f190cd02ea142c79c8c6501562e72025c0470a9a01260be8047800600ec00283bd0aca17142b586330092012c0228b8b01522f4c11681af0f2e011c0ba911b08961a4a025c0490076000c0518005077a005c3cd909902ea2fb4053804b081a01c43cb82f506b5012e0028be9030212f40258ae709a22f8a053c03b002e42645f680a30f3608d4052c14517b101c62b2854f1681012601d8003014618e42eb864517ca) (ReplayFast.packedGroup 6 0x1c16140828300d51bc62f083a507523c92374c5c90ba2189236ec3ff03711b6603b83608d53453c8ac42219e9208821ccc25704c2177216dc3a90731077e0ef8d0902ca36220efc15f02ba33e20ecc32d0711073e0ec81df039e0b6c6fa444988921aa2256c4ad1cad19fe0b7867e8b1b198c2c646d386963f72358c0c10d6113de0ed84f6877f159c1df41a383d6068a175c63b05d51136303844c80471a2c01146d1827204d45c0404b86de012a367c35707fd1b266b8813b19a516ee1238ca88867401485690cd07fe10642dd4375997e10cc21a8e2e84d7170c2e5826a821f0dd408746c39f8a0e1a360c6c10d86051409b8d468d8704f4360c6c11a7a04e46b346c1827e04cc6e946bf826e04e46234117822e328a1c9c42f0866327465e8393199905de0bb867f028604fc63b46bb99d604ec63a46b9824e04a453446b5a12a0262359cdf11bca10d465246b1a13a39f2357c8f70a222392281c5031be10e861af835d046a01da1cfc39f07411ab62898a1c8d530ff43cc43a187423d42352c4c31a91114e09a813318f90dd6219842f1939070e0e2877f0385094e1ba82528837114c2fa8f6908b6106c1e64697883a3de22c1c5831e5119fe09c8176840304ec09f813d1995078610081e1047912be257815f02ba33ea33bcd1302ca364a1d0c3a1073a36f2326cd1502ca36522f7c25f1d0d16d62f785b4844b167c1128dd28c8f04d409c8cda8c3b3bd40bb46099a0e057c0ae8cf68bdf17bc09f8d428be308bc8ad408d91ca023446745ef827216d22f0c5e102be057467745e199fe05946bf45bf837204fc27944af9b1605946854177895e05da2dacd75026637aa236cba5176906e623681b91e7516c68d0835e87330e641d38e108b5b35d409d8cd48b4737640b38d8a8017172c005459f826e04e409a8cca8b0f0d344984583826604d463d42d18b8a175422a42a1851e0a84168411381a2044a113c28f05a21914113457d80d215f22c0c06300be13ea2bec06509f515de1188f22895f04cc09a8c88893f0d2c6e3421b895e127c10d450f868222fa203c133026a322a120c77316ca04d40998b60844b050465141599b1e059c6ed40a5814a2fb20abc2cf047905462e285d70481053611282330bb905260a4850f02ae31dc0ac8d468293101c0a6814902a23222203d1790296053c63f415782ae101c651450f9932101c69e4503826635ea27ccd4902763292201c1ff143501e603c80a08653067c4554237865211ea113c237044d069e2e491948313069c0c484f885cb100c77c42e185c20b946db42df85be35f227cc56b0c9113de0eb81df1bed10862108db283c701040f1806a89e713cc0af815d19b913ce696816519bd05ee0bd853e89d307a40f78076873f0e7c7a8410b820a042a271c56b0b8a19147ca807689af09141248ce089ab17142ea845883a7050465041cf89aa074c0ee81cf1c0d074e26a8dff03a6385a26ac1d103be076c70044cb9b7607446e642f589ce0bd225bc1e3038112be10d814d2165129668181651b05127e09e814118ed086e78d821a8307060c0b4816102ce33b20c1c18302be057467a425383660f5c12944898c1a1a82242c4ab1eca162a176c65709950a6e1aa8e5284a7023c2ff82ed04a61c142df829a890702ec85b8477228511fe021840506c511ce6ed81331ad111b6076815d1e75043e6ef8435193d042e085810f1a5911ae09788bc889f1db44604445827604d469f443b88762c2445b443b824e04a4531442b825221d2213c193113110866ee856f1ba910062818415025222b21fec2651e9a1772150c2a103490fe64ad83f9129a14bc4a943fb8142027c00c806103810fe609488728547109c15143f186da0a5434184ab01de1e043808fba801f0a5c00743ef8d2e1a6431b8b3087d301fc07185151911068e16281a2840307fc100422b818e08ac82043e78bd2180c30f43dfa18643ca1eec03721f60fbc35243d5882a144c28143c783d20ad21dfc6870c0217a42ee43b9810e022400b8fac876f334c655858719b50ece2f2843a82132164084882d0a5e20ea084c1290f55002600481088763002437442a380120a8a011c00900450e460048ef0871f0024323438d8012445a1b2c009095d0d6e0048ee8868b00243bb434380123aa219ec0091ca10ca6004842080d70024035431d863a0ca470f84311c390ca621a833c863b32d4659842f19610c464bb827712690c3630191a8860f1a2447542f58c8618ec320863509690bbe004840d1da10a4e014829285d7190401742d9817e438a16bc12b1ee10b560958e6e85a704ac81342b582560b4a154c12b05b10a3e09582d484fb17ac4b742798d061b2210ed0850be1084e2f38676840f0b3c13c41f986fa18347d141bf8956135c7cc87290e8d06f669581651b6106e60af8cfc82f7170c2e4847a822f10c46f140fb89a61c2c24585eb083218142b48567000a41641de847b06e2413c1ea40ab84fe0ffa053c4d30e1607c424585eb0c0a10648c3845501860ef40028eb309460a22051c47908ea177203bc12b05ad01762708f8080b7038446e4059822e42e417780f701fa13ac22f40579d0e11e488040498b463c7a019cf4d013e026c252849f00ee181c884403180c601842d8402f823e0122016c37d037d003e32a834303f202ac10e839104f9))))) (q (q (q (ReplayFast.packedGroup 6 0xd843fb868d0fde2d3a02bc7f700ae059c0be81b104823974480817503021ff20d8c31f091e065e0d88bd6830317342e28fc90302187c31080cb22e60c120c0c78d032d059e02b817d048239740ca87f702ce2d2c366809282cf19142eb833902ce06041bd91d508de1c5c03180670d69060672e85cd0b8a0e1c12f86251fde11bc0c0854482cf19142eb83390b9a17147e4874f23aa2d3c23781750e2e18940348f7680af1fdc02b87f902fa059c400831f091e192c5a68fd50f81059e0be87f900ae1fdc3b88b4d1f9a0c7c24781668ee31fdc02b87f90ff605f4400831f091e1b545a58771169920063fb80570ffb3ecc5a647fb82fa2d341bc831f091e114a3fcc0570fee2d347d986cd0ff11dc634787708ff30c7c0be859d0da901e62ee80a300f1015e02b805a8f83228c1b588848ee31a3434e9188891f0c5c189888a80af123c3fb87331faa1a343b885e900ad1dc63fb87330e9e0c7c0be87710bda0d842ce81668ee3123c3fb87331faa1a3402bc77123aa015c23781c901451dc62478e5d0fee1ccc3a7831f02fa16740ae473f8a0e148a247c7f70e661d3c18f817d0b3a114a04cc0a100ae123c04c41678f821cfa0b0c16702c236020afc1290ee10576792815f02ba33c23e4c67d0f91054e8318b6517b2054c5d045638ac6146a0e6d0730399011e02381c88fef016c070812714a11f8e3f1816102ce360a3facdc905c636e23f8cb4b0fdf17b4301915d018a421a3f6c69d0fd7060c02d47e98372182421784ae8fcf038457a47e5a33e1a4a3f1cdcf02ba36823f0c44b09391f6e3dd87c78f8e37b23ecc627202e18923ebcd1d02ca36823eac13f028631fa3e9c6250c4e1f4630085ae8f9f018403290968387070c13947cd917a1ece09788f483a71ecc09b81d28f97372c09a8cc08f9319ec66c81351bdd0dc61b884191ce211ea3e2c6030c0a150a05cc0b917d11ef633e87bb8272050c65047af80e20f8a33ccba702662f4a27bc7c509ed099613280a283c319e40f0461d8a4a18723d5c3590d811e8e2ce81468c831ebc3d5463b8f7a05143d144f99ac204fc71f44078406281a12ac7bb04a9078620384f8838318d4320863b0c864622024c049038107262e58f0e830f17b40c381e1009301240e447c7826a335a3e2c141027a31f2055c0ab0139061e0c581868f8704fc6a0461781d603a402f90de87bf03141ef43438c2e116c1a183388f8304dc0a08c968f5f04f43d74197832e400a30dc5d50c351efe11482390bb91e5e3cb8cca8f7b38ac09e8d5e8f4f35ec72684c11c9516ee18b87a68b3f45340a1813f18f90896112859f028a16ea014c13f1a7d009e01380291a6d1eee0998135190d1ece3d98dd084c3030c130915c8f7309dc4a747b79b9e04cc6b042df85be36023dad0a917b11ece09a8cc88f5f04dc69d434186960d02388c71116051eae6ac81331b8d1e9e18989a28f4738ac09f8d588f430c4c4d240478186011c22147978276359a3cac0f302363a3c312479388a60e542224665888a0e5c2c14341868226da126c66504991e26255876a8f0704ec6bb424d8bfa093230ed0cd0c391dd63ba89508f0304cc675477b810e022488d85f114da006c00c806300c2189c30090510b5d194e043865301111dde3bb8139026a32d23bbcdc50286325236ad16102721b520a3c147027204cc6af41479b9a04fc69d412d825a357c6e68147198504b6096814b029e31f236ac143192d17962f286d48b8317942b081f70bfa17023bac07f15691dc618b8313134d09360d9836b052a0c3c12645fb892a17ac22d408b8d0617ec045476b87aa46f421144678cb2398c7d8828483eb0a7403b408b87ae15842558ebb08ce1dd43ab808b03ea1dac3b882728ee70dac2fe87728853199c0d9836b1d9e10a23bac4171d2a162a3b9c4230dc2252a3b8c1ad08511d1e14483a50b05114e22987468ecb02243cd8309088611042f5807508a917e610485f88993132431242e5823e0b923afcdeb026a33521f1c3e317d91d468418bd88e9b181c13f9138888b111464d813319011d2e2c18f41074a1d1e69d813b192d1d0e8b08737874a3d0a396c3d7090913de65c813b1ab1073e27b81cf1bf6075470b415782ae16c230dc68b0b92174420e915c896b15dc30d83990511077609583b70969073e0ee81ce89ab00141de84d48e530dbc1b4836d12c91c6e107807a871f0e3c28545a38e36168a2d3c5a71a4a05946d345a782d2059c67e45a58b4e169403547279e9a186c30a91028e47012c194471f853a0a3a38ec47922050b6616c801b21d91c6e0b0815d1b491b9e0af815d19e5094612886e68b77050c64c4587957a145457a425184a212f425f8d628613031488d8a0706110c060f18300843f018c10f43b7825640920b6c16d11b1042601283b70211008e303802289af0da44fa4497916222e41e288ac89270d042c3448b892e124c03544258d16109223dc605091611ec385424997de04d45c1424786121892122c24709ae09141248c7089af16ec63942478276135c6a6824719c9132630083f709911c5e2e685c503ca187a019c0bf006509a6301913882b3181c1348620816705640ae81611b4d02be1f683f31c8d02b60568dc5015e328a056c0b3015a32d21fbc411081a189a1f5c00507ee0fac630447ba20611ea386c32f0c91) (q (ReplayFast.packedGroup 6 0x2d2c12086cf032a23fa07cc033012a2d2c0ba8b4d0c72173407c828b0d42097c0ee40f9a0ca00ca04ac0330c7217342e28047025605640bd82c701f205d428d8f010482025438b83ef06fa405207cc04702f60b1c0ac80330bae03e40f78241045e030c1af828906f616c207cc17b006617342e280f90c41062e2eb85c5047a0b3c120417b82b200cc31c85cd0b8a3c04086818b0c3e07c40bd81751eee07760ca805a82f700cc2e685c50c3e1c5c03181f102b205ec0ee822f06be08167ea828883bb00141de85d50b8a1164294418b808e00cc322810d0ede01dc0d78163211905ee019817b045e0ffc182417b800a0ef42e285d508ba3b343688ef517d905660c78032821b0d9c01940f9867e189204cc4630d9100ce0be803280f3416c0ac40718c061f6202bcfbf0fb100ce02b80330d0e3bb2019c04700e202643998033126e17d44c4807910e2180c88282f70f16189203cc53f086621c2019c04700e20264399812b00f21a44290853b0a0e00cc4388603080502660238071013226241a9843a8133011c03883530e66015c04c853901f2091c04385f10112005c02f87cd021a139c16980f6821b178437891650efe473207cc733013219ac0238539021a0b1c017852101f21b52086c52102ed026602380710e66015c04c82c705860ee4852810d0a42011c09585050fda1922086c04702561a4c36a85c901f20bac08682e50a1605ea07cd0a50f7a06e402d409980e21ccc02b8047025601e43488099048e021c04491a3002e017c34f80f9030623fa04cc0470256015c399809900b21e4c023812b00b2114c34e81dd21a20bd4032805f0efe1d1a04cc7eb00e2011c0958079013201c4023812b0e6601e40c5869d0d22192415f85210a0e0e643a5418b808e04ac03c835306fe0b4c04cc5050a4101e628d887080e31ccc02b804702560d7c14f8fc70132429403c85390a7a19ac183823700e2431c02f809f0372240203cc733008e015c1af829f1f8e08140c58b4b0c0617ac2198a1b00f1062e02b820506be1ccc023818b053e3f1c29282370a760b5450d869d0671062e4808057040a0ffc04c90a50e66011c1af829f1f8e08c42d880b30316286a118c057040a0ffc0238099058e1b543998b4b0c060d7c14f8fc7065a1a7403c802f0b9208c412287c884631b543de8736840b0264852873300ae0d7c10286970655081604c8733214a011c163805706be24040c1815d0d3a0b54017823703720ee43de4099808e015c1af873301320d5c29c852300e205dc36e890081331ccc02b835f1f66011c14f812b040a1a5c04c844900b203f407f807700be005c22f8e6d04610266023829f1f8e2d2c30185eb0bba083c04c444986be0cae4808b4b0306180c2f5832a840b1ccc02b835f1f66011c095820500b203f407f805f08be0224118c69d0f250816399805706be011c14f8fc712022d2c1188ad50c3a05dc29d8a1b040908c602381830d3a0b542df85050a4900ce7a2823100661c9c303876083331ba40cc443388ea18142378403a20618921abc4eb09ce0b5217bc0bf0891091630984c4846311bc24e42058c0601e42f58528834f006c2f385eb05ee41fc313410d89b204320c5c5db0b9614ec237845b1de9061e09a8caa8303172c0c5804882271e0c66b4057808e0d5c089822f047208a402b8b4b0d1206043f74113822608c402b8689008e0d5c5a586030e7e15da089c17d0462015c344804706ae04ac0c382c3059e069c11b82d3060e1924089869d16961a2430185ed168a177410280990306240211bc5050a45061e0238357169608c402b804706a20d5c48085230b0617b4301862104d21a2402385050a0e14ec1698611168a100c0c3837f048a11141b68968846305f402383571696015c11b8231044605dc344860304fe15dc02382c30d120d441ab812b214a240403c81830d3a1924284843a846f05f40238177058e06c63bb83a50da9015e0238357169d011e02386450bae1fdc19b87f7036205f402381750c7217342e2863300ae1a4c04a82371f6a3ac418f83ef051641921f7c3e70c5e189211bc057008e06c40ba85c50c661a4c04a84330b9a15ac5a6862514da187c38b80811e9601542028017046e150a0d8c36100ae011c3fb822f169e05f431c8eb1215a06c472e8305832a24020d8c057008e05f40b38b4b02d717342e2816b0c49059e76687ae808f015c0b381b10fee011c3c286170a89011e0d8816700ae1fdc182868d07de02545a685e90d2a18dc38183370ba6011a182c7f70f0a059a0d8c16700ae1fdc1aa86170362059c3fb835500ae1a347d98247060a1fdc366805a860b0c7c0be87a2848f17a430184ad234506c60b387f706aa015c34681b1169a1a3c1238f4b060a150a123c68f0d221dea0d8c1670fee0d5402b868d169a17a43498635048e0c140d84247a34610e43e2416780ae091c30b81670fee2d3c2a2cfcd063e05f42ce8640848f2d3c0b3824700ae1fdc3468fed04061a7c22187f0848f15140b387f700ae2d3c0be86c11f9e1a7c5a582470186101c2bc42478bd61a34123862504060c222a2c7f700ae1a340b38b4f02fa1b043f8865282cf059c02b8361047208bc3fb82030d1a2d3c0c08b4a895b180c2f583090cb61892182c5eb0c0a196c38541b18a8612b42a241818c06091a0b3cb4b00ae) (ReplayFast.packedGroup 6 0xae08383dc800b198c21e4003800605f40194003805600cc0018005077a0132015c0030126000c0c88033000600141de802b18da011401d804d8aa60b42022c551006500ee001803b170201140018141188a20dc8384045800631a401980051772130402684310aa6319201dc0330d62011401d402b800600141de80ab014a0b4401540ab8ace15942d480330ab6104438b402b8ace15942d48003000a31a41fa80451702029463284310162121c39780030ace15942d480451702001463483f5006600ac0558e7d11fa03445e58141222a311441b82cf186a075c60240ab800618cc2b385650b52146c0728032814b154c0194045800600cc3588bb9027a000c01985cd0b8a31142f88e84806701143f38003012600ca022c003012500ce019854f014a17342e2861f0156000c00283bd05a20114633842f158d02960528032815700cc00180a518da17342b285c50ace187c5a840a58b9a15942e28567042a0ac2026c5650ace20e2022c5650ace2d4201dc5670aca16a4001800518d231b45dc84c1036d00ce0198003014900ce001855d0c7217340c785330a5e14d4350803b106e00cc24a8f3918d219f461a403b8006157401d84951e720f8a01dc0030baa15942e285670ad216a401d8491200a01143be908c808b159c2b285a90006065435781b48077000c0e640338aca159c02640038066000c0234033819a011401980031ffa02ac32280f3051d00ce0228003015619142b2856b008e00cc15a822d01f100ce05585c50c661a5402280b720de033406580ab000602e405b811d20de00ec06681cb07d6000c0b180ab008a054422580330a4a2d7429d87e0819b02ac2e286330d2a000c01d85cd0b8a187c5a540b78006011405580b6817307bc32286331fea45cc3bf8b4e816f19142b2856b008e054c11682a88077011400182cb00ce3a3c2b38565008a02ac165806700c606bc10a85a90006043401d810101f100ee118804701f219142b2856b045a0ad4019c5650ad608b413f88f30422175c32283370b8a18cc34a8ec522aa0abc0198b4f0c72173435090ad05e600ea022c0db019a02dc02280030b9a15942e285670f2a16a2022c0030b9a171402280b881b7171431980ab0d29033600185cd0b8a02e63108b4a816f02ac2e286330d2a000c00283bd0baa19142948047021a0a3c7bf8e688157000c00440458ace15941b385a88007152c2a4854d0006011405580cd017219f40cb40ab80060904022c5190a3a05ac2e285cd02ea456c044806100c6198431180b703ba0ffc11880050056159c2b480db08da19e40bd8035008a0b246048edf0f3a11841f08be302662eca022c5c50c661a540ba808907fe065402f8061000a159419283530f66125a001c54d000500ee0ca850e8007011407c8189214a000a019c11117b200ec0b340038312011432285650ad600cc1168003056a42340f2806701d5000e0228189006617342e2811d0006187c0f78e97042e4552001c045031200cc061811d20ea0abc2b28103046218e432185670b5211fc27680c30aca15ac11680030bae191419b8567047603ec08080ab046d08ee2b2856b045a000c2eb8645066e159c866915b046f065410887910a1e059a019c5d70c8a0cdc2e685c50c4a036c837823b07fe06542b385650b5221d44838033046d085e3bf8b5c836f15942b383b483130434022c04509aa08f20acc1ef1ff10116022883701b608bc061810100ce019438b829081b717342b285c50ace1894026c5a92119011611e85cd0c8a01143b7822f0186013482287410db101360f2806702b2085c8aa4045885a07741188005077a17342b285c50ace18942d4908d0312011416481b7009a00e442588431829013605b80050056013438984870f1d0116321864501b601140ca8910847b149c297818e846f00145fd856f1891062600283bd0c72190c31f85650c6607ac1628188816f00ec5f280b717a504465ec81111885059e5fd82931819040e0818166846300141f983f518c507765db908e839b0f8c0c8cecd1e7102961ed80a4831707b415a417b971604cc5c3416b877205d4293416797d2041c5de41598c8a15942b5865d0db104363a89083027a2e8207cd0a90f6a05045b240e58baa190c2bf8f39170204ec5dc40b58c0e2d148d140958026014407240918d7e2fbc0a28bda80f70a7c34e833280df011c09580091d8e1f9a034c0e106262832019c347117d00260be80330c721734023809500122d345a5817506a601ec36786a1214a191403484e9032101a62b285670b5217342eb806905e60b240374069800a0ef4271908d00d2019485f407b8066025485282408013025401985cd0bae191402380b502ea04343b780090d9e030c85284e900ee0a247f582c904e500261a981750c7217542eb864504820b1c004807b012202f437e877906060a24810838503e20f9a05ac0950066175c322804702b21dbc05a822f010216c400b90f7214a01da05ac03302b2025400283bd0baa175c2e280f9048200240b580b508b2149403d85b102ce17ba05ac07b016a16c20b5c0090baa175c143827f0a46059c04f807a82cf14dc3a24159812a00cc0b3816b02b1059e04a80330b9a17542e28047031609041af80090e361bf43128fc920410566852816681f342940e64095808e03e41638033012a))) (q (q (ReplayFast.packedGroup 6 0x3e5c7e040d38e9a06d47a68ed681731ee44c5405981e20b2c05c85190a3a016451f81271191016607882cb0d0e147402c80b901a617a407d85330a32143408088db11d21c8427880dd0cda1dfc0e982550e76220c34781cb0dca12cc211886e8203049c16580590172146406986870a3a17a407d80f1020214cc52c817109e2074c12a8ca1106e01fc3e5892b062e12cc4d841018a320442078c2cb0a3a02e4080812901e1040616586870a3a016405c80d30bd203ec09785330a1a040409488b301ba40fc39a4101825222c207dc603057e29b2069c2d10a32034c47a40e58e42236a069c12705a2146453340b98596016428e85191f663f5407d853301721e146eb80d311b6232443788931142220c2118f330da5034e3c285e90c0629b46eb850d01a603944df89fb02b62a82072c7851bae034c0b880e50202248c4a1815b8da63f5c7e040e582e2246c4d38963139e09dc03f80ef191a133464a40d392762a544e38a0b12fa2b8c2118fc10dfe1b7a05cc2cb00b214743c285331faa3ecc6eb850d0252056c05c80d3111e039446387550b1614d446140d38952058c06983d482c71dac43d415b91022314436878911b103ee28c8fb30a3a1e146eb80fb15d6056c464886f1126228436986f90dca3f54211888282b7146428e87851bae03ec5758fb30a1a253c0b889d71562040607187851bae0b547f486c70d8a1b9437b84230da63f544b340fb8a3a375c09488e3017203ec46640e581c61ce429980e481f722647ea8fb30eba034e3ab87550dca1bdc21186d310f902e63c28dd710d62a3443286f70da63ecc4334059859602e4069851900b203ce3b68a6a80b31474286812900b212cc097810109522234079875501f503ce32b80e30e721bdc17683bd092e0c5c233405980b203c609788ac80b304bc08084a901e601643ab80fa80b317a4095869510d21a1c39286e500b2108c1de849710fe46dc0788607059e068c119816281e721a444686a71172195c071834f00fe12a41ea87570eaa1d6439286e50dee1b2c02c8fe9077a03ca069c2cb01a602e2079d1b708ce06341d1821881a7146428e850d0f0a3e9c0ad88f911ce234444d88790d061054353890b0cb2034c45580f30b82243c338821282b705c40948ab515de27644a8877505aa038c0ad86c70d8a1b9437b84230da6263c7e48a1e81730b2c05c851901f22ce2172c12911a10b561a5834d12350b4e09488e685a304a423542cd82520402165c54b0099099645f88e5000e22a2086c1290219000e00182648593000c219424580060912162c00307bd0b0e0018370857f000c3f742b180061efa149c0030ec90a4600184b4850f000c17c428580061c72130c0030e4d097e001847a829b000c0a6424780060c22120c003084908f600183b68477000c1cc423780064342119c003234508c600183fc845b000c22040a38006028a110c0030975085e0018306842b000c175402f800600ba0fec0030e110796001865a83c3000c88141dd800611320e6c0031d65072e0019188836f000c25141b580062d120d7c0030599069e001910a833b000c16a41978006430a0cac00308d10646001904a831f000c22f41898006115a0c0c00305a505ee001844282eb000c3cc416b80063a2a0b3c0030b6d055e00184d882a3000c73f410780061772068c0030c9101360688107009a145c35c88f68267236c088c127149d034608380d1009a145c47b8aed0a662c340b884f1166e1d3c50e889506263632083c0d1009a14340948107021b04bc45f410791ca14d429988d71d961d543ad8fb311da239445486670c9e13c418989110d02166434d4101825e22c2078c12b033a0a12068c04d0a2e15d205cc6cd122502d62e585d30c3d0136086804c814b4334099405980fe0eca026c91502d6029406885270d1614ac296850701e202d43a683850096111405c804d02a2000c095829d00b20e8414740b580061a2c249835f0436041c043915b034e02d2078d0a502a606042f6874d070a060c866811114363a1c0ab40d182d60294293852b0a5a03443a6817a81a3034431b812b06c2054c381821a81a303447e4816681a3149c2838505020203c40ba83cf205a0f4400d806321b603420bac0030d1a179c7df8a6d0bba19d4386821a81e3000c0a982d50cea3efc1e783d1003e03c20a9c0e901d6007c0a9416b8d9a049c541415380ce0f22002c62d00090296052810d8a5e149a052c153021a029206ec4f10b2a037412a410d8a4e1a2c2968507122a000c0ba8181168a11940868f6d02d506061af849302e202ac6e84175800605d45a2817ba2d22b8405589a10e92023c0b88d4523aa34320bac00302ce128c2f3816b82e22b2c0558b0716aa0f146f0416795c22b2c4b080ab1342104c0b88beb17ce17fc2f2416384aa19f422941538a56149a0a8c341021904ce02681828223433450d8e8703f904361ae8107870a012c3f190a50f6d040e27984c10c1104062e9830d234103ee097840081f304a422740bd9d0e000c05e822081e73ecc7e4888881cb231c2ca88c481b712bc2f785a281a3078412a40cd85f61cc41c240b7800602da05cc445219a060a05bd15b04660982055d177160d0296293852f16b9024e00182f90705013607e918f01fd012618b87a0808b12dc024403b862a0602019c66707e1) (ReplayFast.packedGroup 6 0x10b400781cd0bd20a9c28d80fb02560d6418f804704fe3a143a141cd917a04a4533852f10e1003e28a8513001d06160868a6881bb01a4299852f14b204a445940c5864e012c8d7402988e604e40144033827a34fa016c673047900361268a9f001a28ec29788c5026204ca006ca9f153614cc549800d153200b44ba85fd0e9e27dc0d9836b006624cc77e86eb0ed2061429a8a8880672a6c54f874f13ee17b40199169137500ce54f8a9b0a662a4c0168975001a2a6414a830f1e2210a42cc8f07151100b654f802d1526031409984ab0d0600cc4dd800d153215843bf89f7052a194406e88c4818b2a7c297824c806700cc54f9135153900ce51d8127118900b60168a9e801b2a6c0ef8a9f001a00b6299824c801b2a7c33481e1153e00344dd89f70abe2a4c328824d0a5e04cc01988c4801b003454f8a930cbe26ec01689750e9e28ec3428297087e1c3c13d84ab001f09342978132801b2a7c4dd8933001a031454b81e912ea3f240e6800f147507a6355874f147503162d085e7018a265482a917e801b24cc54f8669152626ec4fb88c506923f0438086f5001a078654e84f5152d077e54d8a9d0256146c76382f9001107362cc859b20122a62099c13315da375c0ef81cd12fa271c46d8aef15da0d2c1b78171062e07840be8e530f0a2a547e6893b00fe0c7c7f18cb883c3373c75b8dc683bf2bbc1268aed11b605c40e6897d06de0cec1a98355138e24ec18b827707561c54376853512f22b320e6cfd515dd069e03587d8829b174c2e580bf02e9040617c8f6880230044080412f80220e3a011c011004504460088704820f0044177410380220d8a073c0110761025600882a280d700441c84055802216e2029c011071901460088364809f00441ad404580220d12021c011067900fe008806a807700ec17087f480770b7c6c2400b8076002c24a8008801700ec1a886030bd6189430f81f10016031c102400b853e04ac344803f02ae00fc01d83510086180c2f5862500761a241a88fa71f6a002a021c0110c0617ac312868903ca010c2a483428087180c2f5861f082218941bd917b09f500fe7d3804d00d1002e2f586970442041c0f0800a807700fc008829f025600ec335836480773f3c14f812b0d1200ec34e80d08077004430185731f6a0e3401d403f80220a7c7b086031f6a17ac1559169066e01148bd81110bb6455406282b503d20a24245904f2076187a005c32d041e45ec040914b01fa060c00584951201002e8a5800b21820134480403b8bd61a2429f86970e16097c0d38221041e00ec19680811da60b0a01dc689034e083401d84d3080a180c0e6870b0bd600fc334814d058500fe14f812b0d123d540628110807b10740834011807a00443d6403d80d200f4008885e807b14cc277853505b6010c008882903be203a00ac1651a69004e1eb8e08802301bc00980110ffe049c3d8401180a2013c0bc80130f62004c028804f007a00fc029805500220254410817709e609bc07191690fb9004601f803d0a961524257801302e2010c0278011002a00f401f8055012a208427980e30fba45a43cd8d8704aa118c08188130e320f22009c051009e004400a803d007e0154009817901ce09cc037851d012a020c1e4812f0f4a0aec3f9810304a904be093812f0f5109ce027805102f201bc343801500aa3da404a83cd02ee0b3c83b40e7809e01440bc85e901ce01bc18480950c3605da073c51900dd0106301810680273e9c02080510026039c027817900220c843cd82730cc90106028801301ce010401e8053064a0c4478282a5009e01440bc8053062a114c3c28746862b0144027805300aa09bc2038355066d0c46023830d009e004400a80550596020c1e4805300a20c9400980e7009e05e401e803f08a605dc24785bb0206152412a43098a321f92139c04f00a617e41448041007a181c13943079b36118c67841df87ae2152021c043007a00fc0ef40c58b423e2a042c0c501090c160ff827f0d6e401476a42f98a9a063217bc36914910bce30082ca81c303842728f8085231854148406980d2016a06ec66701b90bae1c3830d04d905362f584190c0a1c2c0cb814d20a50b6e028804f02f10b3e24a85eb22b21b040f28572809b01342ae42af879a006c8294007800e234a0c7c00711c103860c78ef280d3038403440ff831e03fa126c8dd00d309345288af5059e25fc034893d04ee05f41a6817105b60abc1a989c885b736fc037828a80d32bd40be817109662bdc1268a5115ea0cc4034835513920c7c24f42af855e011a167c04715ea093452891350e65093619387f683ef1b0c19a4173955a2a8c0fb81730a6a2a2a0fbc2db1faa28f20b9caa3155614bc550841705b628f43c2893505d627e4341897706222aa42ff81f71f4e26f4126834902e62a9c5528669059d0bae16d8a3d0e9e2aa216dcaa30a5e04bc55042d58f3e147424a85730cb209f48ac86270c024374205801b0b5e01843cd42cf8c0216842b842cb8bd21a1c3cf8e530a3a15cc32c81e504f90afe16d82bf072a0e5c6de42bf85b6370210ccbaf074a051a109c3a70da906a60d48019010d074e3b680f914d5072e274828883470fdc038418d8a9201620b1c97b13862b04896893882a317b40a84111a2f61d9c8aa82b48203179c2d2861e81e3157c32a803281bb)) (q (ReplayFast.packedGroup 6 0x45448be825b07a217cc1d28e20809f3da407c8177085a45441e8817d009e3cdc0a180b8809f3da407c817702fa454421683d1009e10d405c404f9ed203e407a817702fa43d48a8917d0b3e07c421683d102ee156c02783a5063903e603f807d0bee1a4c318842d01ea3da434388fd035e03ac0748153008e017c00b808901061b541d28777223e19ec359407f80fa17dc3498631085a03d4343816f00fe06bc07580e900be005c041821280ff01fc33f40f782de051c33d81390a0501fe03e85f70d3208bc0b783a91a7101f621680f500fa01fc1d481a080ff01f40b780f9085a03dc07a8f69074e04b482480fb021a01fc8e491b90aba01a203fc07f07f20ae4432407f80fe0fa466883c5112d043643688910b12237a07dc5150296053c436889111be064c63c40f980fa05bc07a9075042503de0b8807c811303d47f7855c810f05bc09c81b880fb01f421680f51ed2021c03f80f9011217a407b80fb1fde05da07dc0f5194205dc83a867d0da9022603e8515085a144c04380f9049a04cc07a80890aba446c29684a101d605da044c07d0a2a10b404380f9049a3da48dc80890a9e043a044c0f51fde3da421691b90a26145409986870312446c04484390b6a017c85c842f0c12238a07cc0f511fa3da48a8817d085a3f8c03f83d10173154c09f8c83085e3212043c07d0a2a10b407a8f69017203e488d80890c2e021c2da8063003610bc1e587c281f303d40bb907512320c5c36a40b98a2614540be81330a5e250203ec42d01ea3da405c807d00fe0fe407d915101f223f41e88f3d127d03e607a8f690bd203e48be817911fa0812084c553008d03ee05c807d085a03d40bb815301ea02e403f807d000205dc72e81b91ed20fe41e1886c817310b407a80b9064e03ec65186170f5503ee7f180f5064e23f41ac8140817303ec05c410581ea03aa07dcf69085a17a407b8ca31ed217a407c81790242048c661867d19ad03e603180610192031c3e940f7a236456c0448a6d0c4e018c03087d0817310b407a8f690d0e03e407d81050212328c0c48089010e068402f8017021a02e421389068173343c0dc8169025203dc6ed837701710436215894e821303d47f185ab196a45f41d28cc2820b04147f190f50356329a082cca3035236d207dc42d01ea3da434380fb1946062404480870872018402f807504b206ac37d890710ea238c159889881f703d47f188fd191205f4297876281f303d47b4892f136a29e43538a5481eb04ac15683530d2617a4103812b0d2617a4156835301ea22f40b88263125e24dc522807f1ed229e487083cf14aa0f1428a8de31fc6334207ac12b0d2617a41568353040e03d409586930bd214bc093891281eb002415640cf813e18140ba40bb8d1203ea019c0330f6d02c600086ba815f155407c40ad8562089a051ca07052500e63ea8796806f07340a287d4806303dc07e84b101ae085a000c00103121a34344802b8d16074a012c6b90219000e12e8e86800302ec1008225106e080400080090449000610086d50492094c05d80030b92009400080310aba0854017850b09be151a000c20104a617bc3bb81db015a02ec852823d020a033c05f8f450136090c133801b030e0b8c2a787c7000200e416c90ff099e161407a86db0375000601590fb0002464a012c53108ee080400186d501760924852823d020a11bc3af85350a5a118401b803907da028c26887c7015e0e9c36a82251946009405881170902075c26540af823e172c2e1840911f60872051c8ef02522c3a01ccde7026a334a018c69d005e1572001c2010daa000c10082530bde1cda001c2010daa09241128253006214d400181d9014500c6100824904a600c40a6855c80631184100824904a602ec01782fd0ce219cc17f8187047a00e40e88105048a05343af847508ee11e400182c9050a02bc0ba80ad0062042476f414d88e208c40a68194848b047c860420785a223c453341d783ae076c12282070eed094e12980bb199e04d41388dda830f061c6dd4253840202ec1128395106e1b52122cdb5026a329a11ecc93026a363a100c2710175043608688f682831e5c10081411911083669a813b192502ee0bb80bb02f239d4102c1230b3e07c633e811283d30e9422841e1817627720efc1f31ee504de0f6857b221a401a019c1370065073637981690d75001612980ef07ae00120c8c0590ab9030e2f885f50102107c00d80c3045e281c0c8824508aa1bbc1e640f98ab20162078c50101f20734078856d03be011c24a81e10a3a0b2c13e82d522260abc8ac41e181e207340ef8047092a0b4c28886d706c201343a481e122fa359c2ab8d590cfa35920f0c9031a79077e3c282b6809b3fbc47e804c839b04a448940f185a60b941e280f103be1d5439c81cc83bf1d7417241cd8952144417640f193861a8c4e640dd81ba0b4c09940dd82660374023810106aa011c0e689cb15f224fc2af85e311c6077c50780f10a662b920efc8e30efe14d44c08279159d07361aa86870c0617a43a782cb063e16ec00680fb0a260be4661807f025221b20c2d17b229503767e6831f0b76011c3c3878501ba272c4c0828b127e09dc1a58e0e81bb0be4153400f801e06142978a72801f0374037800f031a153400740dd81ba1dfc034852f058222f4533860f14a9003e3bf860d0d12) (ReplayFast.packedGroup 6 0x30a065cf451fbe1572064c001037102ee0b38038815f007c59d40898272337a03ec01f00fa14cc2958b3a80fb04a400f85331229013600f804d00df39f4095816a80cb007c5834027a00a09b200fc027003e21c2007c3690e520db400789ec807b067c26b8328806b45ec15f402780de007e01e852f003e17a42998603059602ec06582f9004e00d40b98065137e13c40718317015e1b5483a817680cb007c01e82f90196180c1658533004e05cc2f48035017601f40bb806520ea06c203ec51111fa1544278811280cb00f400f82f90a6a158c065852f054e17a430182cb01761a1c0bb80eb01d20224032805f1e9e0a42003c8af000e227200fc0cb00fa00f429789d7062e0be40138ab10266038c2998b0b09e202bc00f8206815f23f48be85511ab901f603e82f9004e04a4466407d8a3a00d448e80c905a100f6065803d020203c4094890a807b00f403e8dd701e501f601e8b39007a02bc080813301ea1a1c729851d05aa01f413e40f5965e276455a86a712a102be2fb8785015e040407b8e530a3a03d413e861905960bcc117838522b2189c20587d3218a43d415f40f785f200f407b40af807a02bc07a849501ef009c55a40c98192007a07ac0f5007a040407b403d8a32009c01e85f70d261a6431a8355097223440938a48807b1464080802701ea03ec4e188d112722b0401e82f7213e292201ec1010a32009c07d8ac1006a14ac28c802701f614b40b98519004e2a442538519004e234407a8101020a00f456284f1098d041649c897b02c61b844bc40fb8a3216f201ec2091f92182c01e88d1140a056c4e1403d8d0e17d401e40c9801a048c47e917d21ea454407d87851ed216cc06483d1079a006c86b8553083503262f9867b019103ee383804681f340441f284990c4d039e331872c81bf07cc0d182e881a30f5c0478d2281970be407a40c98f4e032472484c31af1032625f84bd1add031635e90290b2101ee0b091671b91014686b8fe300323df40cb402d89b600b201fc03f00a201ec1fb829f007e189c095868d018a0a3c0ab90d8818b047c0ab84fa80f70a7c06f812b0d1a01ec19b81570b0217e203dc03f00a30644037403f853e00fc0658336807f0a7c01f873d066d00fe03d839f1f4e014414f840f169e126c01f8a2e80f7032473a832305ad01663468f4d017e06dc06740538a8212342a3405180f61a34095829f01a2014c14f8b3100a204ac763800b0d1a0a7c068805900de180c24683bb0aa601040a8820f010a089202cc2f90a3d014614f812b00b219ac02840599f1a0a7c2e985cb00b2031403580df20f60a7c06f85d30b960ad40f6862081970a7c06580df0bf103167d38b4e80b33e347d3805f01ce031408e8121080e2d3c02c8148818b3e34104829f04060b5c15a811b018a0e7a073c40d053e039c1478125055207ac035812b0d1a055c27e40e7823e039c14f811f01f203ec39e81f3031503ee08f840d01f6041412540fb81f60a7c744901d00c2047c07c840d070e00fc1cf41058a6613fa07dc29f21fa3d8451740f9820e037e0f783c6818b032c820403f86320c6c01f40b9a1d6046c09180df0172048406240b9827e02e206fccd7027e321a062c67d198502e6090811b0cfa31f2006d15102fa43d40bc8055001a02e406282f901bd03de59c80f116a5037e06491510836009c56440c5817205e4064915121ea05f48a586e90c4e07241df81010b5d02e60be82f90171030e4d0808f15c102e68a580c302f2454487a8055001a03ac06280c916ba072431386e9209a0e741d280b906c2093c89c860120760c7456540c5a1d6167a006c1790192454487a805502fa030c8a582f90aa214bc062841b020a3da401383d1001a17cc0f4831712a903160be852f05f2454487a8055018603ac06f859f1f66057c24740b981723862025c04b018a230206fc35d068200e206ec0b102ca0832061d0f5064902e665781551aa102a60c783ac80831a24020408385f201ba040c03921ae1b0203fc597224e164a027c5ed1e4209a42a3401f8bea1a4c318803501ea3da4343804f02ee09f40d7802f01d603a436a806722da007c1e6867b0c8e37c46f284bd1bdd013e2fa8699053603d47b48687009e0b5403ec2cb1dee444c061404f81ea0a6c30b85f50d32013c00d80810f36086469c404f81ea0a6c30b86870bea1a4c31b80351ed2013c19c807d0ba201fc22380a91a72020c34f899e81073f24305831f0b52051c33d8082815308ec14540838a0604e43528de480ff03d47b486a9021901f607a829b0c2e1a1c0c485f50d323da40cb8247045a07943cd810d0b6a34e40308baf043e16040d58147039e03dc27084dd1a96042c33d8de90f3a3442027c5f501ea3da434385d30bb6091c22a914f021900d6013800d0bea1a4c31a8e5701ea037401a4027885a01f42fb869906aa013c01380a90182020c03a807e815303d402380a901ea01f42fb810d004e1a64027822f06aa3da401a852f0a5615f42648b048153009c03e85f70d32013c11483550d0e0b142e8807f8fca00d61668132804f01f42fb8699009e08d4117868701ea062407c807f042210b47b485150172351c6878dc5004e36d406f80e3006a02a40ea80fb1bc647248dc810d8aba011a07dc3c50782066a05cc51500fa17dc34c804f045e03e421680f51ed2)))) (q (q (ReplayFast.packedGroup 6 0x104033415585d6019a01fc03f00cd020e041806680a7014c033405980b2019a067c0cf00cd013e027806682a746b40334151834e019a005c00b00cd053e0cc806682971d3403341498bf6019a038c07100cd05063ec806680af015c033413d8392019a051c0a300cd008e0118066826b1ba403341319daa019a092c24100cd048e89c8066814f029c03341218dc6019a08bc30d00cd044e0fe806682231adc033410f88fa019a086c57300cd04060ee806681f3255c03340f591aa019a076d18700cd039e0da806680d701ac03340e59e42019a06fced700cd036e742806681a7059c03340d18c0e019a066c60500cd02fe3018066817b17b403340bb8bd6019a05ac5e700cd02ce13f806681531254033409b891a019a047c49b00cd023624c80668117189c033408586f20a940d5407b8006002203cc0cd0705019e08b8871028204a4297810e80870be4021405d89f204f46b4405b8b9e176445d404584a20192015c68d005500ee289801e804b050402d8533030e054c32f84f10c9e00943a785350a5e058c0b7815b03b20c4c2c580e7090a1d540a483d30eb647744ca402580b614bc012403186f2000a009c6e70949003e0cb819d0215001e14e81fb0e3e07ec0db400586f6000e002848900621dfc0ed8007000612648a88190800f001400782810a6a122401880030d12034c088801300760be429980450aa6125404281ed000a1dfc0034045800a122401880030d12034c007811105060be40c8811b032e06bc05d403b800a183476980190416070a009c2f90d1240141308191023600460cb81af0071003e002877f1da614d403c8045017e026c2a980190416435415f4003800a1dfc00185331f021544003c4890062060c0e940038026001424480310efe0be4297860d1da614cc29a868900ba0fdc46a80bd0bbe000c07280a902da001c046808a8007004c02e80050efe18341fb90150a6a018c04d80190d12034c2a7806700221d9c001840908220be446a90050a663e042a884890062036c059807b001e0e9c1c9803b084227fa02ec0050a6a40142a7855105f20114088811f02ed0116002860d1da61894038862703ce09aa009c0050efe122401881da800b3b4c2998535000a19b4780852f0282048c0928121021a043c047866307ae16340df81ad01da0c2c15281310225001676985330a6a02d40028045057e14d42998ed31e0200c4009800505f20114821818301963d1406f8626800b3c040188ed30a6614d4002801381ea05aa002c0450aa6189c0ef8ed3038e14cc7f085351fbe03e400985350a663b4c7808031008a154c31381c70a5e0012022ced30a6614d402e81350202011429791a722a20f947f08e6501a20016002817481a339947438012808b031c29986890cda3c047e58c2f01a208dc02283008203017409a816b020219b47808140826b0124780915e82033b4c299853501eb052c0b1818702920a640b7405d81ea14bc30190d302023b4c2998535029e01740a8814f06da14d429982f91d0e04d40c1405d9cca001602e83ad032605c4002816080bb0174098818e80bb0174098815680bb0dcc077805d036604c40aa414f81ea180c869810103a503d629a8e8701ea0b040a781830281053e299874505f204047e590b9030203ec36040f59da614cc29a80f4826b1d1401441019da614cc29a80491e023ecc05a40f585ba02d2068c12b0c6e30bc0f18ec5060502d6068812480931a74018403583920a3405a403180d2012433686690c7a14d40f7803101a20ce410185d30b960614742403180d219b417c866903de18f419c8925040614d409a852f0cd618c4018819f01ea07647064031830600c4821803481a30b040a08121024600140864013833e03440a480f5002605ba068c10102a20654068814e82030c4c15e405d9b2201748218e0b0cfa380a024c69d009219ac080863d04060ce209ac1eb0671012633686690cd607bc0928049001605cc0c581750ee604d2024c66d0cd6062c335866d0422061c1a6804906da19b418f810b0d3a38920f7c63d1f8d00160d985fd000907a600081e902ed07b63a2817683d7082450d41e9a14a06e20f2c38304420e1a04ac5090129007e00f8aca804b007c01241db803e1c420ecc01f0d5d075e00f89ac83ab007c76c41d3803e0992055c01f0155074600f891e839f007c1a041cd803e161a0ddc01f0d59023600f808c836f007c1d041b1803e16c20d7c01f092506ae00f862a8353007c11f41a3803e1d220d0c01f2341067e00f872a8337007c79c4197803e0d7a0cac01f1461064e00f89f2831f007c50e418b803e285a0c3c01f11d905d600f898682e3007c526416f803e235a0b5c01f110d058e00f88a882c3007c52f415f803e148a0adc01f11ed055e00f8b0c82ab007c5994153803e23920a8c01f12d5053e00f8a08829b007c51c414b803e22fa0a4c01f1219050600f8910826b007c58e412d803e2a1a092c01f163d048e00f8ade8243007c4ce411d803e2b8208bc01f16b9044e00f8a82821f007c59b410d803e2d5a085c01f06c1041e00f8528820b007c5014101803e251a07dc01f06b901ce0e4807305cd03de00f8914815302a445240f5803e3552079c13902862d9a078c143191903ae68781b9214a1e02074c14318dd022609f808881c704e45ef40c3803e) (q (ReplayFast.packedGroup 6 0x3940a086710b8e0132006c011021600ac00690fd054a0cdc02f8034800f003c2a990f505f20044016801300423f8c86b80c1003239d400381f50d1a01440d291590af6022a010c003026a0524005803a8027004c17c802500420372016c29d0fbe06141478fc9032d008617c800f0006154c8a890f500fa00447f180c100aa02ec0448e7501f204dc0fa4013801e01f401b80d2801f0be40088025001e05dc36083ff0216065c010868d00623f2401f80130186024402c8029005a064201fc2f9004a0324009c01105f2003c36081971f9200c40bb83ff00420114012400f85f201f400880250e8a003c0cb81af044a0ffc009400f804a0be403e8745019200c47e4804920420644007803e80930124018802505f201f43a280c9002200fc1dc84b9015208540c8403f807e03da024cfc90062009417c807d0e8a032404380e9008b030c296803f814e00ea008c011005f000c0344011802200fc013820303ed009e017802480233f2401581ff007e02cc08880d10022058c013837d05fa03dc04a868b01cd004600880d1007e04440598fc9005607fc012804502621cc4178800702ba004c1cd85e0802300fc0888fc9002201148024011816607e40084045812e43a40a540438002169a01fc009004a011c001802f824e04b2010c0fb0049007e0d7801b81ce0e02008c0d1016601e406f400f8a5614b42c0809e8017153400580430a5a15442a98047004a14ac297801122a2042c7f180370042019400f801b0906003a010c75322a615fa00dc065023a007c28a85ad013202c2005c5510aa61534297800b00564384008915123160f240cb81af0089002e005852f00c9002e2a685530016004608d80d5229604d2007c09b012610bc25e84c31ae5002e2a8854d004a14ac297802b21c20f3c01b801f0a2a00040494005800200940f48c751fc2059464940038a66027405f8689000600c4336877f05f200142a98011001601b4007401180061a2405f8533006219b417c800500de00aa007c55300161f7c0278010801700ac14e81f5051e065c1158122800b00ac002855d011e02a4030811303d900162a7802f02ee1b040cb81d50245000e0128533017e1a2400180050092011c00d82f90042003c8bd80fd00fe002c0ce803f0be205dc10a8060801f0084001804905f2011c02586fd05ea003c360404b817e0434010800305f2006c012809d033606e2010c003008e02fc0028185021a3f8c8a890f50aa6015c09e807100d615442998fe100920be400d8535004a0274025800f004203141d7805b01420e9432640a18626018e0dd810480b7035c0578375035205cc18380ef0209012e023833700b60a7c0e840038a66000c04e80bf0d1200ac09582f90d3a03fc025806280b7033c0b3867d02863322025c55300d61544012837f00b6052c0d780a1018e012c8a540a1835e43d48a885530056009402b82a104e2059c1d2867680d71f7c0ef808a80c700ac09580ff00c2153c015812b01fe009402d82250d8206241bf811f002604040d74061804a03242ae808f0152044c0bb82250f7619f416380aa803714d400280310a6602fc04f8e8707f60284031806100be006c035815081af367c0b28d1a819f368c0b28d20815f34640b28d9c8127024c04d409d8a5e01a204dc09b013a12fc6d581651a5102766d481651a4d026e67381651a61024e0de84c11a6a0594675407f863e075c0ae406b8cd201fa00ec1e121ea04548a58fe11ede0e1c00e80d701b208240338047066e0714337800e805b0464095802d01c20bfc11b405b832e052c1bf405981361cca01bcfe11c9e0364095811504ea452c01b868d22d20a1c09e81a0806f04540bc80c103c2452c13a8fe11c9e03643a2802500b2153401b8197026a15fc0274059830204ac04982fb00b5011e0359169004a02bc02382f900fa075c18f809d001a031c7f0811b00b2033c0b28d1b027e338a067cd9f027e34ba065c22d011102be04e9169001a046c0be806b063e075c10182f900fa042431d859f0472052c09a8041009e0e1c097409da2d201ac18f81d70d1a011c17c809d015700940ae81890da9027672e814681133aac21b854680d701ac09440858382142a035c06b22d200340bf90e5004a021406780af06ee030c7ef852b0236068c0558ce880d705fc17c80cf06ee02bc0128085018605fc065806b0a56054c08780f5013a091427d8119011206e2035c0cb019e0ddc0578025010a030c0bf9169003e00942958125013a03ac0448e5d048a047c3e7806b0fd10496012817703d239748ea81248197033c1bb80af004a0214061817f0322032c054801f01d614540324125810e03a2057c203024a04a201dc03b015d04a60428025025202ba067c203054a0ce2042d1690109016605e868d019e01640a5402d825600b407040fb811203aa048c02502d203aa015c0fb010600ac0e78025044a1b040488e5d0312004a069c115001900ae07d817d0056000c34f852f0d12073c17c85530aa20094006805f0097046c01c8073022608b41288129026500ae0be81cf05f2154c025800d00be046c01c814b0056034a025c17d039e0be41c2800d0096046c27c41679b2e059468b40f78a8601f42a34025804a03da033c83d00cd00d601a806682c70c14033416183ca019a039c07300cd056e1ec80668083) (ReplayFast.packedGroup 4 0xc00985db0ba617642e5800b000e0e0400f820b04ae056c04040198bb6176400380470035004e003832d070207fc0cb401180160044009817d0065004e008807b0e6500462e985cb00160be4014801321ea036c06382230bf2065a005c083002207ec00540118016001c0348003004a1bf4064807d002200641ff818300461a3408b838704120ee4016c0030176032a011c0070dfa00940058069019200641ff818300060e0a00cc0250006001c0238383007a060c0718188802301f40128003000e02a404780532236029430d8047017a008c1c4400b801603b4034800302a603da005c00b039a002c00386fd004a05f4064400b800e1bf401880010032171c2e780db0021000603e8003004a001c06480430002154c045813d001603dc0a7858f02a9006603e80070dfa009401685530aa2002c00c803b000e1bf401a867d006d00ee0a18c90806f050c6474035800e01aa016c03100fa001c37e8025044a00b400c803503221f6c046808f0cfa02ac16381030242021201ac54f042a04d428540318006001c314822502b21b54189814c805b04e40784019800e018c07781730a26055a009c4f9028a0172008c0f30491003e04186c0801b3e1c0d7400780d20be40078553001a001c08d914b03f6454487a8003026a052400580f7019a))) (q (q (ReplayFast.packedGroup 3 0x447c681af02c200f43eb400f8016003a008c02b00120cd4008801300161b04003818d0d1a045c0bd810680271a3400380c1022e028a008c00b043607440be800d85f200e2004c5db0ba6176400580070026004400c800d008e039c0158723000602748e080ad001213dc0af838b007100260018008801b00642e985cb00d2003406380da801b002c006810b032e0cbc10481cb0032174c2e580da801b006400f8013001600340118038801b00340e84023a1d6006200fc0c1140d006600c85d30bb2007c1238072803f002c00dc08302ed006600980110bb61764003804701ce00bc391401380d2001c00180191456) (ReplayFast.packedGroup 2 0x14058813b00290006010810d0001003e005801b005e003c88d80a90e65003e399808307fe00340858197053e1a3400481b10016001c03e8117070e028c01680b700ce45941198077016a3a0a006c00900223e34005800f043605f40d7800c801f00240078fe30176435c03a8041000e005c7b783ff004a)) (q (ReplayFast.packedGroup 1 0x4023802a80030034004800f032e06c4009800d032e00bc00481b1001e001c034807d0aa60be400e81170002452c002814301710016012800b000e) (ReplayFast.packedGroup 0 0x800522d201a40018026800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24274 : (runProg 6 (evenMask 217) (s24274,get4 s24274 0) p24274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h13 h14 h32 h60 h64 h78 h79 h96 h106 h111 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u32 Z3271 32) 60) 64)
  have u62 := (R u64 (R u60 (R u32 Z3277 32) 60) 64)
  have u56 := (R u64 (R u60 (R u32 Z3282 32) 60) 64)
  have u48 := (R u64 (R u60 (R u32 Z3283 32) 60) 64)
  have good : Claims4 f s24274 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4418 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1056 117),(R Z5450 u56 56),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z6378,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),Z7576,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4927 u79 79) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1215,(R Z5580 u63 63),Z1215,Z1215⟩,⟨(R Z2052 u48 48),Z6739,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u60 Z3076 60)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5040 u48 48) u62 62) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1388,(R (R Z5782 u63 63) u106 106),Z1388,Z1388⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,Z3574⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5273 u56 56) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1601 u96 96),Z6014,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2609,Z7191,Z2609,Z2609⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4584 u62 62) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,(R Z5488 u48 48),Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z6494,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2907 u128 128),Z7678,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4958 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),Z5672,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z6788,Z2079,Z2079⟩,(R Z3259 u128 128)⟩,⟨⟨(R u68 Z589 68),(R Z5087 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5813 u56 56) u63 63),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6997,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3651⟩,⟨⟨Z908,(R (R Z5312 u62 62) u63 63),Z908,Z908⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6110,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2693,Z7248,Z2693,Z2693⟩,(R Z4062 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4670 u48 48) u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R Z5525 u48 48),Z1127,Z1127⟩,⟨Z1957,Z6549,Z1957,Z1957⟩,⟨(R u121 Z2940 121),Z7743,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4978 u63 63) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,(R Z5697 u63 63),Z1319,Z1319⟩,⟨Z2151,Z6834,Z2151,Z2151⟩,Z3427⟩,⟨⟨(R u14 (R u13 Z660 13) 14),(R (R Z5156 u63 63) u106 106),(R u14 (R u13 Z660 13) 14),(R u14 (R u13 Z660 13) 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5841 u48 48) u62 62),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7074,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3716⟩,⟨⟨Z964,(R Z5356 u48 48),Z964,Z964⟩,⟨Z1723,Z6194,Z1723,Z1723⟩,⟨(R u53 Z2736 53),Z7425,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4186 u63 63)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4730 u62 62) u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1164,(R Z5558 u63 63),Z1164,Z1164⟩,⟨Z1977,Z6646,Z1977,Z1977⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z456,(R (R Z5016 u79 79) u106 106),Z456,Z456⟩,⟨Z1347,(R (R Z5752 u62 62) u63 63),Z1347,Z1347⟩,⟨(R u111 Z2222 111),Z6888,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3528⟩,⟨⟨(R u13 Z708 13),(R (R Z5192 u62 62) u63 63),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5958,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7128,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3778⟩,⟨⟨(R u68 Z999 68),(R (R Z5401 u48 48) u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,Z6318,Z1814,Z1814⟩,⟨(R u53 Z2759 53),Z7463,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4310 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4498 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z5462 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z6402,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),Z7598,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4936 u63 63) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1229 u96 96),(R Z5653 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2058,Z6744,Z2058,Z2058⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z5045 u62 62) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1392,(R Z5789 u48 48),Z1392,Z1392⟩,⟨(R u111 Z2332 111),Z6939,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R Z5285 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1605 u79 79),Z6034,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2634,Z7195,Z2634,Z2634⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4608 u56 56),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,Z5494,Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z6506,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2911 u128 128),Z7692,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4964 u62 62) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R Z5676 u56 56),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z6809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339⟩,⟨⟨(R u14 (R u13 Z603 13) 14),(R Z5101 u63 63),(R u14 (R u13 Z603 13) 14),(R u14 (R u13 Z603 13) 14)⟩,⟨(R u13 Z1450 13),(R (R Z5821 u48 48) u62 62),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7012,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3684⟩,⟨⟨Z915,(R Z5320 u48 48),Z915,Z915⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6125,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2713 u124 124),Z7267,(R Z2713 u124 124),(R Z2713 u124 124)⟩,(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4678 u56 56),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R Z5531 u63 63),Z1137,Z1137⟩,⟨Z1964,Z6562,Z1964,Z1964⟩,⟨(R u121 Z2945 121),Z7810,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4994 u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1327,(R (R Z5704 u56 56) u63 63),Z1327,Z1327⟩,⟨Z2160,Z6843,Z2160,Z2160⟩,Z3456⟩,⟨⟨(R u14 Z664 14),(R Z5164 u63 63),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 Z1511 32),(R (R Z5846 u48 48) u63 63),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2481 111),Z7080,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3722⟩,⟨⟨Z969,(R (R Z5375 u48 48) u106 106),Z969,Z969⟩,⟨(R Z1760 u106 106),Z6214,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2740 117),Z7435,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4238 u56 56)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4907 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,(R Z5564 u62 62),Z1176,Z1176⟩,⟨Z2007,Z6674,Z2007,Z2007⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5021 u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1364,(R (R Z5760 u63 63) u106 106),Z1364,Z1364⟩,⟨(R u111 Z2233 111),Z6896,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3538⟩,⟨⟨(R u13 Z719 13),(R Z5215 u48 48),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R u32 Z1556 32),Z5974,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7141,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3787⟩,⟨⟨(R u68 Z1008 68),(R (R Z5414 u56 56) u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6330,Z1818,Z1818⟩,⟨(R u117 Z2781 117),Z7472,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4546 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5472 u63 63) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z6422,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2891,Z7634,Z2891,Z2891⟩⟩,⟨⟨Z302,(R (R Z4942 u79 79) u106 106),Z302,Z302⟩,⟨(R Z1234 u96 96),(R Z5662 u63 63),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2067,Z6759,Z2067,Z2067⟩,Z3204⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5052 u56 56) u62 62) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u60 Z1398 60),(R Z5796 u48 48),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u14 Z2355 14),Z6944,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3594⟩,⟨⟨Z877,(R Z5292 u48 48),Z877,Z877⟩,⟨(R u32 Z1611 32),Z6054,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,Z7218,Z2660,Z2660⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4642 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,(R Z5501 u62 62),Z1117,Z1117⟩,⟨Z1937,Z6515,Z1937,Z1937⟩,⟨(R u121 Z2930 121),Z7707,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4969 u79 79) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z5683 u56 56),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z6821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨(R u13 Z615 13),(R Z5113 u62 62),(R u13 Z615 13),(R u13 Z615 13)⟩,⟨Z1495,(R Z5828 u56 56),Z1495,Z1495⟩,⟨(R u111 Z2432 111),Z7045,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3694⟩,⟨⟨Z930,Z5332,Z930,Z930⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2717 u124 124),Z7283,(R Z2717 u124 124),(R Z2717 u124 124)⟩,(R (R Z4116 u62 62) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4692 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1154,(R (R Z5544 u48 48) u106 106),Z1154,Z1154⟩,⟨Z1969,Z6594,Z1969,Z1969⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u65 Z415 65),(R (R Z5001 u63 63) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R Z5723 u62 62),Z1335,Z1335⟩,⟨Z2198,Z6859,Z2198,Z2198⟩,Z3488⟩,⟨⟨(R u14 Z668 14),(R Z5171 u63 63),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1531,(R (R Z5858 u56 56) u62 62),Z1531,Z1531⟩,⟨(R u111 Z2487 111),Z7108,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3733⟩,⟨⟨(R u4 Z978 4),(R Z5383 u48 48),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u106 106),Z6298,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2744 117),Z7448,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4914 u48 48) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R (R Z5568 u48 48) u56 56),Z1180,Z1180⟩,⟨Z2013,Z6718,Z2013,Z2013⟩,(R u121 Z3040 121)⟩,⟨⟨Z514,(R (R Z5029 u48 48) u79 79),Z514,Z514⟩,⟨Z1372,(R (R Z5768 u48 48) u106 106),Z1372,Z1372⟩,⟨(R u60 Z2245 60),Z6906,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3550⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R Z5233 u62 62),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1565,Z5986,Z1565,Z1565⟩,⟨Z2581,Z7154,Z2581,Z2581⟩,Z3801⟩,⟨⟨(R u68 Z1015 68),(R Z5427 u56 56),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6342,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z7484,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4562 u48 48) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1097,(R Z5481 u48 48),Z1097,Z1097⟩,⟨(R u117 Z1900 117),Z6462,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2898,Z7648,Z2898,Z2898⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4948 u56 56) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),(R Z5667 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,Z6783,Z2073,Z2073⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z5078 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1422,Z5802,Z1422,Z1422⟩,⟨Z2377,Z6986,Z2377,Z2377⟩,Z3637⟩,⟨⟨Z888,(R Z5302 u63 63),Z888,Z888⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6078,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2666,Z7239,Z2666,Z2666⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4651 u48 48),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,(R (R Z5508 u62 62) u63 63),Z1122,Z1122⟩,⟨Z1948,Z6526,Z1948,Z1948⟩,⟨(R u121 Z2936 121),Z7719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4973 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R Z5688 u48 48),Z1310,Z1310⟩,⟨Z2138,Z6829,Z2138,Z2138⟩,Z3385⟩,⟨⟨(R u14 (R u13 Z656 13) 14),(R Z5137 u63 63),(R u14 (R u13 Z656 13) 14),(R u14 (R u13 Z656 13) 14)⟩,⟨(R Z1499 u77 77),(R (R Z5834 u56 56) u63 63),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u111 Z2439 111),Z7070,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3710⟩,⟨⟨Z941,(R Z5339 u63 63),Z941,Z941⟩,⟨(R u65 Z1700 65),Z6154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),Z7414,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4705 u63 63),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,Z5551,Z1158,Z1158⟩,⟨Z1973,Z6611,Z1973,Z1973⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5012 u79 79) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z5734 u48 48) u56 56),Z1339,Z1339⟩,⟨(R u111 Z2216 111),Z6876,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3500⟩,⟨⟨(R u14 Z672 14),(R (R Z5177 u48 48) u63 63),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5865 u56 56) u63 63),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2495,Z7118,Z2495,Z2495⟩,Z3741⟩,⟨⟨(R u4 Z986 4),(R Z5396 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z7455,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4298 u56 56)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4920 u63 63) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1190 32),(R Z5573 u56 56),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2023 111),Z6734,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R Z541 u79 79),(R (R Z5035 u63 63) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,(R (R Z5775 u56 56) u106 106),Z1379,Z1379⟩,⟨(R (R Z2291 u106 106) u124 124),Z6910,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3568⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5251 u48 48),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1592,Z6002,Z1592,Z1592⟩,⟨Z2601,Z7165,Z2601,Z2601⟩,Z3809⟩,⟨⟨(R u53 Z1032 53),Z5445,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z6359,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z7518,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4474 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R Z5452 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z6382,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),Z7579,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4929 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1218,(R (R Z5582 u56 56) u62 62),Z1218,Z1218⟩,⟨(R (R Z2054 u48 48) u56 56),Z6740,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5041 u48 48) u63 63) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1389,(R (R (R Z5784 u56 56) u62 62) u106 106),Z1389,Z1389⟩,⟨(R Z2316 u47 47),Z6936,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3575⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5276 u63 63) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6016,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2611,Z7192,Z2611,Z2611⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4586 u63 63) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z5490 u48 48) u56 56),Z1104,Z1104⟩,⟨(R u117 Z1911 117),Z6495,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2908,Z7683,Z2908,Z2908⟩⟩,⟨⟨Z334,(R (R Z4959 u48 48) u79 79),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5673 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z6789,Z2080,Z2080⟩,Z3317⟩,⟨⟨(R u68 Z590 68),Z5094,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5816 u62 62) u63 63),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7002,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3674⟩,⟨⟨Z911,(R Z5317 u106 106),Z911,Z911⟩,⟨(R u32 Z1623 32),Z6114,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2699,Z7253,Z2699,Z2699⟩,(R Z4066 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4672 u48 48) u63 63),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5527,Z1129,Z1129⟩,⟨Z1959,Z6550,Z1959,Z1959⟩,⟨(R u121 Z2942 121),Z7744,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4991 u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R Z5700 u62 62),Z1320,Z1320⟩,⟨Z2154,Z6835,Z2154,Z2154⟩,Z3430⟩,⟨⟨(R u14 (R u13 Z661 13) 14),Z5157,(R u14 (R u13 Z661 13) 14),(R u14 (R u13 Z661 13) 14)⟩,⟨Z1505,(R (R Z5842 u48 48) u63 63),Z1505,Z1505⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7076,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3718⟩,⟨⟨Z966,(R Z5362 u63 63),Z966,Z966⟩,⟨Z1726,Z6202,Z1726,Z1726⟩,⟨(R u117 Z2737 117),Z7429,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4732 u62 62) u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,(R Z5559 u48 48),Z1165,Z1165⟩,⟨Z1984,Z6654,Z1984,Z1984⟩,(R u57 Z3013 57)⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5017 u56 56) u79 79) u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1349,(R Z5753 u106 106),Z1349,Z1349⟩,⟨Z2224,Z6890,Z2224,Z2224⟩,Z3530⟩,⟨⟨Z710,Z5200,Z710,Z710⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7129,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3780⟩,⟨⟨(R u68 Z1002 68),(R (R Z5402 u48 48) u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z6322,Z1815,Z1815⟩,⟨(R u53 Z2760 53),Z7464,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4311 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4506 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z5465 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z6406,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),Z7600,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,(R Z4937 u79 79),Z281,Z281⟩,⟨(R Z1230 u96 96),Z5654,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2059,Z6746,Z2059,Z2059⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z5046 u63 63) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1393,(R Z5792 u56 56),Z1393,Z1393⟩,⟨(R Z2346 u77 77),Z6940,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3589⟩,⟨⟨(R u65 Z849 65),(R Z5288 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1607 32),Z6042,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,Z7196,Z2635,Z2635⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4614 u62 62),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,(R Z5495 u56 56),Z1113,Z1113⟩,⟨Z1919,Z6510,Z1919,Z1919⟩,⟨(R u57 Z2927 57),Z7693,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4965 u63 63) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5678 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341⟩,⟨⟨(R u14 (R u13 Z605 13) 14),Z5107,(R u14 (R u13 Z605 13) 14),(R u14 (R u13 Z605 13) 14)⟩,⟨Z1469,(R (R Z5822 u48 48) u63 63),Z1469,Z1469⟩,⟨(R u111 Z2428 111),Z7027,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3686⟩,⟨⟨Z916,(R Z5323 u56 56),Z916,Z916⟩,⟨(R u32 Z1627 32),Z6126,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2714 u124 124),Z7268,(R Z2714 u124 124),(R Z2714 u124 124)⟩,(R Z4101 u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4679 u56 56),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,(R Z5535 u48 48),Z1146,Z1146⟩,⟨Z1965,Z6570,Z1965,Z1965⟩,⟨Z2946,Z7813,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4995 u48 48) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R Z5707 u62 62) u63 63),Z1328,Z1328⟩,⟨Z2161,Z6844,Z2161,Z2161⟩,Z3458⟩,⟨⟨(R u14 Z665 14),(R Z5165 u48 48),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R (R Z5848 u48 48) u56 56) u62 62),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u111 Z2482 111),Z7087,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3724⟩,⟨⟨Z970,(R (R Z5378 u56 56) u106 106),Z970,Z970⟩,⟨Z1761,Z6218,Z1761,Z1761⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4246 u62 62)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4909 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,(R Z5565 u63 63),Z1177,Z1177⟩,⟨(R u111 Z2008 111),Z6682,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5022 u48 48) u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1366,(R (R Z5764 u56 56) u106 106),Z1366,Z1366⟩,⟨(R u111 Z2234 111),Z6897,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3539⟩,⟨⟨Z722,(R Z5220 u62 62),Z722,Z722⟩,⟨(R u32 Z1558 32),Z5978,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7147,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3789⟩,⟨⟨(R u68 Z1010 68),(R (R Z5417 u62 62) u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z6331,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z7475,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4362 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4548 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5474 u48 48),Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z6426,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2892,Z7638,Z2892,Z2892⟩⟩,⟨⟨Z306,(R Z4944 u79 79),Z306,Z306⟩,⟨Z1235,(R Z5663 u106 106),Z1235,Z1235⟩,⟨Z2068,Z6760,Z2068,Z2068⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5053 u56 56) u63 63) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5798 u48 48) u56 56),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u14 Z2357 14),Z6972,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3613⟩,⟨⟨Z882,(R (R Z5294 u48 48) u56 56),Z882,Z882⟩,⟨(R u32 Z1612 32),Z6058,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,Z7228,Z2661,Z2661⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4646 u63 63),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R Z5502 u63 63),Z1118,Z1118⟩,⟨Z1939,Z6517,Z1939,Z1939⟩,⟨(R u121 Z2932 121),Z7708,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4970 u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5685 u62 62),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R u14 (R u13 Z653 13) 14),(R Z5128 u106 106),(R u14 (R u13 Z653 13) 14),(R u14 (R u13 Z653 13) 14)⟩,⟨(R Z1496 u77 77),(R Z5830 u62 62),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u111 Z2433 111),Z7048,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3696⟩,⟨⟨Z935,(R Z5333 u48 48),Z935,Z935⟩,⟨(R u65 Z1692 65),Z6142,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2718 u124 124),Z7402,(R Z2718 u124 124),(R Z2718 u124 124)⟩,(R (R Z4118 u63 63) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4694 u56 56),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,(R Z5546 u106 106),Z1155,Z1155⟩,⟨Z1970,Z6602,Z1970,Z1970⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5002 u79 79) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5725 u48 48),Z1336,Z1336⟩,⟨(R Z2210 u47 47),Z6865,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3489⟩,⟨⟨(R u14 Z669 14),(R Z5172 u48 48),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1533,(R (R Z5859 u56 56) u63 63),Z1533,Z1533⟩,⟨(R u111 Z2489 111),Z7110,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3735⟩,⟨⟨(R u4 Z980 4),(R Z5389 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z7449,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4915 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5570 u48 48) u62 62),Z1181,Z1181⟩,⟨(R u111 Z2014 111),Z6722,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z3041 121)⟩,⟨⟨Z515,(R Z5030 u79 79),Z515,Z515⟩,⟨Z1373,(R (R (R Z5770 u48 48) u56 56) u106 106),Z1373,Z1373⟩,⟨(R Z2264 u48 48),Z6907,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3563⟩,⟨⟨(R u32 Z766 32),(R Z5234 u63 63),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1567,Z5990,Z1567,Z1567⟩,⟨Z2582,Z7158,Z2582,Z2582⟩,Z3803⟩,⟨⟨(R u68 Z1016 68),(R Z5429 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z6350,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z7490,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4566 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R Z5484 u56 56),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6470,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2901,Z7661,Z2901,Z2901⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4951 u63 63) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1251 57),(R (R Z5668 u56 56) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2076,Z6784,Z2076,Z2076⟩,Z3209⟩,⟨⟨(R u68 Z583 68),Z5080,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1423,(R Z5806 u63 63),Z1423,Z1423⟩,⟨Z2382,Z6988,Z2382,Z2382⟩,Z3642⟩,⟨⟨Z890,(R Z5306 u63 63),Z890,Z890⟩,⟨(R u32 Z1617 32),Z6082,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u60 Z2668 60),Z7241,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4653 u48 48),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R Z5522 u106 106),Z1124,Z1124⟩,⟨Z1949,Z6538,Z1949,Z1949⟩,⟨(R u121 Z2937 121),Z7723,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4974 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,(R (R Z5689 u48 48) u56 56),Z1311,Z1311⟩,⟨Z2141,Z6830,Z2141,Z2141⟩,Z3386⟩,⟨⟨(R u14 (R u13 Z657 13) 14),(R Z5149 u106 106),(R u14 (R u13 Z657 13) 14),(R u14 (R u13 Z657 13) 14)⟩,⟨Z1500,(R (R Z5837 u62 62) u63 63),Z1500,Z1500⟩,⟨(R u111 Z2441 111),Z7071,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3712⟩,⟨⟨Z942,(R Z5353 u106 106),Z942,Z942⟩,⟨(R u65 Z1703 65),Z6162,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),Z7419,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4714 u56 56) u62 62),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,(R Z5552 u48 48),Z1160,Z1160⟩,⟨Z1974,Z6614,Z1974,Z1974⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z436 u77 77),(R (R Z5013 u79 79) u106 106),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1340,(R (R Z5736 u48 48) u62 62),Z1340,Z1340⟩,⟨Z2219,Z6879,Z2219,Z2219⟩,Z3503⟩,⟨⟨(R u14 Z678 14),(R Z5182 u63 63),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1548 u96 96),(R (R Z5868 u62 62) u63 63),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2498,Z7120,Z2498,Z2498⟩,Z3756⟩,⟨⟨(R u4 Z987 4),(R Z5397 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,Z6312,Z1790,Z1790⟩,⟨(R u117 Z2751 117),Z7457,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4306 u62 62)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z4921 u79 79),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R Z1205 u56 56),(R Z5576 u63 63),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2026,Z6736,Z2026,Z2026⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z543,(R (R Z5036 u48 48) u79 79),Z543,Z543⟩,⟨Z1384,(R (R Z5777 u62 62) u106 106),Z1384,Z1384⟩,⟨(R (R Z2292 u106 106) u124 124),Z6911,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3569⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5257 u63 63),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1594,Z6006,Z1594,Z1594⟩,⟨Z2602,Z7168,Z2602,Z2602⟩,Z3823⟩,⟨⟨(R u53 Z1033 53),Z5446,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1837 4),Z6362,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),Z7520,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4406 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4478,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R Z5453 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z6386,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2835 117),Z7580,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z277,(R (R Z4930 u48 48) u79 79),Z277,Z277⟩,⟨Z1221,(R (R Z5583 u56 56) u63 63),Z1221,Z1221⟩,⟨(R (R Z2055 u48 48) u56 56),Z6742,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z554 4),(R Z5042 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1390,(R (R (R Z5785 u56 56) u63 63) u106 106),Z1390,Z1390⟩,⟨(R u111 Z2322 111),Z6937,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3577⟩,⟨⟨(R u1 Z814 1),(R Z5278 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6022,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,Z7193,Z2613,Z2613⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4590,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R (R Z5492 u48 48) u62 62),Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z6498,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2909 u128 128),Z7688,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4961 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),Z5674,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z6791,Z2081,Z2081⟩,Z3325⟩,⟨⟨(R u68 Z592 68),(R Z5095 u48 48),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5817 u48 48),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2398 u78 78),Z7005,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3675⟩,⟨⟨Z913,Z5318,Z913,Z913⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6118,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2704,Z7259,Z2704,Z2704⟩,(R Z4068 u79 79)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4674,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,(R Z5528 u56 56),Z1134,Z1134⟩,⟨Z1961,Z6554,Z1961,Z1961⟩,⟨(R u121 Z2943 121),Z7759,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4992 u79 79) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R Z5701 u63 63),Z1325,Z1325⟩,⟨Z2157,Z6837,Z2157,Z2157⟩,Z3454⟩,⟨⟨(R u14 (R u13 Z662 13) 14),(R Z5158 u48 48),(R u14 (R u13 Z662 13) 14),(R u14 (R u13 Z662 13) 14)⟩,⟨(R u14 Z1506 14),(R (R Z5843 u48 48) u56 56),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7077,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3719⟩,⟨⟨Z967,(R Z5372 u63 63),Z967,Z967⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨(R u117 Z2738 117),Z7430,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4905 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,Z5561,Z1169,Z1169⟩,⟨Z1987,Z6658,Z1987,Z1987⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5019 u62 62) u79 79) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,(R (R Z5757 u56 56) u106 106),Z1358,Z1358⟩,⟨Z2225,Z6892,Z2225,Z2225⟩,Z3531⟩,⟨⟨(R u13 Z716 13),Z5208,(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R u32 Z1554 32),Z5970,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7132,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3782⟩,⟨⟨(R u68 Z1004 68),(R Z5407 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,Z6326,Z1816,Z1816⟩,⟨(R u53 Z2763 53),Z7466,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4510 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R Z5466 u48 48) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z6410,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),Z7601,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z289,(R Z4938 u79 79),Z289,Z289⟩,⟨(R Z1232 u96 96),(R Z5656 u48 48),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2064,Z6749,Z2064,Z2064⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5049 u62 62) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R Z5794 u62 62),Z1394,Z1394⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,Z3591⟩,⟨⟨Z864,(R Z5290 u62 62),Z864,Z864⟩,⟨(R u32 Z1608 32),Z6046,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,Z7197,Z2639,Z2639⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4629,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R Z5498 u63 63),Z1114,Z1114⟩,⟨Z1924,Z6513,Z1924,Z1924⟩,⟨(R u57 Z2928 57),Z7701,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4967 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5679 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨(R u14 (R u13 Z607 13) 14),(R Z5108 u48 48),(R u14 (R u13 Z607 13) 14),(R u14 (R u13 Z607 13) 14)⟩,⟨Z1475,(R Z5826 u62 62),Z1475,Z1475⟩,⟨(R u111 Z2429 111),Z7038,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3690⟩,⟨⟨Z917,(R Z5325 u62 62),Z917,Z917⟩,⟨Z1659,Z6130,Z1659,Z1659⟩,⟨Z2715,Z7274,Z2715,Z2715⟩,(R (R Z4108 u56 56) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4686 u62 62),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z5540 u62 62),Z1151,Z1151⟩,⟨Z1966,Z6578,Z1966,Z1966⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7844,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4998 u56 56) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R Z5709 u106 106),Z1330,Z1330⟩,⟨Z2162,Z6848,Z2162,Z2162⟩,Z3463⟩,⟨⟨(R u14 Z666 14),Z5166,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R (R Z5849 u48 48) u56 56) u63 63),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u111 Z2484 111),Z7098,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3725⟩,⟨⟨(R u4 Z973 4),(R (R Z5381 u63 63) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u106 106),Z6226,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2742 117),Z7440,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4250 u63 63)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4911 u79 79) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R Z5566 u48 48),Z1178,Z1178⟩,⟨Z2010,Z6694,Z2010,Z2010⟩,(R u121 Z3038 121)⟩,⟨⟨Z493,(R (R Z5027 u62 62) u79 79),Z493,Z493⟩,⟨Z1367,(R (R Z5766 u62 62) u106 106),Z1367,Z1367⟩,⟨Z2239,Z6902,Z2239,Z2239⟩,Z3540⟩,⟨⟨(R Z730 u47 47),(R Z5221 u63 63),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1559 32),Z5982,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2560,Z7148,Z2560,Z2560⟩,Z3791⟩,⟨⟨(R u68 Z1012 68),Z5419,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6334,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),Z7479,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4366 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4550 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R Z5477 u56 56),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z6442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2895,Z7639,Z2895,Z2895⟩⟩,⟨⟨Z317,(R (R Z4945 u48 48) u79 79),Z317,Z317⟩,⟨(R u57 Z1239 57),(R Z5664 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2070,Z6781,Z2070,Z2070⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5056 u62 62) u63 63) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 Z1404 60),(R (R Z5800 u48 48) u62 62),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u14 Z2366 14),Z6978,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3617⟩,⟨⟨Z885,(R (R Z5296 u48 48) u62 62),Z885,Z885⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6070,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2662,Z7234,Z2662,Z2662⟩,Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4647 u63 63),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,(R (R Z5504 u56 56) u62 62),Z1119,Z1119⟩,⟨Z1942,Z6518,Z1942,Z1942⟩,⟨(R u121 Z2933 121),Z7713,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4971 u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5686 u63 63),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6825,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨(R u14 (R u13 Z654 13) 14),Z5129,(R u14 (R u13 Z654 13) 14),(R u14 (R u13 Z654 13) 14)⟩,⟨(R Z1497 u77 77),(R Z5831 u63 63),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u111 Z2435 111),Z7049,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3707⟩,⟨⟨Z938,(R Z5336 u56 56),Z938,Z938⟩,⟨(R u65 Z1694 65),Z6146,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2722 53),Z7407,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4696 u56 56),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1156,(R (R Z5547 u56 56) u106 106),Z1156,Z1156⟩,⟨Z1971,Z6606,Z1971,Z1971⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5005 u48 48) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5728 u56 56),Z1337,Z1337⟩,⟨(R Z2212 u47 47),Z6870,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3495⟩,⟨⟨(R u14 Z670 14),(R (R Z5174 u48 48) u56 56),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1535,(R (R Z5862 u62 62) u63 63),Z1535,Z1535⟩,⟨Z2491,Z7114,Z2491,Z2491⟩,Z3737⟩,⟨⟨(R u4 Z982 4),(R Z5390 u48 48),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,Z6305,Z1773,Z1773⟩,⟨(R u117 Z2747 117),Z7453,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4917 u56 56) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5571 u48 48) u63 63),Z1182,Z1182⟩,⟨(R u111 Z2018 111),Z6727,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R Z3050 u124 124)⟩,⟨⟨Z517,(R (R Z5032 u56 56) u79 79),Z517,Z517⟩,⟨Z1375,(R (R (R Z5772 u48 48) u62 62) u106 106),Z1375,Z1375⟩,⟨(R (R Z2289 u106 106) u124 124),Z6908,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3564⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z5248 u106 106),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1570,Z5994,Z1570,Z1570⟩,⟨Z2585,Z7159,Z2585,Z2585⟩,Z3805⟩,⟨⟨Z1023,(R Z5430 u63 63),Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z6354,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),Z7501,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4574 u56 56) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5486 u62 62),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2904,Z7663,Z2904,Z2904⟩⟩,⟨⟨Z330,(R Z4955 u79 79),Z330,Z330⟩,⟨(R u121 Z1265 121),(R (R Z5670 u62 62) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2077,Z6785,Z2077,Z2077⟩,(R u111 Z3256 111)⟩,⟨⟨(R u68 Z586 68),(R Z5081 u48 48),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1441 u96 96),(R Z5809 u62 62),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2388,Z6992,Z2388,Z2388⟩,Z3644⟩,⟨⟨Z899,(R (R Z5308 u56 56) u62 62),Z899,Z899⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6086,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u60 Z2674 60),Z7242,(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4657 u48 48) u56 56),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z5523,Z1125,Z1125⟩,⟨Z1950,Z6542,Z1950,Z1950⟩,⟨(R u121 Z2938 121),Z7728,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4975 u56 56) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1314,(R (R Z5691 u48 48) u62 62),Z1314,Z1314⟩,⟨Z2147,Z6831,Z2147,Z2147⟩,Z3422⟩,⟨⟨(R u14 (R u13 Z658 13) 14),(R (R Z5150 u48 48) u106 106),(R u14 (R u13 Z658 13) 14),(R u14 (R u13 Z658 13) 14)⟩,⟨(R u32 Z1501 32),(R Z5838 u48 48),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2444 111),Z7072,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3713⟩,⟨⟨Z952,Z5354,Z952,Z952⟩,⟨Z1712,Z6174,Z1712,Z1712⟩,⟨(R u53 Z2732 53),Z7423,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4718 u56 56) u63 63),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,Z5554,Z1161,Z1161⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,(R u121 Z2981 121)⟩,⟨⟨Z440,(R (R (R Z5014 u48 48) u79 79) u106 106),Z440,Z440⟩,⟨Z1341,(R (R Z5737 u48 48) u63 63),Z1341,Z1341⟩,⟨(R u111 Z2220 111),Z6884,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3505⟩,⟨⟨(R u13 Z706 13),(R Z5186 u63 63),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5871 u56 56) u62 62) u63 63),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2506 u128 128),Z7123,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3763⟩,⟨⟨(R u4 Z989 4),(R Z5398 u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,Z6314,Z1808,Z1808⟩,⟨(R u117 Z2752 117),Z7459,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4308 u62 62)⟩⟩,⟨⟨⟨Z228,(R Z4922 u79 79),Z228,Z228⟩,⟨Z1211,(R Z5577 u56 56),Z1211,Z1211⟩,⟨Z2030,Z6737,Z2030,Z2030⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z544 u79 79),(R (R Z5037 u48 48) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1385,(R (R Z5778 u63 63) u106 106),Z1385,Z1385⟩,⟨(R Z2293 u124 124),Z6913,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3570⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5269 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1597,Z6009,Z1597,Z1597⟩,⟨Z2607,Z7189,Z2607,Z2607⟩,Z3830⟩,⟨⟨(R u53 Z1038 53),(R Z5447 u48 48),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z6370,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z7542,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4414 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4490,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5460 u56 56),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),Z6394,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2836 117),Z7586,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4935 u62 62) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1224,(R (R Z5586 u62 62) u63 63),Z1224,Z1224⟩,⟨(R (R Z2056 u48 48) u56 56),Z6743,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5043 u56 56) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1391,(R (R (R Z5788 u62 62) u63 63) u106 106),Z1391,Z1391⟩,⟨(R u111 Z2323 111),Z6938,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3578⟩,⟨⟨(R u65 Z840 65),(R Z5283 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6030,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2623,Z7194,Z2623,Z2623⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4598,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1108,(R (R Z5493 u48 48) u63 63),Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z6502,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2910 u128 128),Z7689,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4962 u56 56) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),Z5675,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z6802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3333⟩,⟨⟨(R u14 (R u13 Z602 13) 14),(R Z5100 u62 62),(R u14 (R u13 Z602 13) 14),(R u14 (R u13 Z602 13) 14)⟩,⟨Z1447,(R (R Z5819 u48 48) u56 56),Z1447,Z1447⟩,⟨(R (R Z2399 u78 78) u106 106),Z7011,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3677⟩,⟨⟨Z914,Z5319,Z914,Z914⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6122,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2705,Z7261,Z2705,Z2705⟩,(R (R Z4082 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4676,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R Z5530 u62 62),Z1135,Z1135⟩,⟨Z1963,Z6556,Z1963,Z1963⟩,⟨(R u121 Z2944 121),Z7799,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4993 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R (R Z5703 u56 56) u62 62),Z1326,Z1326⟩,⟨Z2159,Z6840,Z2159,Z2159⟩,Z3455⟩,⟨⟨(R u14 Z663 14),(R Z5163 u62 62),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1508 14),(R (R Z5845 u48 48) u62 62),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7078,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3721⟩,⟨⟨Z968,(R Z5374 u106 106),Z968,Z968⟩,⟨Z1734,Z6210,Z1734,Z1734⟩,⟨(R u117 Z2739 117),Z7434,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4906 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1172,(R Z5562 u56 56),Z1172,Z1172⟩,⟨(R Z2003 u47 47),Z6666,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5020 u63 63) u79 79) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1363,(R (R Z5759 u62 62) u106 106),Z1363,Z1363⟩,⟨(R u111 Z2228 111),Z6893,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3534⟩,⟨⟨(R u13 Z717 13),Z5214,(R u13 Z717 13),(R u13 Z717 13)⟩,⟨(R u32 Z1555 32),Z5972,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7133,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3786⟩,⟨⟨(R u68 Z1006 68),(R Z5411 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z6329,Z1817,Z1817⟩,⟨(R u117 Z2780 117),Z7470,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4540 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R (R Z5469 u56 56) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z6418,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),Z7633,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z301,(R Z4940 u79 79),Z301,Z301⟩,⟨(R Z1233 u96 96),(R Z5661 u62 62),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2066,Z6753,Z2066,Z2066⟩,Z3203⟩,⟨⟨(R u4 Z563 4),(R (R Z5050 u63 63) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1395 32),(R Z5795 u63 63),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2353,Z6942,Z2353,Z2353⟩,Z3593⟩,⟨⟨Z871,(R Z5291 u63 63),Z871,Z871⟩,⟨(R u32 Z1609 32),Z6050,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2649,Z7198,Z2649,Z2649⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4634 u56 56),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R Z5499 u56 56),Z1116,Z1116⟩,⟨Z1935,Z6514,Z1935,Z1935⟩,⟨(R u57 Z2929 57),Z7706,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4968 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5680 u48 48),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6819,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨(R u14 (R u13 Z609 13) 14),(R Z5111 u56 56),(R u14 (R u13 Z609 13) 14),(R u14 (R u13 Z609 13) 14)⟩,⟨Z1478,(R Z5827 u63 63),Z1478,Z1478⟩,⟨(R u111 Z2430 111),Z7042,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3691⟩,⟨⟨Z926,(R Z5326 u63 63),Z926,Z926⟩,⟨(R u1 Z1663 1),Z6134,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),Z7279,(R Z2716 u124 124),(R Z2716 u124 124)⟩,(R (R Z4114 u62 62) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4690 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z5543 u106 106),Z1153,Z1153⟩,⟨Z1968,Z6582,Z1968,Z1968⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R (R Z5000 u62 62) u79 79),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1331,(R (R Z5713 u56 56) u106 106),Z1331,Z1331⟩,⟨Z2189,Z6852,Z2189,Z2189⟩,Z3467⟩,⟨⟨(R u14 Z667 14),(R Z5168 u56 56),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u14 Z1517 14),(R (R (R Z5852 u48 48) u62 62) u63 63),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 Z2485 111),Z7107,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3729⟩,⟨⟨(R u4 Z976 4),Z5382,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u106 106),Z6294,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2743 117),Z7444,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z4258⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),(R Z4913 u79 79),(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1179,(R Z5567 u48 48),Z1179,Z1179⟩,⟨(R u111 Z2012 111),Z6716,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 Z3039 121)⟩,⟨⟨Z512,(R (R Z5028 u63 63) u79 79),Z512,Z512⟩,⟨Z1370,(R (R Z5767 u63 63) u106 106),Z1370,Z1370⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,Z3543⟩,⟨⟨Z758,(R Z5228 u48 48),Z758,Z758⟩,⟨(R u32 Z1561 32),Z5985,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2576,Z7150,Z2576,Z2576⟩,Z3792⟩,⟨⟨(R u68 Z1013 68),(R Z5424 u48 48),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6336,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z7481,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4558 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R Z5479 u62 62),Z1093,Z1093⟩,⟨(R u53 Z1885 53),Z6450,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2897,Z7641,Z2897,Z2897⟩⟩,⟨⟨Z323,(R Z4946 u79 79),Z323,Z323⟩,⟨(R u57 Z1242 57),(R Z5666 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z6782,Z2072,Z2072⟩,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z580 68),(R Z5072 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z5801 u48 48) u63 63),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2376,Z6982,Z2376,Z2376⟩,Z3620⟩,⟨⟨Z887,(R (R Z5297 u48 48) u63 63),Z887,Z887⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6074,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2665,Z7238,Z2665,Z2665⟩,Z3864⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4649 u48 48),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,(R (R Z5505 u56 56) u63 63),Z1121,Z1121⟩,⟨Z1945,Z6519,Z1945,Z1945⟩,⟨(R u121 Z2934 121),Z7714,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4972 u48 48) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5687 u48 48),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z6827,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3359⟩,⟨⟨(R u14 (R u13 Z655 13) 14),(R Z5131 u48 48),(R u14 (R u13 Z655 13) 14),(R u14 (R u13 Z655 13) 14)⟩,⟨(R Z1498 u77 77),(R (R Z5833 u56 56) u62 62),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u111 Z2438 111),Z7068,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3708⟩,⟨⟨Z940,(R Z5338 u62 62),Z940,Z940⟩,⟨(R u65 Z1698 65),Z6150,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2723 53),Z7412,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4702 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1157,(R (R Z5550 u63 63) u106 106),Z1157,Z1157⟩,⟨Z1972,Z6610,Z1972,Z1972⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5010 u62 62) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5730 u62 62),Z1338,Z1338⟩,⟨(R Z2215 u47 47),Z6874,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3498⟩,⟨⟨(R u14 Z671 14),(R (R Z5176 u48 48) u62 62),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1544,(R (R Z5864 u56 56) u62 62),Z1544,Z1544⟩,⟨Z2493,Z7116,Z2493,Z2493⟩,Z3738⟩,⟨⟨(R u4 Z984 4),(R Z5393 u56 56),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z6306,Z1782,Z1782⟩,⟨(R u117 Z2748 117),Z7454,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4919 u62 62) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1184 32),Z5572,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2021 111),Z6733,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R Z540 u79 79),(R (R Z5034 u62 62) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1377,(R (R (R Z5773 u48 48) u63 63) u106 106),Z1377,Z1377⟩,⟨(R Z2290 u106 106),Z6909,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3566⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z5249,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1590,Z5998,Z1590,Z1590⟩,⟨Z2598,Z7163,Z2598,Z2598⟩,Z3806⟩,⟨⟨(R u53 Z1027 53),(R Z5444 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),Z6358,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z7510,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4582 u62 62) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R Z5487 u63 63),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6493,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2906 u128 128),Z7674,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4957 u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5671 u63 63) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z6787,Z2078,Z2078⟩,(R u111 Z3257 111)⟩,⟨⟨(R u68 Z587 68),(R Z5086 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5812 u56 56) u62 62),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2395 u106 106),Z6996,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3649⟩,⟨⟨Z901,(R (R Z5309 u56 56) u63 63),Z901,Z901⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6094,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u60 Z2675 60),Z7244,(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4666 u48 48) u62 62),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z5524,Z1126,Z1126⟩,⟨Z1954,Z6546,Z1954,Z1954⟩,⟨(R u121 Z2939 121),Z7737,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4977 u62 62) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1315,(R (R Z5692 u48 48) u63 63),Z1315,Z1315⟩,⟨Z2149,Z6833,Z2149,Z2149⟩,Z3424⟩,⟨⟨(R u14 (R u13 Z659 13) 14),(R (R Z5153 u56 56) u106 106),(R u14 (R u13 Z659 13) 14),(R u14 (R u13 Z659 13) 14)⟩,⟨(R u32 Z1502 32),(R (R Z5839 u48 48) u56 56),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7073,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3715⟩,⟨⟨Z961,Z5355,Z961,Z961⟩,⟨Z1720,Z6190,Z1720,Z1720⟩,⟨(R u53 Z2735 53),Z7424,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4182 u62 62)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4720 u56 56) u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,(R Z5557 u62 62),Z1163,Z1163⟩,⟨Z1976,Z6630,Z1976,Z1976⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u14 Z453 14),(R (R Z5015 u79 79) u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1346,(R (R Z5748 u56 56) u62 62),Z1346,Z1346⟩,⟨(R u111 Z2221 111),Z6886,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3527⟩,⟨⟨(R u13 Z707 13),(R (R Z5189 u56 56) u63 63),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5954,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7124,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3775⟩,⟨⟨(R u4 Z990 4),(R (R Z5399 u48 48) u56 56),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,Z6316,Z1813,Z1813⟩,⟨Z2753,Z7462,Z2753,Z2753⟩,(R Z4309 u63 63)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z4923 u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1212,(R Z5579 u62 62),Z1212,Z1212⟩,⟨(R (R Z2051 u48 48) u56 56),Z6738,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5038 u48 48) u56 56) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1386,(R (R Z5779 u56 56) u106 106),Z1386,Z1386⟩,⟨(R (R Z2294 u106 106) u124 124),Z6934,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3572⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5270 u48 48) u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6010,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2608,Z7190,Z2608,Z2608⟩,Z3833⟩,⟨⟨(R u117 Z1053 117),Z5448,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),Z6374,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z7567,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4416 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24274 ok24274)
