import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s40969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8560081961807954444302) (lf 90117)) (node (lf 10846892702916925472774) (lf 1026916381478387758) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97322144410151951708749891) (lf 1008900880974118956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510223393) (lf 8486529214475047567450) (lf 6510223393) (lf 6510223393))) (node (node (lf 1384601) (lf 3359035) (lf 1044919782925385754) (lf 1384601)) (node (lf 103915728511147) (lf 117656670568534) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214723) (lf 9371927869829187059758) (lf 5302214723) (lf 5302214723)) (node (lf 66527500738633) (lf 1022424877082640398) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3424615) (lf 7969849220534656024624) (lf 1204243)) (node (lf 97318323159184) (lf 11677925422) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535523155985) (lf 8412697184591615311930) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735087) (lf 1022424878559035428) (lf 8523735087) (lf 8523735087))) (node (node (lf 1270064576834265106) (lf 13825531982) (lf 140750642462788) (lf 1270064576834265106)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 9298140911126400680014) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089207) (lf 1044959920871243838) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204359) (lf 3293461) (lf 7969714097152671875092) (lf 1204359)) (node (lf 3825541159) (lf 981886982274367546) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 9371954890327439704108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 1135030259722092640) (lf 811043) (lf 811043))) (node (node (lf 13624270987) (lf 3260741) (lf 7674701306558673305632) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1035953267681312868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448843) (lf 8264979113515059462196) (lf 5436448843) (lf 5436448843)) (node (lf 1007725) (lf 1022425976996937748) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 3359091) (lf 140749300285488) (lf 46732801122323)) (node (lf 29140480991253) (lf 112162668904506) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 9298086866831360507980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 1022435873809694758) (lf 958547) (lf 958547))) (node (node (lf 10403111055) (lf 15301910628) (lf 10403111055) (lf 10403111055)) (node (lf 8389107771) (lf 15301738596) (lf 8389107771) (lf 8389107771)) (node (lf 119311374549144) (lf 117655261069396) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056411) (lf 1044959922079203408) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1351813) (lf 3326241) (lf 882786897133862932) (lf 1351813)) (node (lf 15637815465) (lf 1135019265209892940) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 8043618181331607306286) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 139646433427568) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1171471) (lf 3260753) (lf 1153049058693939232) (lf 1171471)) (node (lf 105015240155303) (lf 1144040758115811430) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 8486484157588052852788) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958059) (lf 124804636852246) (lf 1958059) (lf 1958059))) (node (node (lf 1253527) (lf 3391869) (lf 140749837156408) (lf 1253527)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 9298140910026889052236) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 140749300326448) (lf 2023603) (lf 2023603))) (node (node (lf 123156108083344) (lf 17046683653) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 783720898799976492) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389402715) (lf 126451354222676) (lf 8389402715) (lf 8389402715)) (node (lf 14093884496544902529118) (lf 666609716973174796) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598033) (lf 3522861) (lf 1153024868766679062) (lf 598033)) (node (lf 11745452171) (lf 117656804573268) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 8486430111093989425198) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 1022424876948422668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 3244381) (lf 1153025969352065062) (lf 2214731789)) (node (lf 3288719405) (lf 126455380754476) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 1144013269855305780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 846764697520144416) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959257) (lf 11677319173) (lf 7969930293024530235454) (lf 5972959257)) (node (lf 1107986675349635222) (lf 139651802185806) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511405016791359471638) (lf 1026933971449708622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564565) (lf 1022424880169648188) (lf 7852564565) (lf 7852564565))) (node (node (lf 95119098552483) (lf 94566926450732) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228358201) (lf 8043618180232095678508) (lf 4228358201) (lf 4228358201)) (node (lf 69825498701903) (lf 1008923971792142422) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249059040) (lf 1153025967607234572) (lf 17249059040) (lf 17249059040))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 855762000834707470) (lf 286727)) (node (lf 11342766243) (lf 1135002772535476270) (lf 11342766243) (lf 11342766243)) (node (lf 13624729795) (lf 1144008871808499756) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 9298194960918998990938) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1138699) (lf 3522875) (lf 7674638256163890004000) (lf 1138699)) (node (lf 103915460059277) (lf 1135024762768031830) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521035) (lf 9371954891426951331886) (lf 6107521035) (lf 6107521035)) (node (lf 108807456308923179341512744) (lf 124804099981326) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422773267) (lf 3309929) (lf 7674728336952530599984) (lf 3422773267)) (node (lf 3959840787) (lf 112162266251316) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 1008908578629353530) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 936838890701586468) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 1106004) (lf 1044943972181196870) (lf 12550627467)) (node (lf 105016045559963) (lf 126458467762266) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 1026933972792016974) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 1022431477776384068) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3227927) (lf 7231862348601457147924) (lf 1597579)) (node (lf 7046766629) (lf 1135009369605242938) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9298194935630231552044) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 9298194966416557129828) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3211591) (lf 882793494203629600) (lf 1155085)) (node (lf 34637904994343) (lf 125353386246244) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 8265060178308352278580) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 1044959918052671508) (lf 909387) (lf 909387))) (node (node (lf 10182981059645284720644) (lf 3539315) (lf 8560136028093227171896) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1026932871938080844) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 846773493613166640) (lf 974899) (lf 974899))) (node (node (lf 855771900466610318) (lf 15436144742) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4094074925) (lf 15435956326) (lf 4094074925) (lf 4094074925)) (node (lf 6376087627) (lf 1026940568519524436) (lf 6376087627) (lf 6376087627)) (node (lf 141304224719085) (lf 124809066037336) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 319495) (lf 3260709) (lf 972858889681436692) (lf 319495)) (node (lf 3020251171) (lf 113258623828046) (lf 3020251171) (lf 3020251171)) (node (lf 8486466154191170060422) (lf 837765195719196718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 127558583541864) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961593105863934074886) (lf 3359063) (lf 8560081973902582349860) (lf 9961593105863934074886)) (node (lf 131403519221903) (lf 139646903238776) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 1008905280094470196) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1663147) (lf 1022408385213284378) (lf 1663147) (lf 1663147))) (node (node (lf 14429642899) (lf 3539325) (lf 855787289602146364) (lf 14429642899)) (node (lf 12819308711) (lf 13691191372) (lf 12819308711) (lf 12819308711)) (node (lf 48933972254741) (lf 1026932872743518284) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 1022420481854636088) (lf 1859795) (lf 1859795))) (node (node (lf 11476967587) (lf 783720902088310828) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 8486285994806401679404) (lf 8523341871) (lf 8523341871)) (node (lf 6510256205) (lf 8053981268) (lf 6510256205) (lf 6510256205)) (node (lf 115457101795695841518534718) (lf 720652912501719052) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760605869320014184452) (lf 3309873) (lf 891795195900248086) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 126452763508820) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1026916379263664174) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 124803965763596) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3277151) (lf 7969822198936891752496) (lf 5436088337)) (node (lf 7583703085) (lf 139649520484396) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 927843783457488954) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1022425977802244128) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393367) (lf 12080021509) (lf 972881979425620030) (lf 12416393367)) (node (lf 8120639541) (lf 15301640276) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 1144027563506171982) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 1022431477239513148) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692565667) (lf 810743599364210734) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228325409) (lf 9297996777246626889772) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418639) (lf 1026938370838528086) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260675) (lf 891789698342109196) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 882783598598979598) (lf 286739)) (node (lf 11745419427) (lf 918833288956182580) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021443) (lf 9371909854331165917228) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709555343520) (lf 1135026961187274842) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 2885902347) (lf 3440961) (lf 1153018272367902752) (lf 2885902347)) (node (lf 103915728511117) (lf 1035947769988956250) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 9298194936729743179822) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 1022405086275698708) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 3457387) (lf 7969930285327948841008) (lf 14161191059)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 9298194943326812946490) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144045712428351662) (lf 140752723410980) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 120409073868939) (lf 14362402902) (lf 1044949469739335760) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 139652607492186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 9371981930616901648462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543862660726840) (lf 140752723673156) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 792714904586289172) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 963882479503720524) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 1135001672419835948) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1135032458745413732) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797121270329483268) (lf 3375433) (lf 7969930276531855818784) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 126452763590758) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 963869282075836468) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 1022407285433204758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 98966046916740) (lf 3424633) (lf 8560145035292481929272) (lf 98966046916740)) (node (lf 103916265447589) (lf 12483166266) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 1135019264605585484) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 855780694478536752) (lf 2023669) (lf 2023669))) (node (node (lf 104464343285902) (lf 1106032) (lf 104464343285902) (lf 104464343285902)) (node (lf 103916399665325) (lf 983152) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 1144034160575987796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975724) (lf 140754334449752) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1368199) (lf 3227943) (lf 1153049057888632852) (lf 1368199)) (node (lf 3959775267) (lf 1026933973664432206) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 8265060175009817395246) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022401787203895308) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13892706443) (lf 3211609) (lf 1153024869706203172) (lf 13892706443)) (node (lf 131404458745999) (lf 102266124582956) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232238784583) (lf 1026919678603984948) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 1022424877887946778) (lf 8389533805) (lf 8389533805))) (node (node (lf 1677910037) (lf 3441023) (lf 8560226102284798001212) (lf 1677910037)) (node (lf 16577405095) (lf 117661569302606) (lf 16577405095) (lf 16577405095)) (node (lf 1761367) (lf 1035940072535146572) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 972878681226281016) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 94566926155820) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 6862999537914772619308) (lf 17114325179) (lf 17114325179)) (node (lf 1567305452923551820) (lf 139646433427540) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 9445881521099734106302) (lf 7674638245168773726220) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646727) (lf 3473717) (lf 720660609083113498) (lf 1646727)) (node (lf 33538393350157) (lf 138547391594580) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 8265105211006091182126) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1022399588314824718) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456911) (lf 3514795) (lf 7010609521500759752752) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 113261375242286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 936862535504150670) (lf 102262098264122) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211047) (lf 124805307940896) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 12483338298) (lf 7674737355146901635140) (lf 14563877013)) (node (lf 12416622761) (lf 16912449620) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 8486466157483194499150) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 1044959920737026108) (lf 8523817079) (lf 8523817079))) (node (node (lf 125906229469349) (lf 927837189676056622) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094042145) (lf 918828889500385324) (lf 4094042145) (lf 4094042145)) (node (lf 6510338137) (lf 9298194958719975735382) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 140746884366348) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 5903633724897170210836) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1035926879402246196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9371927868729675431980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 9371972933313251541088) (lf 1859683) (lf 1859683))) (node (node (lf 11476770955) (lf 3359043) (lf 8560118000500578123808) (lf 11476770955)) (node (lf 130304812884109) (lf 1144034161046044762) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 1135002771931463726) (lf 14698504387) (lf 14698504387)) (node (lf 128108541313192) (lf 1022418280415428628) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12013756563) (lf 3441009) (lf 972874282844225584) (lf 12013756563)) (node (lf 12550824099) (lf 12080513076) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 8265069198701746569292) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 1022421580158320678) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12819112091) (lf 14630838362) (lf 140751984640088) (lf 12819112091)) (node (lf 9224227823600260169882) (lf 15033368672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 1144027563506466894) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007707) (lf 1044959921408114758) (lf 1007707) (lf 1007707)))) (node (node (node (lf 303109) (lf 3178785) (lf 1153022669609173012) (lf 303109)) (node (lf 11879653541) (lf 1035940073407561804) (lf 11879653541) (lf 11879653541)) (node (lf 127007083520195) (lf 8264952088618760306734) (lf 127007083520195) (lf 127007083520195)) (node (lf 134705812644037) (lf 1144040757645934694) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918813498284261508) (lf 3457359) (lf 972865486751203360) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 1135033558256893957) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 1144013269855010868) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 1022424877619511318) (lf 1941707) (lf 1941707))) (node (node (lf 10256777027746147745798) (lf 3539321) (lf 7969930289725995352120) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 113263388508236) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569923) (lf 9371909871923351961676) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1022435874480783408) (lf 2007219) (lf 2007219))) (node (node (lf 6509830161) (lf 16912449541) (lf 6509830161) (lf 6509830161)) (node (lf 103916332548268) (lf 17046683768) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126020317460381850) (lf 1035953265466703956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1139548161054703804) (lf 140753059471464) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 139269) (lf 3375405) (lf 8560009908611962896406) (lf 139269)) (node (lf 12550774955) (lf 1135020364721520718) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 927837186387722286) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 1022413881831981068) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3359067) (lf 1153049058962374692) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 117659287601196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534031) (lf 9371981916323250487348) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315693645) (lf 1022407286104293408) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797333) (lf 95666437472263) (lf 140750105591868) (lf 2214797333)) (node (lf 16577257623) (lf 126457662455886) (lf 16577257623) (lf 16577257623)) (node (lf 52232641470535) (lf 1135019264605814860) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 140749837197368) (lf 8121131061) (lf 8121131061))) (node (node (lf 88253503491431971867082756) (lf 1008900883457245228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 9371756731943835041836) (lf 1564847) (lf 1564847)) (node (lf 53332690034767) (lf 981902374027870294) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304359002337) (lf 1153022669072302092) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1646725) (lf 3227961) (lf 1153024869035114522) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 981902375571374166) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638143177) (lf 8265123225404600696878) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755017) (lf 1022408384407977998) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 3457381) (lf 7969840213335401267248) (lf 14026940557)) (node (lf 97318457409704) (lf 123156980039726) (lf 97318457409704) (lf 97318457409704)) (node (lf 1071970524325265550) (lf 8265105217603160948794) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 7969822190145161576596) (lf 13690830855) (lf 8560226106682844512324) (lf 7969822190145161576596)) (node (lf 34638710399027) (lf 125358687682646) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076770979996205891734) (lf 9371909873022863589454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1022424880303865918) (lf 8523800663) (lf 8523800663))) (node (node (lf 8412526037914533249156) (lf 963865986829303854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441185969645944864) (lf 927836088755142700) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690018337) (lf 1135024762164019286) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 1153009475066789902) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 1153018271159943182) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1035923580733145134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 1035922479140995116) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 9298185953719744233562) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1646745) (lf 3391803) (lf 1153049058291286042) (lf 1646745)) (node (lf 97318390292621) (lf 117656804786262) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107553867) (lf 8486511175887282241582) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738601) (lf 1022425976594284558) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3457383) (lf 855780692532379696) (lf 1543675923)) (node (lf 1466419) (lf 138550143057966) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 8486484160886587736122) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1022425978070679588) (lf 7449731119) (lf 7449731119))) (node (node (lf 1270064576834265098) (lf 688133) (lf 1153049061109858372) (lf 1270064576834265098)) (node (lf 94905178124558541550600218) (lf 139652339056726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 8412724217184495861838) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 140752723623998) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3326229) (lf 720657310548230164) (lf 1335431)) (node (lf 7046766631) (lf 1026922978548154426) (lf 7046766631) (lf 7046766631)) (node (lf 1026930679425286276) (lf 8486529189186280128556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 1144037459111051360) (lf 1876195) (lf 1876195))) (node (node (lf 11476885643) (lf 3293509) (lf 855771896439357472) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 125353251962980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 8486340042399976734772) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 1022431474555158548) (lf 893003) (lf 893003))) (node (node (lf 10182836929063844724740) (lf 3391859) (lf 1153049059767681072) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 113262180548666) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229322190992) (lf 963882476215369804) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958515) (lf 124805710594086) (lf 958515) (lf 958515))) (node (node (lf 12819062935) (lf 15301927012) (lf 12819062935) (lf 12819062935)) (node (lf 33539064504365) (lf 15301804132) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627905540248) (lf 117655797940308) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 140751447810128) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3178789) (lf 7674737328758622568468) (lf 1613957)) (node (lf 15637881001) (lf 1135019265344110668) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 8264979110216524578862) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 1144052852273938544) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9961448974183116652550) (lf 3342673) (lf 6936768495413189017636) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 138547391594608) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 9298140896832749518900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 1044959918186889238) (lf 1859787) (lf 1859787))) (node (node (lf 14429659287) (lf 3416479) (lf 1153049060304551992) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 125358016593996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 9298167931624653324364) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 140752723509296) (lf 2056419) (lf 2056419))) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 6107603021) (lf 126451891093588) (lf 6107603021) (lf 6107603021)) (node (lf 14093884496544902529086) (lf 675616916227932172) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335897) (lf 3359023) (lf 8560145016600784257046) (lf 335897)) (node (lf 12550758563) (lf 119855693643860) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 927837188266770478) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 1022425976460066828) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3277149) (lf 6936804530807277813808) (lf 3288473613)) (node (lf 62125695688749) (lf 11543642156) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 8265060181606887161914) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 1022420480244023328) (lf 16980484325) (lf 16980484325))) (node (node (lf 5973155865) (lf 11678031918) (lf 936853182406590526) (lf 5973155865)) (node (lf 1107989974287171734) (lf 14362001492) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038389123694614) (lf 1035941170838667342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 891816086956720188) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517145063587) (lf 1135001673023848492) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228358193) (lf 8264979109117012951084) (lf 4228358193) (lf 4228358193)) (node (lf 52232909938767) (lf 9298167937122211463254) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249042656) (lf 882782499087351820) (lf 17249042656) (lf 17249042656))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 1153025967741452302) (lf 155659)) (node (lf 11745435815) (lf 1135002771930857479) (lf 11745435815) (lf 11745435815)) (node (lf 14161600707) (lf 8265105209906579554348) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441441) (lf 9371981937213971415130) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1006739467) (lf 3350935) (lf 7969786161343779700768) (lf 1006739467)) (node (lf 103915728511141) (lf 1144031962022789206) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 8486529190285791756334) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1044959917650018318) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 3342697) (lf 8560172052492199690288) (lf 10134659219)) (node (lf 1482931) (lf 113261777895476) (lf 1482931) (lf 1482931)) (node (lf 62127843418129) (lf 9298167921729048674362) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 1022435873675477028) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698111115) (lf 14362001413) (lf 140750776680518) (lf 14698111115)) (node (lf 103916399648923) (lf 14630649946) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 9371972923417646891086) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164312) (lf 1022435875822960708) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335443) (lf 3277079) (lf 6936768486617095995412) (lf 1335443)) (node (lf 3825606697) (lf 927853682350473292) (lf 3825606697) (lf 3825606697)) (node (lf 56629748359235) (lf 9371981911925203976236) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3260743) (lf 8560172043696106668064) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 1135032459349426276) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448781) (lf 8412634130898297126964) (lf 5436448781) (lf 5436448781)) (node (lf 909355) (lf 140752723279892) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3252619) (lf 1153024871048380472) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 123157785346106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1035940071327039564) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1022420481317765168) (lf 811059) (lf 811059))) (node (node (lf 87971266216078) (lf 917509) (lf 87971266216078) (lf 87971266216078)) (node (lf 8389107765) (lf 15436021862) (lf 8389107765) (lf 8389107765)) (node (lf 6376087579) (lf 1035947767908483156) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719037) (lf 1044959922616074328) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 581639) (lf 3309861) (lf 1153040261795479572) (lf 581639)) (node (lf 3959791659) (lf 113255335444487) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489772093574) (lf 9297996778346138517550) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1022395190134030348) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3424599) (lf 1153018272636338212) (lf 11745239183)) (node (lf 105015105904807) (lf 1144052852743716988) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 1022413882771505178) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14429642899) (lf 3359103) (lf 1153025970828460092) (lf 14429642899)) (node (lf 12819308695) (lf 138552156323916) (lf 12819308695) (lf 12819308695)) (node (lf 7852433477) (lf 1026932873280389196) (lf 7852433477) (lf 7852433477)) (node (lf 1859763) (lf 1022424879901212728) (lf 1859763) (lf 1859763))) (node (node (lf 12013838499) (lf 810742499852582956) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 783720900679024684) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402709) (lf 138546787516500) (lf 8389402709) (lf 8389402709)) (node (lf 141304358953151) (lf 1153009474932572172) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1187975) (lf 3375413) (lf 1153035863883120662) (lf 1187975)) (node (lf 26941055131685) (lf 8926396500) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270279) (lf 95665028497454) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1044959917515800588) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3318163) (lf 828759094768107568) (lf 5436219409)) (node (lf 62125695672337) (lf 98967723868206) (lf 62125695672337) (lf 62125695672337)) (node (lf 113813078204559) (lf 8265069188806141919290) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 1022431475360464928) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877015) (lf 12080685108) (lf 1153040264614051902) (lf 14563877015)) (node (lf 8120639529) (lf 15435874388) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 8043744299713359953998) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 972880880249536572) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229436579) (lf 837765197128482862) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228259873) (lf 7600977387255553949740) (lf 4228259873) (lf 4228259873)) (node (lf 12913153249393756520526) (lf 9371972927815693402198) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293443) (lf 936825694615896076) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3260687) (lf 1153030365788028942) (lf 548883)) (node (lf 127005338427555) (lf 98964972666932) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042086981) (lf 8486484153190006341676) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589619360) (lf 8486529217773582450784) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 5033385995) (lf 3473729) (lf 7674674284960909033504) (lf 5033385995)) (node (lf 130304812916909) (lf 119855693824090) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198019) (lf 9371981913024715604014) (lf 13893198019) (lf 13893198019)) (node (lf 128108541542568) (lf 1022407285298987028) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10403111059) (lf 3285391) (lf 936845485825196080) (lf 10403111059)) (node (lf 1532083) (lf 123157382692916) (lf 1532083) (lf 1532083)) (node (lf 123709085573325) (lf 1135009369001164858) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 1022413883576811558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983751221386) (lf 14630469637) (lf 140751447769168) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 125359358771296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297584074776) (lf 1135020364117442638) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496542763149099064) (lf 1022431477910601798) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1089541) (lf 3195163) (lf 1153018271562596372) (lf 1089541)) (node (lf 11879653543) (lf 981896877879017548) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 1144008871808794668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 1144039658134372452) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835723) (lf 3375437) (lf 936836689732173856) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 126452897808486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1026919677798547508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1022408384944848918) (lf 1958125) (lf 1958125))) (node (node (lf 98966248267908) (lf 3449251) (lf 1153025970560024632) (lf 98966248267908)) (node (lf 103916265447573) (lf 12483231802) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 8486466156383682871372) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1022424879364341808) (lf 2056437) (lf 2056437))) (node (node (lf 104463940632718) (lf 983045) (lf 104463940632718) (lf 104463940632718)) (node (lf 139100906021045) (lf 16912449648) (lf 139100906021045) (lf 139100906021045)) (node (lf 137453652033738) (lf 1026943867054456916) (lf 137453652033738) (lf 137453652033738)) (node (lf 9445872513900345131196) (lf 127558583386206) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1630343) (lf 3260711) (lf 6493974572352735019030) (lf 1630343)) (node (lf 3959775243) (lf 1035941172919189582) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 8486421103894734667822) (lf 5436416071) (lf 5436416071)) (node (lf 108202919607636519910162470) (lf 1022405085738827788) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 13892968591) (lf 3227993) (lf 7674701308757696561188) (lf 13892968591)) (node (lf 7010555477762724118670) (lf 112161729380396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 1026919679140855860) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1022425977399590938) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797335) (lf 3473791) (lf 1153035866433257532) (lf 2214797335)) (node (lf 16577405079) (lf 119860592590926) (lf 16577405079) (lf 16577405079)) (node (lf 52232775721031) (lf 9298194953222417596492) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 1022435875017654328) (lf 8389599349) (lf 8389599349))) (node (node (lf 55528357404707) (lf 94563637493767) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819325103) (lf 810742496564248620) (lf 12819325103) (lf 12819325103)) (node (lf 1567320846489043020) (lf 1144052852273938516) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1153061709118619838) (lf 792710506539778060) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1187973) (lf 3522869) (lf 7010555466210603302938) (lf 1187973)) (node (lf 33538124849165) (lf 138547525812308) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 8486466139891008454702) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 1022401787338113038) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940559) (lf 3375461) (lf 7231970450385677025328) (lf 14026940559)) (node (lf 97318524526761) (lf 11677630510) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 102262635135034) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 1044959918857977888) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 12483354682) (lf 891820484667686980) (lf 12416458905)) (node (lf 12416622745) (lf 17046683732) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068102) (lf 963883577471844430) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 140750105632828) (lf 8121147495) (lf 8121147495))) (node (node (lf 125906229502117) (lf 95666437783598) (lf 125906229502117) (lf 125906229502117)) (node (lf 3825606689) (lf 9371864818334892130348) (lf 3825606689) (lf 3825606689)) (node (lf 6510338129) (lf 9371981935014948159574) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 1153049057351761932) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 7969669061156398088212) (lf 1335429)) (node (lf 1384489) (lf 98964972896308) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 8486511174787770613804) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1035951067114553440) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3178821) (lf 7674692299359418548256) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1144034161180262490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 9372080992216517935150) (lf 14698504331) (lf 14698504331)) (node (lf 128108407095464) (lf 846758100450377748) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14161240211) (lf 3457393) (lf 8560262124484747264048) (lf 14161240211)) (node (lf 12550824083) (lf 12080578612) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 8486430127586663841868) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488242360368) (lf 1022424878693253158) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805764239) (lf 15033171973) (lf 1153049062452035672) (lf 10805764239)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 123159866687688) (lf 981902372551442516) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007675) (lf 972891875365814352) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3211553) (lf 1153024868632461332) (lf 565253)) (node (lf 12416524453) (lf 1035940073541779532) (lf 12416524453) (lf 12416524453)) (node (lf 118211393167559) (lf 9297969756748374245422) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644005) (lf 1135033558257041510) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 1153040262600785952) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 1135033558861054054) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 1022425977131155478) (lf 1941675) (lf 1941675))) (node (node (lf 1252047977019793414) (lf 3187075) (lf 1153035866164822072) (lf 1252047977019793414)) (node (lf 6936804533563976614036) (lf 13690896460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 8265123241897275113548) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 96763667791920) (lf 2056439) (lf 2056439))) (node (node (lf 1297089471455625232) (lf 16912523388) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1135011022429913260) (lf 139654889193596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126020317460381850) (lf 125352379449428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089087) (lf 5903597691702104670220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204805) (lf 3391789) (lf 747680007824130070) (lf 204805)) (node (lf 11611234443) (lf 1144027563976278094) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 7896134300734210031662) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288199) (lf 846753702403866636) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731791) (lf 3391835) (lf 8560081975002093977638) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 119858310889516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 1135006070466281524) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 1022408385615937568) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410069) (lf 11543085061) (lf 1153049060572987452) (lf 3825410069)) (node (lf 855785096216887446) (lf 13825343566) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232641372183) (lf 1144026463994773580) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 140752723574840) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274378863047984037892) (lf 1026915281966759980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 7527109346167288709164) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 9298140915524447191126) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249059068) (lf 8560136003903971360780) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1253521) (lf 3277113) (lf 855768597904474138) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1026938371710943318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 8486484154289517969454) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 1022413881966198798) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 3539301) (lf 846773493277622320) (lf 11879587985)) (node (lf 797232803100295312) (lf 125356003328046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 8486466146488078221370) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 846766896543399972) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 13691314252) (lf 1153035866970128452) (lf 1269787)) (node (lf 34638710399003) (lf 126458199326806) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108004270018969750) (lf 8265123242996786741326) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798679) (lf 1022431477373730878) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412526040113556504708) (lf 981880385204600878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441185969377509408) (lf 9298086849239174463532) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 53332689952801) (lf 8486511200076538052698) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 7674584203072756809742) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 1153022669206519822) (lf 90119)) (node (lf 10847144904496058220550) (lf 95666438012974) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624713411) (lf 94565516869676) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 9371972930014716657754) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1646761) (lf 3440955) (lf 6789194540624220913696) (lf 1646761)) (node (lf 103915460059301) (lf 117655797940229) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214667) (lf 1008901981559586862) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642313) (lf 1022431474152505358) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3211625) (lf 8560145030894435418160) (lf 1812111379)) (node (lf 3959857203) (lf 139649654702126) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434513) (lf 9298140900131284402234) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 936838889090973732) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 1089620) (lf 7969930297422576746566) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 123159932829786) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 1008919573745631310) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023655) (lf 140754334236734) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204363) (lf 3162391) (lf 8560009907512451268628) (lf 1204363)) (node (lf 3288670245) (lf 102263507779642) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878448541828) (lf 9371972904725949218860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 9372081019704308629600) (lf 1892579) (lf 1892579))) (node (node (lf 13624369291) (lf 3342661) (lf 1153025968949411872) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 125353386180708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996941) (lf 9297996781644673400884) (lf 5167996941) (lf 5167996941)) (node (lf 892971) (lf 1022435872601735188) (lf 892971) (lf 892971))) (node (node (lf 10182981044251920580612) (lf 3424627) (lf 7674692312553558081592) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 12482936890) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229322158224) (lf 981896874993287244) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 1044959919260631078) (lf 974947) (lf 974947))) (node (node (lf 12819062927) (lf 15435874309) (lf 12819062927) (lf 12819062927)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (node (lf 123159866572952) (lf 1135024762163740756) (lf 123159866572952) (lf 123159866572952)) (node (lf 2072701) (lf 140752723771472) (lf 2072701) (lf 2072701)))) (node (node (node (lf 122887) (lf 3195173) (lf 8560181044298291658772) (lf 122887)) (node (lf 1400875) (lf 1144026464464650316) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 8412553062806469427246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 1144052852273938552) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9961593089371192508422) (lf 3424597) (lf 7010555471708161441828) (lf 9961593089371192508422)) (node (lf 131403519221927) (lf 139646903238768) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 8412724202890844700724) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859755) (lf 1022405086678351898) (lf 1859755) (lf 1859755))) (node (node (lf 14429659287) (lf 3441021) (lf 7674701321951836094524) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 126457528238156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385285) (lf 9371954907919625748556) (lf 5973385285) (lf 5973385285)) (node (lf 2056403) (lf 140754334122032) (lf 2056403) (lf 2056403))) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 8043564137036567134252) (lf 4228341807) (lf 4228341807)) (node (lf 8389353557) (lf 1135033558256894036) (lf 8389353557) (lf 8389353557)) (node (lf 14093884496544902398014) (lf 6493974566855176880140) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598041) (lf 3440943) (lf 1153025968278323222) (lf 598041)) (node (lf 12550758539) (lf 123154228576340) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877828) (lf 9298086850338686091310) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266394278) (lf 1022431474018287628) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3342685) (lf 7010591507102250238000) (lf 5435957261)) (node (lf 3288719377) (lf 11543707692) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 8412634134196832010298) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 1022421579755667488) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893333) (lf 11677319175) (lf 8560226103384309628990) (lf 10268893333)) (node (lf 1107989973884518550) (lf 14630469716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441748167) (lf 113257214541902) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 1022425979681292348) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905424130211) (lf 1135001673158066220) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228358177) (lf 8412553061706957799468) (lf 4228358177) (lf 4228358177)) (node (lf 69825364451415) (lf 9371954913417183887446) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1153029266142167052) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286731) (lf 3162383) (lf 7305793436785970806798) (lf 286731)) (node (lf 127005338443943) (lf 1144009971790233646) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161633475) (lf 8486466138791496826924) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 1135026961187209306) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1812045835) (lf 3375425) (lf 792721501656055840) (lf 1812045835)) (node (lf 97318390243469) (lf 1144031962157006934) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 9298185929530488422446) (lf 13758980291) (lf 13758980291)) (node (lf 108807751488355205353373736) (lf 140752723230734) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403094675) (lf 3359083) (lf 1153029268558086192) (lf 10403094675)) (node (lf 12550840499) (lf 12080283700) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 9371954898024021098554) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 124805576376356) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698373275) (lf 14362386518) (lf 972891875030270032) (lf 14698373275)) (node (lf 103916399583387) (lf 14630715482) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 1035941171509903438) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164280) (lf 124807723860036) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 3293463) (lf 7010555462912068419604) (lf 1597587)) (node (lf 7046832169) (lf 112159112200268) (lf 7046832169) (lf 7046832169)) (node (lf 56630151028807) (lf 1135001672419770412) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 1135032458745348196) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797105876965343236) (lf 3293511) (lf 1153029267484344352) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1144039658604183652) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167947789) (lf 8265069185507607035956) (lf 5167947789) (lf 5167947789)) (node (lf 811051) (lf 1022401787874983958) (lf 811051) (lf 811051))) (node (node (lf 83572884127876) (lf 3375481) (lf 7674701319752812838968) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 125356808634426) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 112157702914124) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 855780692867924016) (lf 679987) (lf 679987))) (node (node (lf 104464343318678) (lf 1089648) (lf 104464343318678) (lf 104464343318678)) (node (lf 8389107757) (lf 138553901154406) (lf 8389107757) (lf 8389107757)) (node (lf 6107586587) (lf 119854284357716) (lf 6107586587) (lf 6107586587)) (node (lf 141304224653501) (lf 140751984681048) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1171591) (lf 3162407) (lf 1044916484390502420) (lf 1171591)) (node (lf 3020251147) (lf 963883578881130574) (lf 3020251147) (lf 3020251147)) (node (lf 8486466157489704943750) (lf 7600977388355065577518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022398488668962828) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13892722831) (lf 3490135) (lf 7010591500505180471332) (lf 13892722831)) (node (lf 105015105904783) (lf 95669054717996) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139655) (lf 9371954894725486215220) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 846761398985261082) (lf 1941613) (lf 1941613))) (node (node (lf 1761431) (lf 3383707) (lf 1153029269363392572) (lf 1761431)) (node (lf 16577454265) (lf 139651667968076) (lf 16577454265) (lf 16577454265)) (node (lf 5704818709) (lf 9371972922318135263308) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 1022425979412856888) (lf 1728691) (lf 1728691))) (node (node (lf 11476983971) (lf 837764097616855084) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 9297942734051098345516) (lf 12819325103) (lf 12819325103)) (node (lf 8389402701) (lf 139646433362004) (lf 8389402701) (lf 8389402701)) (node (lf 141304358887615) (lf 6493992581253686394892) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1253511) (lf 3391797) (lf 1044917583902130198) (lf 1253511)) (node (lf 33538124898341) (lf 9060614228) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012103) (lf 95665565368366) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 140752723214348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956877) (lf 3342687) (lf 8560118009296671146032) (lf 9731956877)) (node (lf 7583703081) (lf 102266258800686) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 9298086856935755857978) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 972865487086747680) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780629) (lf 12080021511) (lf 1044939574134685758) (lf 10805780629)) (node (lf 8120639513) (lf 917588) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 8265105228598277226574) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908639412) (lf 103360737558588) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 99517413531813) (lf 837765197262700590) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094107697) (lf 918828887621337132) (lf 4094107697) (lf 4094107697)) (node (lf 12913288357932669026382) (lf 1035945569556414550) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326211) (lf 1153035863212032012) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 1153035863346249742) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1026919680013271092) (lf 15503515811) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 981879284283686956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589553824) (lf 1026943867859796064) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 9597722763) (lf 3522881) (lf 7969822190140798730272) (lf 9597722763)) (node (lf 130304007577741) (lf 119855693889626) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698537163) (lf 1135002771931398190) (lf 14698537163) (lf 14698537163)) (node (lf 1049465172316979368) (lf 1022408384810631188) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 3375473) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 1466531) (lf 125356405981236) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 1135009369001230394) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 846767996055027750) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797015) (lf 14630821978) (lf 1153049061915164752) (lf 10805797015)) (node (lf 9224227824150619963546) (lf 126458870415456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297449857048) (lf 1144027563506401358) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1024123) (lf 1022435875957178438) (lf 1024123) (lf 1024123)))) (node (node (node (lf 106501) (lf 3244315) (lf 7231952420594004721684) (lf 106501)) (node (lf 12416524455) (lf 1008918475643289676) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 7896017207143898185774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 9372081021903331885156) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552868493) (lf 3457357) (lf 8560226086891635212320) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 126452763656294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 98963563380788) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1022413882503069718) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 3473785) (lf 7969876246530466807864) (lf 1237015)) (node (lf 134702859493557) (lf 138550948364346) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134467) (lf 963882477960216652) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1022425978875985968) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 1089656) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 17046683760) (lf 139100906021037) (lf 139100906021037)) (node (lf 137453652033690) (lf 1035951066443415636) (lf 137453652033690) (lf 137453652033690)) (node (lf 1153060609606975676) (lf 17181728862) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 139271) (lf 3309863) (lf 7674566193072293806102) (lf 139271)) (node (lf 11745468587) (lf 113258624057422) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 918829989012013102) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 1022407284762116108) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7600842263877932630150) (lf 3277145) (lf 855774095462613028) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 113261241024556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 9371972909123995729972) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 124804905287706) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410071) (lf 3506559) (lf 972880879913992252) (lf 3825410071)) (node (lf 12013854871) (lf 123159127523406) (lf 12013854871) (lf 12013854871)) (node (lf 52232775720983) (lf 9371981929517390020684) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131109) (lf 124806918553656) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894308389) (lf 963864887183458348) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 8264952087519248678956) (lf 140200551866543) (lf 140200551866543)) (node (lf 1567320846488993868) (lf 8265123247394833252438) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 1153061709118554302) (lf 8560081960708442816524) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1253509) (lf 3178809) (lf 7969786158045244817434) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 139646903238740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335817) (lf 9298122879135705120814) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243913) (lf 1022405085873045518) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715085) (lf 3391845) (lf 7305757426680649449520) (lf 10805715085)) (node (lf 97318524526737) (lf 117659421818926) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071971074416656526) (lf 1135009369000935482) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211023) (lf 140752723378208) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563942553) (lf 13690830853) (lf 8560181070686570725444) (lf 14563942553)) (node (lf 101716906541208) (lf 119861129461846) (lf 101716906541208) (lf 101716906541208)) (node (lf 972895731106496662) (lf 963883578008715342) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 140752723607612) (lf 8121147479) (lf 8121147479))) (node (node (lf 6641602578041397330052) (lf 95666572001326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969646010416) (lf 927836086876094508) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6510338081) (lf 1135024762163953750) (lf 6510338081) (lf 6510338081)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 6493974571253223391252) (lf 1597573)) (node (lf 2751782949) (lf 98964972961844) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 1008900882047959084) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 9298194964217533874272) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3195205) (lf 8560136014899087638560) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 123154228772960) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 837768492375031860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909421) (lf 1022420479438716948) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 1153040263674527792) (lf 7748434236364146507923)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 927853680941187148) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312604388730732592) (lf 1022425978204897318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12819112087) (lf 15033475168) (lf 140753058463838) (lf 12819112087)) (node (lf 4094124085) (lf 139653010145376) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905540248) (lf 1026938369496236116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 1022435876628267088) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155205) (lf 3244321) (lf 855765299369590804) (lf 1155205)) (node (lf 15637749925) (lf 112159112429644) (lf 15637749925) (lf 15637749925)) (node (lf 118211393151171) (lf 837765193840148526) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 1144040757646000230) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891447050372) (lf 3211601) (lf 1044923081460269088) (lf 918828891447050372)) (node (lf 105015240155307) (lf 1135033558256893959) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886822541) (lf 9298122882434240004148) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958115) (lf 1022431474689376278) (lf 1958115) (lf 1958115))) (node (node (lf 1252047976952643590) (lf 3219847) (lf 972878680890736696) (lf 1252047976952643590)) (node (lf 9002857885867424759972) (lf 117661435084876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 8412697194487219961932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023651) (lf 124806381682736) (lf 2023651) (lf 2023651))) (node (node (lf 15100813465) (lf 16912449543) (lf 15100813465) (lf 15100813465)) (node (lf 138551150198964) (lf 6641611587432091074604) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510305365) (lf 1135032458745249876) (lf 6510305365) (lf 6510305365)) (node (lf 69826975096895) (lf 6493893502061884063756) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 204817) (lf 3440941) (lf 7969786155846221561878) (lf 204817)) (node (lf 11745452195) (lf 1144027564110495822) (lf 11745452195) (lf 11745452195)) (node (lf 7047028805) (lf 8043708253324154880046) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 1022420478901846028) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3490139) (lf 1153018272770555942) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 123156845821996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1144013269855240244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 1022413883174158368) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893717) (lf 11543814188) (lf 891817186132803646) (lf 5972893717)) (node (lf 1107989974287270054) (lf 13825409102) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038939215151174) (lf 963883575726997582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 855787289937690684) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274414891845003001860) (lf 1035922481221517356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 7600896322462261133356) (lf 2089151) (lf 2089151)) (node (lf 53332690001999) (lf 8412724221582542372950) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304291885280) (lf 1153024868095590412) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1384593) (lf 3309881) (lf 882790195668746266) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 1026938371845161046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 981880383795314734) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 1022418280012775438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3359079) (lf 8560136023695180660784) (lf 14027071633)) (node (lf 97318457409680) (lf 126455514972206) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750412365) (lf 9298122885732774887482) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 1022420480512458788) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738707979) (lf 13825515598) (lf 972885277960503364) (lf 50031738707979)) (node (lf 34638576115739) (lf 14362214486) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108003719927611542) (lf 8486484171881704013902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 124807321206846) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113757855876) (lf 1008901982968873006) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1441184869865881632) (lf 9371873825534146887724) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 6510288977) (lf 1008926170815397978) (lf 6510288977) (lf 6510288977)) (node (lf 3260681) (lf 1153012773601722382) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 1153024868229808142) (lf 155655)) (node (lf 10847144907794593103878) (lf 95666438078510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 1135001672419541036) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 1035947768579670106) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7379454317793767374980) (lf 3473723) (lf 6936768493214165762080) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 117656670634070) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521091) (lf 9298167915131978907694) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642281) (lf 1022435872199081998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812127763) (lf 3260777) (lf 1153025970023153712) (lf 1812127763)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (node (lf 62127843418185) (lf 8486511182484352008250) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 1022431475628900388) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 688135) (lf 1153035867104346182) (lf 14698111123)) (node (lf 105016045559979) (lf 125358956118106) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882121) (lf 9371954909019137376334) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023639) (lf 1022425980218163268) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335435) (lf 3211543) (lf 6493992585651732906004) (lf 1335435)) (node (lf 3825541157) (lf 102263507845178) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 1035922479812231212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 1035953266674679908) (lf 1859779) (lf 1859779))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7674728328156437577760) (lf 7453250302387237781643)) (node (lf 1433647) (lf 125353252028516) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 8043699249423435006004) (lf 5436448837) (lf 5436448837)) (node (lf 909411) (lf 124804502634516) (lf 909411) (lf 909411))) (node (node (lf 83418980840614172431630340) (lf 3473779) (lf 7969840217733447778360) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1008918473160163404) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 1022418282294476848) (lf 974931) (lf 974931))) (node (node (lf 12819030159) (lf 15435874311) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860077) (lf 139653278580836) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 1008926169741606996) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 140754334384208) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 188423) (lf 3227941) (lf 1153035863748902932) (lf 188423)) (node (lf 3154485291) (lf 113255335444485) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 8486340039101441851438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 138001326563388) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 7231916400593078714404) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 138547391594616) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 8486511179185817124916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056395) (lf 1022407285701640218) (lf 2056395) (lf 2056395))) (node (node (lf 1237139) (lf 3473789) (lf 7969849227131725791292) (lf 1237139)) (node (lf 12416606359) (lf 13691125836) (lf 12416606359) (lf 12416606359)) (node (lf 5973385237) (lf 8486529206778466173004) (lf 5973385237) (lf 5973385237)) (node (lf 2056371) (lf 846777891659677752) (lf 2056371) (lf 2056371))) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 8264925065921484406828) (lf 8523341883) (lf 8523341883)) (node (lf 8389353549) (lf 1144040757645852756) (lf 8389353549) (lf 8389353549)) (node (lf 14093884496544365527102) (lf 7674566187574735667212) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598057) (lf 3457327) (lf 1153029266813255702) (lf 598057)) (node (lf 6862972516324592599178) (lf 125353251864660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 981880382318870574) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 1022435872064864268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3244383) (lf 7674674293757002055728) (lf 3288604689)) (node (lf 7583703087) (lf 138550008840236) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9298077849736501100602) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 1022424878290599968) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 11678048302) (lf 1153035866567475262) (lf 10805780631)) (node (lf 1515577) (lf 15033172052) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1135020364117213262) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 936852083230507068) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499043) (lf 1144008872278605868) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228325425) (lf 8486340038001930223660) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 8486529212276024311894) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3211535) (lf 7674728318260832927758) (lf 548875)) (node (lf 15503532199) (lf 837768495663366196) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 140752589619408) (lf 1144034160576168026) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1812062219) (lf 3408193) (lf 8560081971703559094304) (lf 1812062219)) (node (lf 130304007577765) (lf 1026940570734198874) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 9371972905825460846638) (lf 14698520779) (lf 14698520779)) (node (lf 128108608659625) (lf 1022399588717477908) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013707411) (lf 3391851) (lf 1153030368069730352) (lf 12013707411)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 8486529196882861523002) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040714415) (lf 1044959919126413348) (lf 16040714415) (lf 16040714415))) (node (node (lf 120409073868947) (lf 14362001415) (lf 1153040265822011472) (lf 120409073868947)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 9298194954321929224270) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466033208) (lf 1044959921273897028) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597603) (lf 3326231) (lf 7674638249566820237332) (lf 1597603)) (node (lf 7046897705) (lf 963882479369502796) (lf 7046897705) (lf 7046897705)) (node (lf 56630687899719) (lf 1144008871808729132) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328208785445) (lf 1144039658134306916) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 891800693458386976) (lf 81000834017446539126980612)) (node (lf 34637770743823) (lf 1144039658738401380) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827885064449117683724) (lf 9298086853637220974644) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 614443) (lf 1022405086409916438) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 3408249) (lf 855785090578890808) (lf 810731505810817156)) (node (lf 99517816152213) (lf 126456320278586) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 112158239785036) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1022421580829409328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 104464343318670) (lf 917511) (lf 104464343318670) (lf 104464343318670)) (node (lf 68723570810925) (lf 139653412798566) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107521051) (lf 1135026961187029076) (lf 6107521051) (lf 6107521051)) (node (lf 139104664527037) (lf 140752723837016) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1237127) (lf 3211559) (lf 140747421237268) (lf 1237127)) (node (lf 3959808043) (lf 1008919575154917454) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 918829987132964910) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1022399588180606988) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11745222795) (lf 3178841) (lf 1153022670682914852) (lf 11745222795)) (node (lf 131403384938639) (lf 98967589650476) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 8486529193584326639668) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 1022421579353014298) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253401) (lf 3408255) (lf 1153030368875036732) (lf 1253401)) (node (lf 12416508055) (lf 13825114190) (lf 12416508055) (lf 12416508055)) (node (lf 102762974708232082422267924) (lf 1035940071998275660) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056518695862450) (lf 1022431476971077688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8338730055520019054755) (lf 927836090164428844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564859) (lf 9371729710346070769708) (lf 1564859) (lf 1564859)) (node (lf 8389304397) (lf 138546787582036) (lf 8389304397) (lf 8389304397)) (node (lf 1153061709118619886) (lf 7231916387398939181068) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1384583) (lf 3424565) (lf 1153049058022850582) (lf 1384583)) (node (lf 26941055082509) (lf 8926462036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 1135002771931168814) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1022398488803180558) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715087) (lf 3490145) (lf 1153022671488221232) (lf 10805715087)) (node (lf 7583703057) (lf 112161863598126) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656582) (lf 981886979388637242) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1957999) (lf 1022435873407041568) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 12080701492) (lf 140750239809598) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 983124) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 118211661586583) (lf 8412679181188222074958) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1044938474623098940) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 918829990421299246) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094107681) (lf 8265060173910305767468) (lf 4094107681) (lf 4094107681)) (node (lf 1843297) (lf 1035945570093285462) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 972854491634925580) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 140747018584078) (lf 1138821)) (node (lf 15503581351) (lf 1035926879268028468) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 9298140892434703007788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 9298185957018279116896) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 10403029131) (lf 3547567) (lf 828750298675085344) (lf 10403029131)) (node (lf 103915460010125) (lf 1135026961791287386) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 1144009971320356910) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 1022413882368851988) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 3408241) (lf 1153035865627951152) (lf 14161207443)) (node (lf 1466515) (lf 126455917625396) (lf 1466515) (lf 1466515)) (node (lf 123709085573265) (lf 927853679062138956) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 1022420480646676518) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805797007) (lf 14630469639) (lf 1044953867785846872) (lf 10805797007)) (node (lf 9224218816401005428890) (lf 15033303136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509769) (lf 1135020364117508174) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 124807858077766) (lf 1040507) (lf 1040507)))) (node (node (node (lf 172037) (lf 3277083) (lf 7969822183543728963604) (lf 172037)) (node (lf 15637749927) (lf 1026932874152804428) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 8043591159733843034158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1135033558256975974) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 774698310208405636) (lf 3440975) (lf 1153035864554209312) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 126452897874022) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 98964100251700) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 846759199962005526) (lf 2056429) (lf 2056429))) (node (node (lf 1252013892092182534) (lf 3506553) (lf 1153029269094957112) (lf 1252013892092182534)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1022431476434206768) (lf 2007251) (lf 2007251))) (node (node (lf 6509830169) (lf 1106040) (lf 6509830169) (lf 6509830169)) (node (lf 139100905971885) (lf 16912449656) (lf 139100905971885) (lf 139100905971885)) (node (lf 137453651968154) (lf 1135030259721961556) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153060609606910140) (lf 17181925470) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 204807) (lf 3326247) (lf 7969714098252183502870) (lf 204807)) (node (lf 11611234467) (lf 113258624122958) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 9298077843139431333934) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 1022408384273760268) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3342681) (lf 140748494979108) (lf 1187857)) (node (lf 8781442908838841073806) (lf 11543412780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534087) (lf 9298194940028278063156) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389501029) (lf 1044959918455324698) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893719) (lf 3539327) (lf 1153040264479834172) (lf 5972893719)) (node (lf 12819161239) (lf 125358150811726) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 112158240014412) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131093) (lf 1044959920468590648) (lf 8121131093) (lf 8121131093))) (node (node (lf 55528894341157) (lf 981879285692973100) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 8486313016404165951532) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 8486484176279750525014) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555360443678910) (lf 1153018271025725452) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384581) (lf 3211577) (lf 1153018271965249562) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 981902375437156438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 9371909855430677545006) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243881) (lf 1022407284896333838) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456909) (lf 3424613) (lf 7674692308155511570480) (lf 11879456909)) (node (lf 797232803100295312) (lf 119858445107246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416623758) (lf 8043744288718243676218) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584210991) (lf 1022408385884373028) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139161) (lf 13691297868) (lf 936856480941473860) (lf 14564139161)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068054) (lf 9298122896727891165262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800679) (lf 140754334220348) (lf 8523800679) (lf 8523800679))) (node (node (lf 8412490009117514285188) (lf 963865986695086126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441185969646010400) (lf 8265069181109560524844) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332690018385) (lf 1144031961552912470) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 7674566188674247294990) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 7674566191972782178324) (lf 1138823)) (node (lf 3288670247) (lf 102263507550266) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 9298167914032467279916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 9371981940512506298464) (lf 811075) (lf 811075))) (node (node (lf 11476787339) (lf 3227973) (lf 1153024869437767712) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1035953267547095140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8043618184630142189620) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 1022424877485293588) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3539313) (lf 1044931877553291312) (lf 1220629)) (node (lf 31339638579237) (lf 139650057355316) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 927853681478058060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 1022431475763118118) (lf 974965) (lf 974965))) (node (node (lf 12819112079) (lf 15033491552) (lf 12819112079) (lf 12819112079)) (node (lf 4094124077) (lf 126459138850916) (lf 4094124077) (lf 4094124077)) (node (lf 123159866687640) (lf 1035945568885194836) (lf 123159866687640) (lf 123159866687640)) (node (lf 2089211) (lf 124808529166416) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3277089) (lf 1153025968144105492) (lf 1220741)) (node (lf 12416589993) (lf 112159112495180) (lf 12416589993) (lf 12416589993)) (node (lf 127007486173379) (lf 7896044228741662457902) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705543946405) (lf 138546787582064) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828891648401540) (lf 3244369) (lf 140748226543648) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 9371909858729212428340) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958091) (lf 1022435872735952918) (lf 1958091) (lf 1958091))) (node (node (lf 118207768879251) (lf 3375485) (lf 1153040264211398712) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 119860458373196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 8486484170782192386124) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 1044959919931719728) (lf 2023635) (lf 2023635))) (node (node (lf 15100813457) (lf 16912539772) (lf 15100813457) (lf 15100813457)) (node (lf 138551150198956) (lf 6862972516317008347180) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510305357) (lf 1144039658134208596) (lf 6510305357) (lf 6510305357)) (node (lf 69826438225983) (lf 7674485122781442850828) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 335889) (lf 3457325) (lf 1153018271696814102) (lf 335889)) (node (lf 12550791339) (lf 117656670355540) (lf 12550791339) (lf 12550791339)) (node (lf 5973352521) (lf 8265069182209072152622) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 1022421578413490188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3195229) (lf 1153024869840420902) (lf 5435957263)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 1135006070466347060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 1022418281220735008) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825475609) (lf 11543830572) (lf 1153030369009254462) (lf 3825475609)) (node (lf 1107989974287270038) (lf 138552290541646) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038939215151126) (lf 981897974504915022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 882808887701962812) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414894044227608580) (lf 94566926385196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 7896044227642150830124) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 8486511197877514797142) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304291885280) (lf 855760901323079692) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1646737) (lf 3326265) (lf 1153035864151556122) (lf 1646737)) (node (lf 97318390292645) (lf 1035945570965700694) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 9298140893534214635566) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227529) (lf 846754801915494414) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027202705) (lf 3408231) (lf 1153024870511509552) (lf 14027202705)) (node (lf 97318457376912) (lf 11677859886) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434573) (lf 8265123232001670463546) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 1022421580024102948) (lf 8523735119) (lf 8523735119))) (node (node (lf 1270064574753816586) (lf 13825064967) (lf 8560262135479863541828) (lf 1270064574753816586)) (node (lf 94905178124558541550665770) (lf 14362280022) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 981897975981359182) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 138001460740158) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 1008901983103090734) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 981879282807242796) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 9298167939321234718810) (lf 6510288929) (lf 6510288929)) (node (lf 3293449) (lf 7674638246268285353998) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p40969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f40435321808e209c09c531f908a1fe298ec5c5170d1ff603487fd11a94c6e02682dc908f24ac4234aaf955a2abc043531981e6021a98bd1ab07e94c560bb8086a627179c6bb531182aa058c2af530f8a66102c222530d844a0762985c7a10e1612543eb873f0b654bfe3d085b70b6a1afc97f52a186360c6494752738f3e1c34950490d8f3e1df438287d0919724cc46546b18d621c54939890ca61303fc0435307912e2222481c91d12054c1617082b49297252c44087c38f2e1f0c394837ea60747ac49f53018e2e0b7c16a52ff8e7e1f5a97ec6b70d660f748cf52fb81fe149c97cc08506014bde3d187b30e720e42936c6d524d9494e30e9252a5eb1ddc37c87c0a5e71b0c3a485b8a5e310c432752ef8cda1c5a976c69325d708fc1ba52e9929a2232973c3ad25cb0b841fc52e3891612fa94ac473010d469e3d191a5072e469c18c831b25294b8641c8831927620c296fc7fd00d146963d186c904c609948d2487986de20f4495887890fb23ac43e52dd8a5e157a96dc7a307aa1f5296cc65f0d2d4b5e0a080868feb1fd442c52d58de61f02488c9110d614b4e3da87370b654a4e3bf87ce8b771e8c3a6831906364a4c2dd52d18a8e45a2967c18d12831e8c2da874d07311fbe3f78940a59b13fc38c52cb8626497a964c25f0d954b1e94786caa58b034c27a48d9929a23623e3c7970f8d06463d1826503220e5a961c44323454b0637f87c691df25044a1888e8fe31fc447751c58f46471295fc265031249fe1e7927ea57b16042af52bb8f460c4c1e783928b3f1b0495b459b8b36020c2cf52b9829a06b217ed24110c50be617e807d05f14ade3d183d1233d4ad63d183d10fad4ace3d1818d23714ac63c3814d06c94abe3c383648af705342bac57b0e7e15d2956c497092600c2955d25d25531e5c3bb86f90f85195630e8654a54f189438384430f0619a2952c48b24394a8e3ae8cb6a5430f543e8529f87b61f4294ec2370462190a94dc6250c52086294cc7f5121a1ac294bc6b1127e253448648dd8fe2237246dc94311b54a5624d9293893200c2948c259249b1e8c189924ca51f124424680308a47148c46d528d8e9e4a2e052840d023600c2944c3b50dd60a72943c2c105fd4a161748716a50749644a852818c4e18a4018527f8f460c4c1cc527d8ef217a43e048b5923a22d293dc6e90f6d49e64a08943122d49de8d48914a4eb1b5492a871710c649ce4a68914a43b1bb490e52718de649be3cb87c2a4db0ba438c526b8dca1b2a934c6230ece1b8c321526781a6499612f83d305b1498e27d80c109e5498631186e72439497e3c3814d06bd4976920894aa4b71d342be486590ca49664998900a4af093c1595255848e0b8c159490f921e1ac2929c4310ca9494627d8718a49f03dc17f524d879e0e42923c6bd0d66491a925c5330f0e05342be47c18f2e1f02924c4fb0e29491e3b38642a48b05dc1ba5243849e0b9c1595241929a24fa433c91d10cd48fe3cb824f07960ae43e4923d90ce24744a9523b821604ba3fec9130ff948e618b874f022e0d7a91bc403088d48d60288659058a08621a2c0410462071c0fc433b86761ce41a2523381f6070205bc03d052202da918c81b245f24f441d41838a6616d20c0c18300160602916c111021e1d3a915c30d072148a6185835ea3471e148d15227a44e4214117908ea44f08ac1169098a44b00fc0b78086a447189433086caa443071c0fb81f50ed60cfa855c1c703ed429e0298409091611121c7c6230c4e1082165c23304620a72133d0a72156116485a41cd85960e3c0e68266a14f118422e90a6a43f119c23484bea43b1e8c12c86caa4371c1c90cc48b0d95483e12a920ea42f003c000854d082948560288235010d04ae086812aa42704340b7812aa4230954376848f0d95483e38482d6a41b014c2368086a183430438990b6a4170a441805207807a481a904c2972409481e08683370255481601e80b6908b24f44225203801a00040ec86db03b948060078005000201a421987f7114f24ec45351ff8a32021a8fec79d0dc61d9c3d951fb88ee021a8fcc93f0fea2204490837f0d5a1cba8fbc69f0d4a1cbc1bf8925126622128fac10b026147463d091d0a3e701ec2ce51f18a5616042ae51ef8e1e13e28f6c187031600c28f5c94d110147a60d083648a471fbc4a7451d8a3a01fc29151e7829a06ca8f2c43d0061478e3cb83cb0e02093c3e391cd0705470e30d87630db6470a8f0c14d0aed477e0da80c1035d477618683428c83188c32051db8f0e1d3a8ecc7a1091e16e244ac95707f21fce3f98894a3af0c4c3a751d5883600c28e9c7a10a66474624a85b2a3771e848dd51cf8ebe1b7c1d787a6a3931e8c189839091071e5c8e487f5127e470444187ef129e1f143e3871f0d3a1e9a8e0c3810e4647028e6c94f2397250c44151c98f2e22044a583810e521f128e3c30506fd4716189825f0721470e0eb8634a3830e0c35287a6a37f11cc34c51bd901a24ec45d51bb892a46e629985baa36f1e5c38082470f8646d6358894f121f250c48751b38ea61b743d351b18b0a1dd48d7c75906d21e3a8d6c2e10e020f241fa87c3235722348d4c94d1295469e2dc874d072d46962dc85390a7600c28d1c6250e12085c33451a1881211328cfc7810fad1a4e03d808106011a4634880850d25) (q (ReplayFast.packedGroup 6 0x1a848fb494d8f2a47024a1c797235924f63bd92f092771e8496949338e0248fa498c61d270924ae3c391e092531e7c94f49278f464d4a490c79b238d24760238d86923718749a0491380a24cf2488c23f2651242e01c930c920f1bdc92a4133807a04ca47ec0f72415194e30e865287071e6c1c146318c3618c2091c0370245193e30e864e83b700e40ed41dd807207720ecc03903b1105e01d8416882b00ec20a441980761062057c035015d02ae01a80aa815b00d405640b1806a02c209cc047027104f6023813c8277011c09d4137808e04da093c037024d030e02280c2818f011406340c5808a0312064c0450191080e0248202840b0124102420180920802103c049040d04a601b812883bf00e40ef4125806e049221ac04b086910de02584368867012c21947c58f2e1f12328c61d0ca1216e4a1885a91eb250c47a47ff929a1ffa200c94d080123c64a688fc9193253446447e992261fa2450c9131141214e48988529093244c424480992262022460c913120d204e48988129157244c460489f922622aa44bc92b113d21464958850905324ac414481d92562072439c89710e5218644b8860919b23c446648c791e2231a484c91d122123de48e891a91db24cc498486f926621ba462c933118923ae49988f69117222c47648e591162392452c88b1149237e445890a91af222c46b48c39116230a457c88b115d22c6475890890d323ac434485591d62152425c8eb10951f9e49e87e6913b24f446f4899927a2272419c93d10651f9649d87e4909b24ec426472f92521cba400c9270e5d1ffe490872e88cb22c4232440191321002034c80100d11fe63ff80688fef1fe403447ed8fee01a200ac7ed00291fa63f480148fd71fac00a47e78fce0052960c79725810dfe3cd837e87031e6c1c043858f360e128d9c79523651f263cb87c88b631e642d846338c3618ca31ac61b0c694e0e0299382a61f014c98752db8e1a4b6a949c79f252548d61199234816f03dc05b529d8c464a7291dc03f247548de0299236a513096494452678e1e499a93dc79d24f549f637f927ca3731e848dc41838f42060a915c7a3245542ae11890aa839b028c0e65213807e484a095c03f0255481e0b79206a733025c904421980a20862224c05308911136029844c888f014c223444580a61112225c0530895468602991a08fa71e7c3e947d18f3e1f423eac79f0fa91f3e3cf87ce8faf1e7c3eb519f8f3e467a0fbc04103ed16de3d085b68b6b1e842da43998f460e622d9c7a10b6516e63d085b88f6b1e743da40bd807a02f205cc03d0171073e31481ce826300fc098412d807e04b206ac04d01a919a63128668a3eb00fc8fa40bb807a02ea05fc03d017d04be01f812ea72f00fc09946438c46190a323c6230c8d199e31286668ccb189433246638c4a198a0fac04103e907f602081fc83f301040fc41fb808207ea210c0430841107e021841e884b010c21244238086108a213c043084d0e463d1839087271e8c1c943958f460e521cbc7a3072d473e3ca91ce8c8b188c32246498c4619223dcc79d0f711ede3ce87b68f671e743d947b18f3a1ec2011c04100454bce3d092f2a537014494d438f80860e3a3f2c7e500294e569ca82e705d22f329cacc9505c230b29c9cc9905ce38fa9c8c4490c4e102c3a7538f8e9e04749c4538d8d8a0994131874f271714d429b8030a7131b1436180a725014e1e84f912b07e643fa24ec40d093a009429e53858df219429c1c409088d0af615e82bb06b94e06026805105ad4dfe36d81d704ed4df618983cf2561438631486c503f20a7a805d00b055643829bdc7010df2324299dc029092e4cea9bcc17503814d869b08b4a804701bc01181f8a6c32dc42e18b8e9113222444b9360a6ef46a44795375849e252e1e5870111031e544a547f58fea22029b9c75b0dae1e9e3ca87a6a6e30cac13b936f90e2217e48e885ea5d3434481d83272255218e9748862a6db46ac1fb51c7849e471a920c2810d95252e3d39241129522e648e88b8a6d70f241e389eaa6d317943e0536792924d963f983f4a5571e5495587a6a6b7075c9ad5363860a0caa9b0c95725514d7e19588f991f22474438535d84aa0a7a9adc7630c361b6c1708247075218cc13b935991ee24cc42e534985c24d229abc94d10c54d5610e8f249b6f36dc0345353857e0b1c1cc535180d236dc058534f84be0f3416e534d80e601dc17b534ba3d622329a4c247056524064808933116d4d1e189835ca68b00f402184c6a687247447c53418df2193a3fdc92b0ff601a2420c8c30376222c420531f80d24c7c0ec533f82d2021a99ec2c10431233e467882592762092994c1732651248e4a189230e5d4cce0dd922fa66620a2468c8d1103724f440d4db7a65e1fe26d3c5c11b6d34ee6d385cf1a7536de2e385c51a4d361e08181389adb35b42eb85d90bb635e26b6cd6d1b0e178c6f24d6d8bca179c6b64d7b9af617a46ea4d419a8248bc6a185c31b6d48be2de85bf1a6135066ff8d410b9236ba402d22f10094cee22484f8a673013c0288364a66f1d8c492c933124a1cba436c94310d94cd641c880d92762032469c8d3266724ac41e5313a6664c4c6ed53338bca17a46c05331917a4cbe49e8804a65b05341b0532b82ea4ca607d8086a64f013c0288360a64b0e9c1d289caa647) (ReplayFast.packedGroup 6 0x5226a448950aa9319f4aa3c6332a8b55043c655438cfa18c2aa0c8f5125d506e9a1941aaa7f46a4937553d8cda18c2a9dc8f70e2d54e68d487c0aa6f1d7c1d287a6aa6b49dc3e055338b962bca9fac6e727e94ffe3d193feaa6349dc38a413f8056009409f945caa5f0c9c0ec5439889211148539438822b045c08a874eaa5b122c3879502aa5722bc40b55298e120b52a93d51d0fd95496081812689931acc35f84c28983132435c84c0908303a4420850caa0311441ff81252a021052a91c16d02590b3e1679502aa431934101551f8dce190a90cc423083e1b9490c551d904a04da32dc65b0ad21122a8dc6bb0d921312a8cc337025d545e3b58648aa2b22bc41744f787fe1052278c4f109ed21a638287d685e31fe443482f0aa2703fc293551181f21492a87c08501021672a14c0812851543609b80110401542e0b981c0a9df1e04a77550982ea53fca83c07f0381541635986bf0989540e3769406aa03229441154ff82ea168aa7ed1eb29f722341fb54f98e264672a7bc803101a030aa7ac08500fa1492a79c10b025953c607d82ff01020702a77c3dd0fa553b607a9378a9d7115c3fd54e981fe149404282fea9cf1b443af83ab0f4d53963c087d90fa5496e3c3814d24b64ac2a71c7850e12085c33254e187fa1c5ca6fc8f71125537635c86c90539536e37594d98ed21ee21b1c4b309761b2a1adc3630e820d6aa6bc243282d53560ae810329a7155c09c54d19492179c531438b8232025c1c58192a99f240c40054cd82321d3aa65c10302495326185874e8397072c0fc54c78ad21682410c63d0d35202e032806100ce0764425882110165316091800b0155530e086812ca983197c34c54bf9096202aa5ed42d024952ee31e8422a973041409254b7902623a2a5ac097017152ce0928819104a2472a58c1dd295f0814a56c84d108552ae04580c5015a52a6997880ea94f1b9c36582870c855296091943b0271528e201841ea9430c5c01840c78116031aa37d46f102120d6083817f027220a441a46398c72108aa4fc17f1062200a3e1d1a923d61f0aa4ec88f111a472c8d487c2a9371d2c39e8360a9331e6ca4b8909110e254c3e154978e4a1caca4ad26f292747341bf5491892a16e28f2d38b28ba15cc0a491e4a91f08e40fc548da55a50e2a45c23b03ed4a5602192949bf718f42134db59bf636d42e08daa9bf7172c2e28dfaa91323b43c65487919a24da65bc7610ec61d5465b548597c60eb468554838eea16142eb855ca9031a74937547f8ffe24b2a1ad43507e951f63c6947b8e520dfaa3cc107026d51de06e80db211151d60b7833306e951ce04780c4a8e303a406f8ff4a8df20a409b5029806e00ec01c9028a8db1e14334546b8e02093c440546988be3e82a33c1c504093c867ca8f210c9a3eaaa32c547024936c6297852b1b61518e36f875d0f4d218e43183f4a8c3518467087651ba151863ab87591971517e445882ea8bb4e2c2bb52838eee4aa4941891aa8b71d342bb5459849e0ad2905c4672415515e12b86caa8ab1ddc95493a528a723b44a85451838a0762a27c28d03ed51361ce83a915a1512e21184bea89314ac49145638852158aa23c7a30626476aa22c171272d510e39c8396a88311f491f543f8626509aa1ec0f5017d50ee40d8826a8731c1c365543781da02faa1ac85b111d50ce189835ea86308a496f542f86260f441c954038db2500aa16c809103d50ae182839d070150a603d82fea84f0f34a12c25f0731508e3b887c4a8434e341c8541f8dd60ed43d94cd1842e0d923e8c78107a21f424a6c3a1129932d63b28cd1196950760bd8245072d506e0e88632a8331c1c3c184430cc5505e23c869aa82b075c3b1863299a31d8466854138e021f1aa08c7690f6524a63c0870d1251503e18a8218a81b0954150540b84aa0b62a04c76b0e9d501e12a86caa80b1c341ea87d6a807104c31a540183e60d0a9ffc30d271a48aa9c2c76b27094ff628993fb89164f4e38393d2a7f30254018433b83e60cea9fbc5830abd4fd60f98642a47f1c0c91f53f38cd619929f8c7fb10214fbe04293ed8102169295ec52b25794fae36482a0a7d319ac32153e780f6149a9f2c60d0c0e42e29ddc52b27754f8e0f986e70c914f861cf824b07054f7e38786caa7bb09641c853db861a1d3a9ecc25924554f5e04c9204a7ab123c2d953d3888613ba9e8c407083d4f3e3be87050f9d4f3636f83ad0f4d4f2e34e87c0a79319ac2148662a78f15fc3c5525da4ba1e9a9e2c1cb03e94f0e2018444a6071e9c9818380a7831c143be846b277f11e433153bd87360e429ddc5830ab94ee637187670f614ede3aa8630a76b24f49d9c78b276323c449653af8dca107432053ad86ce0cf29a8c6e326a14eae3f7892e8c2f145c30b53a982ee16929d3c2430d294e963aa866f0f194e8e1218698a7431fe442a8200a73f05bc097539d84be0e429cdc66f25a71b64969538583e60cf2910d22123394d4e3f3880ea6a31d9c32053418d721ec299ec6e90f614cee214864e83fb08e40fe532984821a52986c7570b121e2a978c5330b654b4e2098630a53f16143c5527584821a6292ac70b0f9d48fe123890889e31afc2785221a2821e248cc520b880611228fbc5830f15471e01a9350a1c3188c87051c1803e4cea8d6c2e324e9361e02092208d43))) (q (ReplayFast.packedGroup 6 0x560457c558f88861e0c2b95581894a55deac08b02a6d31de49b4418f95f62be42528b030da22bc4abb958f094a2c0caaa853315ea49f44a787ef0f4e253c0c783ab15d555de57d8af92aee2bcaad0caf30e6e2becabb8af8ab3f07fc9be559ba56606343648398ab2b19f43c55577894a2c0c2e285cf2aee2bdaac2c77116012beeac28afb0eee1de457e8af52b16566caca8af695f72bec58055538dd61ee2a99c6e90f712bee37995850f8254cc58189570fe62544476895311ee17bc3dd95550fc22bec1cd83b507662b3457582e90daa0da41fe87190c061e3a57dd1fd15f619f43b884a515f25554aa955858bbe561457a559b8a661894a2387832b362c14acec3d110d1566e2528af916022bcc2c4876915d655543b883690f1e24b48d492d515fd56660c68392ab2f140c24184dcab2b1294ac9caf92b2316f457955858bb6178457b8af10a665612ac7caf72b1b55c4579521b8c4a486aac5d5331605475e3d191d6ab132544ac3c8ed0f1555ce47f92590fde2544ab987a6ab0b0634a48558384320d72ac0c5c515e555ce1f0926eaa8f1b6c1b481d72a8d469e33686f12509063e3f795732aaa4f34566958115ea1de4186819112ce258c8d3818f2b022bd44a888ed15e6173c57795832a9a079c018853927a9560eaaa876b16022bec2c1878b0cfa2bfaac0c53315e6173cabbd3d515dd55ceaaa83b1279a2b32ab8c5c50b7a2be4ab7c4a51605554eaa9878aa9bb0f1c57687a9831a4aea2a0c78b2762193a188c311245a0d0a252d555094a1d9c3b48afb15e62bac58085412ade1f643d48b0515fe1dc437983690cfa1b3c3c68935268623dc31886330e2e1c54942840f0826074416f84fb159a2bbca6e84beaadf1504ab787b70dd62bfc56682f905d243faab7c4a50a821da457587b70dd60ea45664541894a2c043d5839b0ece2bec3b48aeb15e6150457683b5159a1b6cab78afe8a8355c4aaa854115fd217693785af8d560dfa2a0c3050f360da430d867d0d9e1e3449a892f268621b449186310a860cb2294c86f11da249419685410f1d12963ce9555160212943ec8b0515fe1dc4379852915ee16bc3dc839b2ae62bb41d983b515d62b341b4885d2aee19acabfd2852afb1e34abdc8ed1231217617486d506d21dc4abd885d112209dc1fa824507864b3aabdc3692aaa21bc476832b0f1a1e3c181867d0ce62bec57e86230f0a1d3c2998af30b062bd2ab9c39b0de61dc4aaa83c724de254c4a8894f10be21bc8e595730cd619f457d864303a24d8c57583b72af62b3435786a32af30ba413b536386d24d8aab9c95111da254c47b9555250a1e3456683692af116be37986cd0dd61b8cab98acd15f62bb4174824b073e19f41e387c3122a1c5a294c4a515fe1f645828b010f3a258c4b385a70b5e2bb4ab9957d0cd619f43398afb15fa188c320958107860c4c3c2874f080e14a4a1092bb023614f2294d57d0cd62c0425287d9160a2bfc2d78aed2ae619f457d86410c465604189879d0ce62bf43c2874f080e0f0cabf8acd05d21b5432181d10de61dc4aaa839b07662bac1b48529111e245c49783fd0e321e3c0da84fb0afe1842294c5290626258c4b388db10b609dc12286af073205ec0c4811b0b6200c42f2821526fa2bd2ac0c4a515fe55fc56682e916021f6458285af15da55cc379877124de255c3f987b907360ecc1fa836915d555fe58084a515fe1f6458285af15da55ccabf557d960212943ec8b0515fe16bc57695730de655f49428acd2aff0ed43dc52858daa4a12abec7712aaa258c4b38919122a23b48d4878d0f8249bc1b485e507862bac57a83b30f0e4ffaab9c6f30ee2555435d86cd0dd61b8c3d68acd15f60ba433e87171232245447591a90c6649bc0eb83c324562baa2d7c4a515fe1f6458286f316021dc41e3926f12a623dc2d786cd0dd61b8c5668afb05d219f438b45af894a1f645828b010ee22bfc37983c724de253c8e5895111da254c47b95550b5e19ac3c6836915d655cc3dc957baaf60edcaab5573894a2bfc3ec8b050de61a8c38b82e9159a0edc3dc45af894a1f645828b010ee22bfc37983c724de253c8e595730d5e1ee41cd85af070555ce25287d9160a2c043b88aff0de60f1c937894f23962544476886f2aaa1ee41cd957b04962b341db8aeb06d20c14195878d03a219f4ab9557b87360f1cab4837f0daa0c145669579876e2baaabbc1d103ae55ce3218afa894b2bfc3da933d15de1b4c1cd87b10dd61b8c5668afb2ade2bb43cd824b16022bec33e861b159a1b4cabb82e90d2255cc38b891710b6243c252827aaae31dccab88afcaadf2c0433e9555076655bc575891903ae23ac31955718ee255c2abbcacd05f20ba48915575a8a649baab9c6f32ae34f3c582556f85d21c5c37786f30fa22c12ab6c369060a248c497878c8c2f06fc30b556b88e6109a8aec43122b955a637983c72931559e1e3824b29295596218927d0bd2254c45c84dcaac74d2c1fa55618f3e1e04a64555f87ba1f5aaaec2e907e9556e37986d30a121c52aacc24b06fd5556aaa8b00aaaf092c56655558eae2bcaaa9c58915e554c637987710cfa54c493752e38a264b8a9d6c95312a24d0c47686330f1a07449d6555182f616da3a0c741067954eea9d8952aa9f123c0c685b6aa9b0c348ee833d02de04b2aa5c8f5122d) (q (ReplayFast.packedGroup 6 0x18a431386eb1c363b7cb1095eb26f207047a98083010205b40fc8e990846151cb038db29c37188c3128e1b0cde0da46624e1b86d2331a70ad3ed1dca586c1db86230c4a1bacaf9965f1de6385470d566188de58d270ad3ed0dd60edcaf9961b2cbe3bcc77286231c29597e311862504861a5c0418374a7db3b94b0d963d27d957f631186292bf94fb69f6965b1dca586c1db86eb2cbe59847ab83691625598611f947506ea3aa404181771f5658d47c7854916cd597e36286230c520a7cafe960ca7db596c772961b076a0edc148963d1e7e0fac7c093ed07b62e5c1738af8ac7b188cb1e8e158cde19cc70a563d8c46189470dce1b1c2521ae8f5886a9c3719f470d53ed8c4618945ca8b9316262e7459587730eaa0f1c1b494892551438601280b89dcb188c312963d1dca11d487093ed0d2d594e2738446aca318b4773561386d2584ab27c345293559260a981389143228441550e1876e188c314963d1dca11d4b0d85a5010207e40bb94450c4e108cb2786eb2c924384b038f4b1d3215345b456499d523e3cb119650a1c3189c31184230d86438426382912c9259741b49652acbb0fcc7995653aca20fcc74b56518a9a2c32b24c6231dce3a4476c95fb0c5a5922870d0e10a4d592e2e18b0c9dcb593cb1e961b076e188c3148ee50106021423b846f06ea07e49cb964b2ca61e24b2856598172590e012812e9dcb586c31186251dca1a442c496431f55595e2a68ea49dcb189c31184232c9e1bac1db963d21c2586c35e86c52cae01dc04096590b0a596cb2987892caa59342ff8ee71dbe485411f823b06963b6c76e8ed91dca0b5431682a918d1596e31186250d215966b0d86230c4a59643488faaacb3188c3128b6b0cde2da2b2bc6270c46108c312862903f21a5cb2b8f8b1e163eac3168b68acaf161431286230d2e594c3c496512caa0dd40b4964cacab188c3128d9f0cde3672b29c5ff1de559462ff8edeac9f1bac1db963d21c2586c31186250c52189caf993790382020c040816702da07e434b84232c9a592c2c285891b3e32c46ce866f2c45592eb258faaac9b1cf43a48576ac97188c7c58f0b1ea63a9431683272c931534659563dac360edc31186250c521bacb1e95f32c4257ac9bc81c1010602040b681f90d2e1b0c3118627084612fcb24964b1f163c2c7ce8ea5094e18b42a68d28ac971e242fe8f4eac933e842fe8faaac7f3ee47d787891eb558f6b1f963cac87590cb23c6230c4a59165d4866f1741590e31186252c8319cc33e8b9eac7f18042fa8f9eac7b3bac2f98ef0ac7718042ff8f9cac73188c314823d03f158de7c885491f5d58d6311862708454386039807d01f203fc870563385560bc2b18d1cb06fd25ae4b5896f010d58be4b18967010d58b62378420ac5708dc1ae53278e7a1d2c99355ef807e57bab14d6212bd6589e0e0808102ce589639e874b0c4a18a41af836107b20862b0dc6eb17320edc31186292c3657ccb1095eb038202040b681f91636189431186912c3e588e7878ea9064e3d5ab10c07300ea0702b0dd61b2c3f188c312961d97462ec43368baaac37189431186911de617d47d9561982de4e5ab0bc6230c4a2db4b0acb6b0cda2da2b09c6230c4a2c6458b866d1629584623780f90972149ab07c3cb11122482b06cf5707e63cfab05c6230c4e58262388422ac0f3be43168f4aac0b2e543368b96abe757cc0b980730381580e0bb8087047e08ec14f560181f2147aaffc18b030e4a02afec23b03f135ee3dd8d6d1af557ee76f8ed9064e3a42afcc7350dd61ec2afbcef51eb60fcc7a155f59f2e3ea42ab8ec0abe757aca8555f18e6a1ec2af7c10d2bdb025c94055eb80fa03ec07a90e0abd301f40e055e78e1a467aaf2c0ff0a49578e3b387b8abc31c2c8cf55df8de61dc493753f58ed64fd2aeec5e50bb633e267bccf70bbe33fa96cc46d25b11ff63fe8590abb71acc35d82d8abb31b9c32052d9846e4b62aebc4030845575645088d4aba705ac2b5857188d616822b7c56f0ae21d3a802d00307e64012ae8c83b1036048aae7c1c703e9573607b9204ab9708cc1208666a90714bca4155c986261e141af55c783f20d1411e8664ab8b0c641318390ab87192411e8640989b14242818c4cab831b9420d8648ab7f1bb415155438eaa550aadec0f5098956ee027804d036556e60c681912b6956de24785b6ab6b06348d2839883231d340c855b381f64de2ad8c52f0b6156be12195ad82e60dd2ad5c3c32b3554e6a9c892c831f063c57f54d987665362ad4c813106d569e1d9941091bb16c446e895524f9569692e87c0ab27564c57b493d8c3a24f2abbc5c915e5063e0c78b0507a255dcac68af70e7e1d340c78b050fae1b040c68398ab471c2c95a55a18fde539aaced3cd24f24a12abbcafb15ee55dc2528af915f65646ac88af6ab0b55ec38a50a1a11242841f39092ab031df4ace53b58dea187433993b4a9bb23c449f4afb831a16d22ddc94711ee1c520c8c5b9093616ea0c7c6f315f62be42528b030da256840c7958115ee1254ac281910e9a568a566c5330ae5064624a84a5160655540c8839b0f4e24fc8d4926f0786568c4b189670a7214ec0c6839904c609940184191892a1294581955512c6259c0c895a30a7214ec01894dd24de49741d583ad15d62b340f3954cab4706342dc558195f6) (ReplayFast.packedGroup 6 0x10cab6fc23d24195b761218374adb711d430485a2ad270434b4954eb809653aab6cc0190042021ab6bc017003e021ab6ad22d02595b4e22984d10a19531699794c4ada312b405656cf80f601fc2d256cd88ea03f428f56cb880a1082b64c00b01595b1e349825528515b16201920b088a5b0e383866481370564a5c40998132026c36556c189aa0312a5dc47329755afe15880c2ab9f08c4ae756bd89a60312b5dc2ab01855ae603e8085017600a420f5671806e59c2b5bc3ff0c9a10d2057c08b095202bab5ac0ed240913a601e80f5010d138e27184e90d955ace23a86070a4d5ac638587d6ad5f0e741e28920a6c31dd429587570f1e24b446485609b4f1d4c3d34d41878e092c3e14d3b876e536a692c407084917366d38d411a76172c2e68d249b4f369c6a044eda6c213b4b5785cf167d5abe5b284ed8b8a171c59d42c989d613b436542bf857e0b2436556ad820a5aae2a69500ad5304141938122ad4f09bc05754c1805e10fc10c427d8102020ca60427584ea1a9413e482188e62082b52c5ff0a8e234e0dd88d30b215a8e31d8344ad43071402487f70ff2211442a81d905c20802b4fc04908ae19343fc969d90aa0812b4dc07f00fa108c01781f8a86300e40ab804708c650c2b4cc153020e4ccc09b5697820a05742a388d1824a23442c8569580520352b49c171025947ce03f91f2ad2308740e281dcad1f090c11d8642ad1b054408194b2ad1750ec0925689837648c409251fb81fe47eab43c03b08b64b7ab42c08f01855a0e14e82a301ee02e2b40c5571d8523d647a88fe9e570fac1f28f2a85970b2c489835eac0b038405855ed903220c40bf4f49813a4a0277cd60517253a66a9895ec9d273a4c77c8f4906523a62b3fc0db1d0959f63898eeaacf73a7475756799d22057477756778ce636e2b3ac1512c53040c09b4d578e7a1d2c0cf819b06c934ae31296291a56104c6ab8d518cda3542b14c67d0cde353c2098dc0a6ab58a47c784591f413bde77b93551e1d59ce19494509d4b05840ac8ea4ace34b7c40f8124acdf010401e82a2acdb0384b35c08d015559a6b348f4907e23c9ab34c3ef07e63caaa47c6230c52523ab33c1710b495996096833eaa0f020ca8354f3867e0d7c74ec16529e53a4eb328e9d06463a4ab32c325064e3bf2b31d2df10f60dbab2fc16d01ea0702b2ac08103da4e5a771cedf1dc60fb476e438f8dd61cd41c787b8ac8f051c9404ef78452088c77b5633807600e4780562988c211747c4531f838a4c7ab0fc16f2985586e31186270849584e07080e91cc9531640d94c4abf3009409655f3806e00ec74f55eb858e0bfaa98c01f00d602e2a25ce151dad40a619b95fc9e9b025406a4f1387b20b726d9c7132c6536366c68f3f043e3c926c6c22d04463c4a694c1770a0311ac2d2438f8d7a1b0c36286230c4a189c37583b71b6617bc694838f0a0205dcafc86072cbe3d547d4837500de01dc10d823f046a580cb0c8d8d088e13d42118095097e02e26c6d0290d861af42778d8d006e3d340258e151de63e8479f815901ce114c750d2df107e06ea74ac82b027136363128ea91d463a5c74a87131d4213443268d8ca05338547d945018e6a1bac28087b09d1f3a842ab8e8e9f5301f403d83749efb0aac74545019a520edc3a486250c4e14047aa892b08913d56041808506e93d3e70a8ef29e9b38547cc4501876a36cc3ec83b71a52597c1c785010e7a1d242b9861109f6188c70a8fb31f32154c5bf8b79164e2e0c5be83c71d4f1b3ca984e158c461894af545018c461894af58faa871f34a46d985ef076a0edc35e86c30e92189431387350dd605cc70d8f4d2bf21f64b2f83751256021411f8235089213bc1c78f9d1f523eac79c8f211f2a1c4c2688d8c871f05cc1ba8627010a1b0c311944b0d7a1b0c313862502e60dd4042844909de597cafe838f2c323a9c70a85011962585c7cc4ea79f3e3e247c98fa10a8a154c6b4d6551a5532c626885531ab914063118627084a40a47538f971e1a057402585010aae3b040ce819b1efa3a242698ce9078e35a2280c45f1a4632c46ce8d5d03aa14043fe4e159c2a3d3c7c685491d4d3d3e268855316a1385675085491f0d34a66d987350dd638546948f4d8c161ec270dc60d0f6134a66948e15076e189431186911e9a386c7d54f4d9a5e189431186911c363aa42a38b6f1b930da45864d2f82da4e5a695c6230c4a37246dd866d1b8534a670a8db30d86188c31286eb1eb6183430586911e9e3d4c7ab95f31e9a3d2c25f85451a5e34ac3378d289e9b3d3c7a98f550e7a1af436187490c46189c2128423243e13147a684ef0ae60a4426885531e4e1c4c6b9560782ae1554467c139119e1642af9c6230c4e127c25384251e95385670a86230c4a1a447ab95ebac3e5904b2354f781b24b7a70ac3b71c3638529f6c10d0261386eb09961e9c2b596c7dc965b1de6057c6d985ef076e1bac3ec8e151c364fb4148960ca7db1b14134829f1cd6038401f923b1dae04ac086806d28524a041538089013a02aca7b8e8aa477038404680ab1dcb20140dd4e1b8c4618a41a281f9010248eca4d4e159de6188c3148e152c4607e411c960c9c2b188c3128b19162e2c5458f83f307d21bc495486cf2a7536ce9f686eb076e38546d996292cb63bca6d9ce1527da3b94b0d83b70c46)))) (q (q (ReplayFast.packedGroup 6 0x4348ee948b067d5996186954d03ee020411d9664afff090c236869a8e831cc43a057fd8616079cbf857fb842e1e14a71835d0cd60d9c3c657f98cd61c5abfbc25f24555fd6173953aafe719f4bb357f184ba08440e75303a6e624fc8f591a90eb61b5c98183830e521aac93757ef8dae1d6c31954818ee21d4c447888d0fde46a4a4087a6aecf1bdcbb357ed8b6a16dc29d97eb893600c2bf4c215039d5f9e29c84990b655f960f381ceafc71d2436551ff8a3647fabf0c6cf0cfa4d0c47b9543094e1c52befc74d0b655f76a9d877107da5f62bedc25905395f6633e97d7a912577abeac7550eb6373abe9c2430d3554ee37986cf2bbe19f4a9d57d1873a075caac886b26c55f3e1d482e1048e4dfabe6c70929c6085c3359300af6324fc35597b0af9709648e457c9a346538cbe3c46d08894bbe17392ee912b1c0417388950f8d2fb636c86db17d924ee3db86b9127555f6abe8716a5ef1bac12c92f6af8b514caef57c3875e091c17191cf26fe21844a4525da4ba49baaacc30507465562b3bc67d2ced5236312948ca8431e8ca1051b58f2e46d2aeac45b2ba95a260ac9688ad4b0584b52573388ce5ccab4fc2232d3d4ed63bd93b4aa8f1d8caa354a78c46529a9c6c7a327194e460299390af6b0e74bda576b8da25daabb3c6d12ecd35061cf8d40ade3041cb7845ed811e17b2450c45511415d163b89744ad7717d4b7355dd811e5aea9b0c58326c155960a981ba99ef577467b413f80ea04faa51c6ff2ac9525e23794a28d4f1a9ca4b51ad8dee46b26c3c2311b0d4c8e0279322ad53056cb54571981be5c62b53c0e32d4d5af606f96bcad83037cb6056b788ba5adaa04c6232811196611b8658ad8b119cb6254d382ae534a057c0df015d59ce10e96729d3300f474c57c182b20492a55c0d9295554861119520aa5f089ca9754c788f2531a9d2c7732749100630f8400ae1308f4b84578788da5e1abc1c23d2f05195e2368656aeb70eccbad56db82ea5b6a410c23d10415b3630496cca8a30874a2855438d9e550aa8cc16f2a3124f637d893c8cb711e432d463988e618e2063c0d9018d513e11c944ea8ef037ca3b547181d651c2498c777126124760a8891c92371ddc48d49138466244a099c16d026523f611f88fc95db063c57656b5812a5ad2bdfc16d2985575e23395d69e9b03b47a657bd87ba5782434c77d10d14f8e3b593e2a787119c9e1523788ce48da855c04121555eee38780d305b946d630e91b525515ee61ce82e72f695ede1e891c8a6c71d649b148d182ba2342bdac3c52ac65ababd9c1ff06b95ec68f5837eaf5f0f748cf5411876e5042bd6c78129995eae1a08e9d06c15ea61da9290af4f05ecadb57a592061942bd1c69d0d4a5252bd0c4790b495e7e24792f0af3b1cfc2dc5315847e4c52bcdc23903e95e6623b82410d355c9e20f972708455e5e22f80eb0fd95e5607c80beaf2711d42d0570988e65c22bc8c08500fe0bfabc7c04702ae1feabc6c08500fe0c02bc5c2230c5a5e260e281daaf0f197c22357858d7213d26fdc4731bf55e0e31e81f8a8cb04140ae946483db04b49cb80252db207b4902578181ee5d2a8ded1bd0a195dfe36086c909f15df607e81c0aef74cbcb9457798d661b0414e4405880a107abbbd73d170a2d942e58b8eaeeb03f49bc5773897252dabb8c0f301a95cc607c9730a3f709048fd576f814a028c365576d81fa149a32bc65709ca111ab7ec0f92df94c8e0b39322abab575420a53db8f464f6abb5c2e9279a5da693c8718aecf0b9c38b576588d2111abaad755083d0b6e4068825018a002c09b42d385b61b0416957638dee0ad2bb0c70b0e1a1c14630575f891e1ba42d9975d8e6e1ee2af1c6e32bc55d6e91587692eb31aec3dc575792ae1f1abaad51b24315d4e3d084bb012e4bcc04c5741ae8212faba8c1e9039d54f6367953cae9f05b409694c3022216e2ba6c0f52e97025c902573dae7a16f42e08b70ae931dec2c193b4ae8f1b44a9b57458ea65692053c25b014d5d0e5b385cf16814b46968903cae831bb490284c0a187075c8615629820658a2b9fc1990b6d5cf65cd85c516cd5b8622c83ff09a25b82a65c15129955cee96f973991aa164ab9bc4f1241652dc853870709e95cd620f94b7080a13bab99d3c308064862b98c4b901755cbe2d58b74ae5b1114b618448a99b046ca66572b89565ca60459728abd30204af4572981b202b2b93c6e50c855c962f985ab0bd55c8e0e28200ae430d8c05c571f8aa21682b8ec021003205c423a8086ae3711ac0435719811e5af2772cee501595c5e23484e7088952ce2a394b2ae2b127c28656fd897202e2152d6fd02450a6e14d86bb05495c4e0808136ae23154409c570faa2a10daa6ac7850d2d22862a483ff29aa228420c570d886e22bc4178138ae1705d427446598cb21a62b84c63d0d2d5756aea8590aba357440dd570782ee5b72b82c47308455c0e2368448ae0305dcb7fc4790b415bf6a8e8818adf703d405c56f981ea4812a04c30b281152de2018467083d17b606f84d50be616ac06294b70bd95bde07284a901595bd604680acadcf0564b7356f38efe5ac2b78c153266604e2b45c243010d58a60a8968b2c515bbe06c84a909aa52aab76c08b2dd7036406256e988d61112b73c1032d115b9604a80ed01715b8e1ff96e18ab6) (q (ReplayFast.packedGroup 6 0x2f3e1b3839b176a32fc3ba85830f1e24e43f98cdd036a0ff41748bce99bb2ed430884fb1af22ebc312878523ae33741c681852e963814206853d0a42101c2634cdda4fe06bc0d686c104ca0354273834f28d930be1e1935b0c0e182c66e9819185d3376189925f2702356c9338cdca7031a4cbc685a09ab7468cae995c8985f15fc18983c324be518465f87750f1e24d442f9381071a06146179461197e1dd43c7892d119224d447b82f90786356c7028691175e19cc87683eb213138163d186250f0a1c1c8eb840d0d95356e65f87751b621e8c92386250f0a57248eb8135081a14f42af86cb080e1bbc25f8d5b0cfa38142f18d8aa70349fc0d781ad0d821b2413281412ba61684277807f01a94d6ec0c83130786497c9ad943f176a06240c2825f28c24e040ca835f2b920d6c3b781ff1c554e061e186111c1e13ec1e1925f303e0b7cbcc95cd01fe538c180808500ee082c11c97bb06ba0d6cbf885210ede068494784c705ba103c3779380b03f37ac2c18b82a6b732fc2c1935b30330da458f535b85f243a464bcae905d20b8464b4cdd975e1dcc9ad4cd18f0a3342617ccdd185e38bcbe78c96afc738142e18d4ca6b7491c946ccdd185e38bc71c866f2a8d38aec118cd9185638ac33e95469bef0be465f85831bd74a341f383e9211532fe6fb8deb197e304463b867d26b55e6ebf185b2a7034e0448c871b0e3219f436a8c24a70323ac47695430f1a4b3e3398e2a814b029404b84c4a51b43a41f590948cbb4b3c32e95e29c1f013c02681b09b2b13fc87b465d8fb21b8c3b383c30f460ecc1da97351b2a097c0f2c31324fe19640c4865d0ede1e1c0f292671c1d491e5dc8baf28c260545c141e58dc61d9cae692473056573cbcd81e53031491e3718767248e0b14bc6802f039e570c20f81e5307d4a2e07f83008cbb188c38486cb25164e04180807300d6032c16e865d04264a329c0c68f0472190a206c40d0a794a2e31187090d964e0416a95cf0cba084c324874f00864a2ab9ac18d1283250436485b69ab74a146ad8bf309fe2ff26cac3b507661f6437187670c460f0c3d18d3924fe19643b787870f0a383c6ca973530221904ae1802f2e0611e4c0f84f0ae6b482cb9a84f108e2607e0cb86109b2b51846ca8bb8ae6b188cc0f86cb09165cd26cac7850f0e1dbc27d86070c1a138c6ca83530361607eb9b96b5032e5414308841f307a00bc94e4e0fa8c22ebc5c18bb5302a2ee232cd27f0312061418983b507661b8c3b386230f464ce48eb8659005e14f49588215303d34e618994610c461b043648263071a0994c08983930821dbc3c38785253a482cc1e983b1a7213bc27d860d035a0d4c5dc8d9585f22ebc6bc8cdd185e325c6fb836905c2160c8744d798ce61bc46ad891911da1e343c583690b0632fa6add2850e362f3e1738bce9a7360e494e983d3022010ca3095bb0062106c5dc8d390c1a148407981ae9a7356ec17c8611037e06f406a808703665a3c09a8d5b1c1634e46ca8e0f0bc637da69cd815197e304469c8d7906d20ba427f90e6b02b1bc433985832e921e2cc0a8bfc9c17382c6f985e31b2160ee0a3983b06b5521e7d480d49ab7610ca438d5b0b86383aa43c6731706160c6d8855f290e1e2ac21ce0b0b863552c20c04306261e8c99c91d7271a101c29e814724720d947d49215037a06b2c1fc30101fe541232ed5cf0cba190a923c7670dc660e493a979b248d570eae186990c81196637187673022010cc1c86230e9e533494584070d9614f4c1f835d2b9e1964923583f8ece1b8cc1c968f03ea0dd492381450cb20d92c1ec5a102d605dc1ad5839b02202142399838b0771cfcb0c835302394a7694e8218b07307d432152cfa59e60de1e187db306b4724360919eb0471dcc37886730ca24ec43c658218daa09eac0fc3132672188c8eb962b0a6a0104ae7803106ba0d940f29820ae4f00b4b9352cf8786607c12c92cf303e0ec4c1158338f3214b44915831a53a60be32191bf0c9160b6373828b3057190c324847324e9608e3ed83c310d21e0495b9405175a2ecc1e186e706261f6c3c098232c561d4412c927f030a04c437797bd16be2edc3398cc399866094173957099871dcc66183690f1a24d44818651127a07fc9be8ddab04b1dcc1e19571304a60a432881ff05620d741b2814103424bac8005829920624d43c68369163960961e1982506ba609e7aa93a2b04b1dcc1e181ff046e194434c890300fe3d5449a82ff06be1e2c3c681950a8e0fa480e562b8c86192423991bf274658aac11c1e903de08641ae8365304305041ba581f8fb60f0c434981f031a56ec1e095b90ed601e403b804300821a64323581f8fb60f0cac1581daaf61e2ac0dc081046a04b41a0581985ba605e0788300ae931d5cba45815aaf64a12ac1c8690f460c4c3c092b725fa5014360927f030a0f043b594092b0614f492f83310c86192423993a2ab071dac01784072a2e570c1989582b027034c0d751d583d64752c08c6492b8607d2c07c7710ef2368a962c70f2589603618694270312061494083d326fa497c3c38211066a4e2c9ed580b812e02f2c04d285300f4a6448a58058cfa1b3c9a1885f11ee550c13d84a90e39506e33e87550d9e54ecaef82df12a6506c14e5803873e2b5ab32c30d2cc960063b495c5061a4f641c99665acca) (ReplayFast.packedGroup 6 0xacc4328650a6771dcc339875730461e34bdc81ff126a4cec657584399ae5ee46484d979a2a344c652875706d2365c62586f707ba5ef44348ced1a225d243398773304633f43c6982983fe24d499dd25b12064cea6cbc7570e1a09541ef88690fae34443bf982319fa07fcba497bb19d932f63ec98290f3632f471f878107ba5ef497e9815233e21a46cb8c9927261bbc71d983f078a093c30e8e310d221b3c33692ef22da245c48a890f26ae136415a584190ce23dc159871727e707fc9f953018de219f436793a5304624d40ff88f7260132f63ec8cbd176560fe185876b03e658aa65ec7d9197960ee0ff836706b932f61ee830b10d25ef43ab8b5f175a5d2465e8b80b07318743b99832b06f19ac9fa57e5861e5f92c15c7050efa1992c14c7d91a2a344cc12c75707ba5ef4185886919da3444ba48cfd197b4ac492f81ff06ce608a294c7570a5132d665a8cbcb03f1bdcaf357e584ae5f92a30c6b90d920a8a607c48b28c12fee6078bfb2e9230a2c0cc041007a0a6ac0bd5412a85605638683db233d128e2518718af1b545cbc68642b0030e7c57353f78eea4fdabcec51908455e669f193f52f1b11cc20f57598a265a0e24584c4accb1bdc9425031a232151c81854018ed65002af3c4132199572648c88ed0f2555361d890c2a7030e6c8615135810201ec17b5037879e4f6205dc0f7017518c637089088b5308fc17b41e38c62078c1e885a8996b151c2a691348b53579c2d487d917660b9c58145a9996a16a281ad749175932f681a8545206d32be66d8cdf197a32bcba48cd68b530f442d450e584b20c341d883968b5316a49ec87d910d24394a14979125d649d49c0954d226143968728f552746553488250e5a7024392aa6cbb3176e19cc5d653d987624f62966c6f52599552633987168b530f442d454618a2613d22d4c5a9306950963648396a3931dac8e453bf87520da48715381963a0da45db4e2b890638aa839ce3f1c5b38b43378e369e6319f471d45a9a0e6063465a907307121f6417c93951e5a3cc4881886915ce2c0c5db8b8f175a16a45d98e2b848e1b5437b8e2aa51b0e6436086c92f3a1f5a2cfc3d10b3e0e62839c7d907820c34946939505f241cc1e88940a6b712d425e86caa0e71f645c783d7220616ac839528d87aa50920f1c1e32f522eea885c6cf2a9143de04c80b8a1eb5a0c04b82a2a19b1b3c33e9543218b552c38b502b89164b120f1c1e31775382e07b80be992f469493f41fd8d661afc25f41e5879a5f320f1c1e50c6207f40f190c305f1078e86281fd192e1da4b329533005e009c0158425017a55340f18ae9176a0ba45d38bb9169a19f4209910b1f9e1a6c25584772211325e9f68ae91c1640ac8618c96a05717bc815854d0a8e43cc87c95d70c0e182c23890f521f643dc843842708a613440ac849f108143160fe90c5061a1da4816d759072d07f61d9902d0d264bac946838915d22e9c58f8db103ae07f4866528da87e0be2816d0c507122ba45da93ed05d240b42a38ba7177236c4880867d21ca535c88252478dee1c5a862cae9176a0ba41e7927f04c62c7c0fd90c503ae2e9a8eacb4d0b862e420f2c1e52bc62eea8e4c6e50c82475432151c583d600c2861c3cd238939061e997f69c170ea458f4df78daa091c483827703fe0744bd541e583ca0ecc3ed4df380d2230c2864deb8c86191c23384030dca107a6d8cb1f06d22ee269cd02d0a8e440266ecbb91706330e3ba8bcf8b061e3a32ec2770cd6074432141e587821e8c3b386e30cba097c1e9973503c91976a3086e30ece18c41e797351a7219643b78787163e2ee41b4865d1eaa3ea4b47835106ea60f40de8cdc8cbb0be464b90e48c6318c432e87d9306d197631883c32f9618c432e9837078647145e74cbf8cfa4b3a619c053088200c2617c3a921852f3e1e191c904ca1b2436086bb06260e4cc0095c5031a06145e78cbf185e39047198c331c7a35e46704cbf8626497c9be8c8d846a0862617cc2f0e621ee2617ccbf0eea4a346d88cc328c20f0c64683670f1e30bc49681ff11920d9409a81a126c2157c21484f9302a382a646c3c306be0d740a08195043237dc04285a0979f1b0417c83c30f0a4ce4646925f179e2ee4661c583197d32363c28f551f525f4c3318665041e0d3c1ba8075037a00c40d8843f01a92f3e3c283c306be05040ca8deb0b4215c49df46318cba2f3c6f98631076209646468cb58e1a4ada646c3c310d20c4c3c097bd24fe467c9f6818d0dde323465a8e0d1c6e325471f8e2d0ee619bcc14982505521942646cbb7031a4fb41898757191a19f45d68cc316bd32363ab93ed1c06323471482e70ce66092318c781280a4e5418983c310d2467c97e86c10d7e1bbc1cc818d0c622eca715c673301118c65d287610c6219f43368e3a8c631b3c38b84ed123223ac318840f098e12fc07c974a9c0b42ac16a82dd0472605a6f9cbcf177535e6367866d234e552ca0a4bcf8cba0f0cb9a8bce91e323c448a4c2f9c56608c3ba8df2979f1f645dc87d907660ed43d687ab06260f0c61783671eaa4bb46bc8bcf02ee0dd42d08235256135e6189946104be499c6ad8baf0ee64a34c11924703fe4ac26adc2172a512f3e7d48f55062651843d18bcf0f0e4ac40a6892b267208d43a4837500ea06f49c68611035a06c40c484e301a9))) (q (ReplayFast.packedGroup 6 0x223c47b91cb0b5e1c5a612c11507762c7a608c115185a0eec3ed8b1f06d25ee42524bd9822a30b41dd87db03c60ba41738c1110ca129465f8bd918560ee41b483052bc621c46124cbf85ce129443282df0f3a0e3ca968b1f18ee22dc5c84c77afce5e7cbe48b6117065d245d748b7860a0da412a875727262d8443986f50906221445b8c77125e1e343b98baf2346085c9078d5b085203041e184e10b5650aa63bc30504aa31dc5d783d91ab532063ab8cc290e71d5c4394c778eae60e2438c75710e20cb42a3854d302e1e4a438c75710e1304617483bb15d20eec61681150fb61e74375838f182224e612a91d5183224e45a64c298dea329249cc6d310ca1d5c9c98b1f1b622d8418286f509fe1c5448c887390de23b419685470f2521c64388873268624e4aa185450f25306638784950d9530463ed82e709492fce2099542920f0e749b148fb812e064a430c423098104561dd87db0ed223eca9986e9185a47dc3ce81e3120e442c08a8bf28a7b085c1ae411584961b541cd8115272614f40e8827710c2247c94286f10dea2ebc5b094e310424b8a29ec30b2a2e190c1a0841d1d3a32fc34c820b09d30f641ad4115938e270c311839b0bde0d9c1b88373066230448ff95c12a2e190c20e866b237e1e1438491a328124cec60c86f516c2110cbaa8b830a7a5c042748583022a23f471d4c198daa1d5c94294e1123206d44768cdd0aca18425f9cc2d077647dc47d89072216092c3ed87692a660e6c374879b272a1b541858757174e186c6aa81d117e60d0474e8cbf175e1bc43b990cd3012151423d8cde97e72e9c1b393f321e62eba483c3bb0fb61da447d953307361ba424f8c2d23ee0c743ce8bf3183218ac483824b0daa2c141e286f7235a4a1448b891510b64d5c13d82772ec65ca4a5f9690920f188c12586d507360c2c33586730c8619049d781d10662106c13b885926ae2c145d783c5120e1e140ff83610cce15bcb964c1997e60eec61691f718520be43ed876911f654cc1cd86e9174e19f46a6957119025f9cbcf8c1918ee5c14211858308e2446a6a6c67d0c36092c36a879b0eae0f1437b90cd30124a142a2847b122e337c8e5947a97e70eec88548fb877630b48fb8c290fb623ec3d6876911f62fcc1cd91d515d25f9c36a824b2f1a01040e881eb04ee2164430891f1a9a4e4c38e87170dde1e744e38b4d09fe2d848e884950a765e6c1308030a72719ac3398fdba9c62eba6a6c24b0daa47ac3cd8b4d160a0f1437b837f0e321cac7ed4bf391f60e6c3b49393272a2ba45f98ba706161d5c6aa81d106823a7465f8baf0de21dcc8d390cd12321514ac34cbf8f0a085c1b04bf3a72a1d5c1b393f3175e1bc43b9957e91f70c2c3b487b92bc61acc35d8cbf067a07446a693951c0a0f0c3dc86cd0d72578c3ab8bf3073e092c47d82772fc621648f59551070535363dc86cd2bc61e6c3ab82f917e60e7c1258f2904ee2164430891f1aaa323c6a686f70e323f6e25092989aab19f447d4cbfabc61da41b38371197e4e549f9869117e60e7c87e830101fe03dc8a88fdb095635348798d54a7e7538cbff91a2a1e7469cabd93a4997f1ee435995e305f22fcc1cf8cbf21fa55aca6b90f30a8a43e265fc66b0cfa32fc64787850cca0f141a490f0a72b19aca718cbea7272d34582981f174d47de1dd91f6a67702946fc4c2b8cd619cca718c2aa13b0fb41f9909ca3ef0ba4885c7db1a762ba283ac70f09dd306624784c7097e03e4ba595b698235e7c247837106e60cc48ff95170c86131420e970109d218425f9c7572a66578c5f98c250b8619f42098c991832550c5fe934323a624d4608905d8eea47da71fc0e92de138ee82e908b20ea444407496989bf353340c94d9781021a6a47dc6d50c6623ec4758861123209dc35587169a2b217c13d4d11ab6e5f9c8f64cdf8cfa1e2c49a934311ee550c38e840f09f612fa66dc6d503ae19f488586330e524d7a66bc6cf0cfa1c52652c4ff0e29326637a867d0d9e104c27f8c3baa8630c6aa58714985b078c1dd8b36985334ec3ed4bfb873e558caac4bcd846a0b4a432c39d163d0eee0f187d918762f341dd88651a2a38fc66f8c31073a0ba41ee981505f232641e290f090cb21946898cdb06d260549ca97b5192921961dd83dd2f7a60548cf886905f24e54377886517d2329468883a906d219cc871982721f92f365e68d151c7e30c41cf82e907ba605417c8bfb19312f365e68d13185a0e7c1ee981505f24e545fd8c94979b1e041ee97bd25fa6054c12919f10d20be49ca86ef179a30a4648839f17f70f141df90f0979b1e6c30e867317f60f145e68c650daa092cc049749090611f463a8c7f2f3e315a5fdd39505f20c2c88286910ed658ac0f5929d06ba4ac41988bfb073e43c265ec6f710ce23dc48393f3250930ee3ec81e3197a365c3cd8c3b1c7e337c3b2830507ba60548cf886919324e4c3778e3b078a093cbdc96af0c3a0d9c443888510ce0acc0ff835b029a37e42958caf8ef6249261dc1e30fb232f46cb879b1876336c1b48305073a0f74c0a8869192a38dcb57861d0ee614a44424c3b83c61f6465e8d9707ba5ef4c0a919f10d21bbc432c86519ae0da4c2148658eae19cc3b98865187631941b4974930461e34c148c7490cb1dcc33983c5049e0b9c99d836706d232bc0a6835b03fe) (q (ReplayFast.packedGroup 6 0x173c5a3979f16f919762e28b8a814b0454052865d1665285e998850c93db6054580465d8b3e17145c641cda41613ba052c1150da24e54052836706d2285c4f681cd128e369c1cd8b2927aa1cfc3a6873707ba53cc58341cd8da2217c48188f714325e7c9ea95b70e6e1d3439f8749178a60540e688690fae0d7435981ff1472311c5f382e72fe65d9c1d682470cba343a0e6d815091e23dc481879f0eba1f345f08bbf187e4f344a288ed19862b34335867d188e311433286630dca19040e6973297c30f0c47b886710be5fccbb3866b17c2199465e81cd24d62f925f0d7670ce60b9c5f38ca3075a37da5e2d3d50e7e1d34376981507ba21a41ae81ff1472311c65197f3307e343a50cc8f7193e60546208bc52fe65d9cc1b8d0093db1b444f6894718e527b650b954f06d227b450c4a398de219cc3b98650943323dc50c8c0d11ee28643d297f307a221a46eb49ed93da251ca7049edaa9e23dc48189ed07a228e250bca17237d2f163c08be111ee2864c0a8d0318821c148794bc3a6862fca50bca1718a62f144a34acd8de219cc3b9864f250a1e2c66184290afe2b34c0a8bc2978b2f142cfc18d0b3d2f1647b86d114322f14606c3d110d2605463d4bc591ee0b9c37b871907a221a469f84ff0f025ac46be4a198de219ccbb39285302a2f1250bc3690da209649168947128a240c47b88ed181a30d41e893d910d2286450b95b8986b1d7437886730ee6193cbb3878b198610a42bf83d127b22b34c0a8c34959b1dfc5664c0d86d20f449ec85cf194d28e69ec8869198127b612c86d10de219cc3b986512ece1c5c0ff82df13da1c341ea82d493db30dc1c8c3d127b102969ca81150eba28e41c880a513da5e7c606894511da32048fb8bdf19f636c48624c0d8eba4f3456849ed8eba2f849e690c5128a0f0c47691f710d2340a052c3910eba2ca4bcf80a5128a23b464091f71c7633ea052d3d50a761d2439b95b70eba3034052957b190102963688da70736539cbf3848f0dda1e7c05292d726c61c14bcd950304b6095c4f689eb00614b5e36894e70dda1e7c17386f72fe65d9c38c866b09f64e4c2628705294e2cb2907cb29181b5e7c59340a58dda1bc433998230e2e1c540ff82df09f660640528973160e5f9401843918da21d741c88c0d078631cc4a3894511ee23b464091f72e6a0f0c43487a529ae5fcc6ebd8352b063802639d4bf1b4d3036368875d297e1e9c4a2894911da1fcc64091f718190e461c883c32e6a0f0c9ec886904b21d74a708945129223b43f98c8123ee535c6eb82a705ce0c4c2cf96f3241e06240da814d24be521c0d8439184b21bb4368879f0eba5014247979f07225e6c1cd87050e1a1e9c4a2894911da1fcc64091f725ae31caa02c75d29c225144a488ed0fe632048fb94052b02535aa70c2590da248b2862d3cd11de4312a6bcc7b29ae375a1c8c2590dda1e7c24793d52f361d343e6839094734e5408a8a39237d28ee8cf86bf25e128e63ae8a3b18a6251c4a2894911ee23b43f98c8123ee30341e1886914720f0c43486d12aba605495b8bc90dde5d8427f976a981b52fc1fa82e7181952fe1cd905c98a71d742e794be94771b443ae8259245a25144a488ed0fe647dca708c53280a0f0c51d4c5387a260544348c52a9c31d743688259245a251447691f71902251c47b9551078621a4a70955d878621a417386f70e3213fc3c092b72d621afc6be92b31ae155463688259245a1d744a288ed12921fcc8fb94052b025382aa5c6e70c895386c0a859f031a31eaa02c25925ad48b69168da6a37f173c5904c0da18a46fc1ea940510d21dfc6064a3b90d228e669f8a3b147256e2a6bc77f280952fe9e68ad2a8fb031499ad33503754ef60a98840a72b171408a4ee5811a03847724bbfb02a2efa9c9cd0f27ea328a9b7c10502b25742918d23103754d8ec0a8c46a67722fc44b8416a5af0b9c1fa922d87365eda907c3fb07fa0f0c9de51f78ce61dcc3c651d58dca19128dfd5811791167e189859ea21719ccbb350f39b6232f2862c3ad2ab941761e898349c770f744344db1878621a26aac2592f6d32be30e8cae99bf48b40984c7790aa1faa616c3152fe10eee24a85b6822b0eec08a8bb89823098412e803097b3125496249398ec21b4c86292d291f30f6466848b787b2497a439c3c5049e0e0a438c24f078a0fd4448888f11da472ca3e4865af4a24d231ac14d0355032e0d781ad01964b5a2d7c6e1073a1d5c0eb841326c623e431a43858afe24aa08ac3bb022a2ed20f1c5330e9d05e62cc8178822b045461683bb17b221946088b1f06d20c149c981e30d4a1aac38b88731231078e61681e307761f6c08a8c11163e0da4182886527260e141dc95e310e10e166168bd907761f6c08a893918222c7c1b4886527261e741c7952d18ee337c3b395e3070a05ec4328b9106d20c142d783c310e622dc448828b305a0ff4ae081b525725f221c2c305070a21cc4424cdf86d20c14432887190e22e9a2d7c3f50b5e223c3529630883700bc20d981099bb4bb4b4783752746356c0b4826104ba52846684cc38eae417265fc24b073a09dc9b79362985760749424c25ab9e1e14b6286669273045461683bb0fb61d5c0f18c2506d20e7449c83b92bc62ba466d8ba692730eec3ed879d185a045460886eb071e24e22d7c3f51126) (ReplayFast.packedGroup 6 0x320c0bd90e3110a23b47158c8119860da43398cc69c5732eca708c709bff0be48804dfd925e32023d9c7b329dd353667c8ceb2e92341a3d9c7b30836123c3ab87e30dd21da49788d3b0f720ecc6848cf917c6160c6158e3b1a0d34e63bf87d299ff160c8ab47b38f6653ba643c79f0e1a48423d9c7e30dd2106c3b487b91a76123c97887b3302a0be41ee8c79a842166c9858c79066634e4641c3c518e2317cba48869190531e6185878106ba48a474e8341038e42ac434929c8f671ecc438c7e329dd1ece20d848f25e234ec2cd8de1183a160cc0a8c8505f20f1417083dd2201106e3d9841b172e2e14b9e8757271a160cac0441b8f7621c449487b32f4a321c3d98b970eae106a3d9d7a50f7621c463c8cff1bfa24a4b9e86e92b4e1da462187b305ce0edc5f182f91e8224a4621879907ba5ef44868ceb1c56341a67fcdff1a9a33fa6fece211a12353637495a698f31eec43889292f4a31e46fe973d2ae24ee469d8add0dd20b9c5c995d11a9937f64948e21190a1ba43b483c50f660edc60e82f905c25e7263cc7bb10e224a4bd28dfd1bfe34ec63c82f928420f14bce57a58b8a2e12bcec3dd220d321e6658e2129c2321aae0c7692679560e1ce8b12a51b11c49dc8422a1c721cca158c3899bb23bc1fb4115822a0e6265fc3d7031a4a321c6c38d0d9532863958922978b33e45e28ca0982314e429d8c110d952fee09a95c090e30294b96887117f616243ab8cbf0b7a60545c58adb18562e243828b1115ee538495b8b28997f1f8c3cf838f0b7a2c445c58cbf15ee1c34a96940716a61234aa88b752f925d245c44cbfa9c25d545944bfb814a2e5c438972d014a1f8c3ab958308375e741bb83b92ba21ba45898add06d25ee436a82e917f6336c57c8cbf07862e4c0e887810ece106c66e86490c865ef4aa890e3083a5f2493a579d871e1e7c58983692f722be4386952d280e2d54246955116ee5f24ba48b94ab0721c405287e30eae560c2c1938ca8430ba41738bc6a71b26744cf8b1316562ddc3bf831307a25e3456e8cdb17261d9ca10938d0cb15e361da97caab071f8cac0c75716565d5456e8c2b2b022e52438c0a510e216f4ac18b8aab830d9c91455838b7a1f8c2c487571a762b6c6158e3b171153ce2188ba8854b040c0a882a4a9af5ef45914871814a57045cb887106ce1f8c3b487810616535c1ed94f324520d741cd83b71d3a07fc10b8add06822e5436a824b03a21bc433987730ca255e442d88fea9af0c2c1b38af9078a0b9cac182f907ba5d845bb859b29ad560e185878106ce1f8c3b483b72f1921c63f18d3b0f021d5c438981515f121c656e82e92ba221c43399583172937e6bb78df8ab830294ae0578d87ba53cabb0c3dd24bd57063f195c116555d5618983d12e670ed49ee572d814a58c4b79c5bd0b922cfab62d6cf26f158c65c285c3168157461cf8adcab830f5cbad558785c25ed2ac1c7052b053376b478cdd00da0dd266ed4a72d1e3d5466e83750c8605a4ae781f5062a0d92ac1c2e9078a0fd465e889299b70da466d4d97af4211e46cb557f826a0d9c9b0556b8e0a198aa03c6eb071e501a923c2e7248d558e1ee835caabb11c421354fd878a0e741b494fd2d5d4c863f38151264155463bf93f698571bc43398773185555263b386e30c9152fe17394bea9c30da4bdc54d78b064402a5fc6f70e31529e02180410c91336e1d48cdaa38b4714bc6548782d615f2a02c2e7259a5ef467553f78e1a0f7c3eb53a987ba05340d853959eaa4ea29c9c52b27ed4d8e24784c4870f0e1c62353318cd6330a996c259188d4b5e2e78b4ca4d723b46404d158dbe4f3417082471a2a251a0a5c14b0a6e0472916c7872659477e16f82a0a1e71cf418983cf24fe062499c8185250143163c3938c8b1b05a4975458b8b161634750502b81ce08b47504df7898a5e742634dd787b253ca6d8c6c30e9d35f693f8d3fa576045612c83c0814b04543d280a50fb5340e1ec97cc9a031c1c3314cfb82be3b92395c6ad0e560dfa660c7e51005329e44c88bc872b0e641ca830d0781328e3168416993f11847504a17815a118450b4c738b8a2e42629c25f188f063493f46418cd6103c3204c4188c214325dfc17b24fd2866289902a856f012402282b68d0f13ecbb540a5822a02943438a19078a605457f4a199762605457f824f0742173c32e8a19168e56dc0bd8383110a4c1c47689491902330c9b98bbf06d219ac5d093f5163127b638189088d0f0454052868718820f144f64c418eba0e8436887a712921fcc49f91eb128e219c1ee919f0dde27b4173887328b20fe40bd91de90a7214c41f4687822a1d7405283a10da21e9c4a288ed128e23dc34383c3078a3104c0a886915f931063788c408d0f045434380a48a7f1e2c29f95428d0f60543ae83a10da21e9c4a389030d0e0f74bde919f10d22bc43778afd0ce61dcc51c864f2e9207fc214925b15e9311633594e2988319cc8fb83e70e2d30fe0bd942a8d0f1d741d086d10f4e24fc8f5894711ee219c2e283a1049e0b9c37b887328b25d9c159837f011e1a1c3398307061205fc1028853106d30de02880530cd130d6100885310553036378954897cf07440e74acd86da3b92052c0a5159a2cc25f2c08504312f860bd92b8978b0da46404bbf8eba4f345714acd814a04542cf865c9433))))) (q (q (q (ReplayFast.packedGroup 6 0x2e524cfd8351bbd267656e85af077e2cac12583c70b3616bc1cd841b16822ddc2b086e10b060f645e3916b0f5a34fc3d0899d133e2d542b084950e1e30423d9cb9d0b5e0efc3b48d3f29de0f74bde87ad302a21a456687b318e20be42d78d3f078a31e464247b3883614743d98bf717dd1ece2cd8bd50f652b3656686c325e133fe1b48771301932ee3708bc69913529c8e247b38f6637fa638cd4d1a1130868e5872b121d307e3f187d2983b15f4235938297c70634a1292b293374db495447b385d232ea2d7c5af0f66266c56e83a916261da482e87b493372b742d78d3f0626266c1e19598933716bc4cd83cf0b36451c5eac58316ed266e69f85af062656ac69f85af0f6614cc3c391d717aa430c4cd85af1a7e1ecc5ea90c30f6a1da467b499b9a7e106c6448e251c3250d466647b397c6266c3d94be388362fbc2e78c1e8f6716bc8618d3f0eae2f543ee87b30ee22f8c2cd91570b06378c63883c90e024e325f1d0c317c51ece69f85af17aa1f743d98d1497ab0634a1747b38b5e2e741e896308b5f2cacae885af0a521ecc3dd8c1d2b4e2f5260ec5af0a520f1c3d987bb1a7e1f847ba91fd183a2b342cd91570b0637847d68ddc959b1e842998787159930766648fad1989302e020803f06852f1e37f847d29312b363b494c88f671ecc20d8ce30b9e342a3d9c5af0f6634fc20d8757078e14a460587710f662f1c3dd87dd22962b345f14bc797de307c60e86dd2e792b363b88acd0dc22f1a605c7bb0fba1dc43ab859b19fe607a5e3c7710f4214cc3c38c0b0de60ba4a9d938d178e50246654c0b9c424e3495586ff17524b0c6c24be38a661e1c0a6924b0aee34a423585a502ea44d49c34bc79c2e4e3495586ff1c264b0c6c14acd9a864e3438083d918a116be5668d3f0836302c5e38d451a1a30841cf87e123fa345470c8e250b5e33325e3cbe316560f141cf9815178d2f8e20d90f119c62f8c68482e9302a0be4bde851d1b2a33aa878c41b078a605417c8c51190a5ef4a108c5f0a3a3652605cc0b173938963d085330f0e35143b4830b28121d3c70c8627082610947b04c0b981657445954c0bb02a0f7468382f921e12fde2cd8c0b17ee30742c184ff22c12b365668e2510e2331c68656318fc634e2712ce25159a1ecc69f8c210fba322468a82e10a661e1c0a6924b21fe15dc89a85009c4b0f743d987e3229534562cd8cff1bc92b3656685cf302a3892566c7b308361d5c6718d451a862fbc9e6893f129247ac3f9981518a20f1468a82e110e62b3497355b587924cc2ad3c7690f69266e4cd8adc8f6b1f843da55038ed21ed2a42d5df26ee2fca8f3c3d923cd3ec606982d29f5b0ba4a9d4dfd8dba51aa69fc41b2c61341ea108c1d19770b8464247b38f6652125c9c0f52a15266e1d68b9a8e5f0634a1346598f2e1cba20dcb930cb2166c4cd98391976106c1e7978d0b062c4c56e8369172e44fc17492ed2239106e20d87e099ef1dc45898369302d32eebbb8c47031a34fa5c9c99b0cb2166c20d8757172637f43b88cbb078e0f242958583178a310c49a892f125a23dc3f791a9119249f4675848b0e1e3eb43ce940717c6341c3df8cf717b2342427d926c9a0f4bd42ae8d070852468a7d6c7dd1a163ebc7d893cd2a062f8a6fec99b0cb2166c20d8de5199a3434491c3050f360da43ba85830a561d5c640892f124632863f08fac97272e4c4cd95a69727266c32c841b0eae37946668d0d0a561dd41b4839d060a37f44ffc79b239632824cdc99b079e5d6cbce8b930792266c1e7830b2eee311c12f89ff13fa56d25c9c99b079e4f64bce830b0cb2166c20d87571726063495d83b30fba45ac2c1983730392e4e4cd83cf2eb65dda4cdd7f117251586ae886a70b0614ac3b887970eae266c57c8add049e1c044a182e124de1f0ca4e836d07f2254c4a8894f125a219c46589252396330c98282b3060e21cc06d969f2d3215825c9d79d17260f1c5954b93965619642cd979d3072160c20d87dd22d60f645c953318e0249ba5c9c5830eae2e6c57c83a1049e51ac38091570dae1f0c1df8b93125a4cc49fa4c11a5e630442dc58398cb22ddac1bc771128a24fc47691a9255249bc6ef8701306b31c4c14c3d92ff5609e37487e10f6160961188218997732ec2948cf8b03f37846f18c0b0de64e32c0ecde3279a302a8ebc6230ece475abffc6f30da24972ad3cb2b0a522c4a914c67d2a8615143c54659af3e196260dc3d9245119663c3841b0eae5ddc37497ff06262e5c3f095a7173a1dc40a6937d079e497c0ff978d06ce608c589981d079e5e3418990c304be334432c8c1b19b6384ac0ecb85303a2c4ac0bd817031d6076ab8981795ba60361d48942a86b0da41d497cf05c250d2bffd7772f3a2cac2948b132fe3106c3f095c0959b2b341fa57e38e720c0c3dc839b06fd5ed60d880d31e8114a61e387710f2e0da4182839d0d4e14a4356c8850d591cbe353872f124a4c1c356c95110b91a9e35686a6af4b19bc9d293b112615e7620d8b9cae7b1bcc92e5581836206b404e80d4a71b1b7c1d6925ca6176034720529d88e216927a0c5770aea14d42234e2b9e9a06aa663c3c7078a3222641c23305ed1ece1d0839f183d106e20d848f172e4bc43d983dd2f7a16dc434818d1a991ece20d848f0f662e5c97883dd2f7a560cc0a85b710d2) (q (ReplayFast.packedGroup 6 0xb9c923957d12320d9c92c893d2ec23692bd9c7312d621dac5b68b6f16d22d3c37a867d0da21d4439c873110d21f5c5b5870d0ee62bccbf982e7123255f492c83672f6628e2718c6730cda38c2c2dcd0519ea61662e18ce6b0af14fc68058558ee2360ac29c70b09dd61462358448b09f0b9c94c584d81f60c02b45c4772d15612e1b487590f19612624a9410b08f177cc22c77925a922561e48894b0871dc43e0457b84ba306221ec7f308770b9c1fc40a3829a1e1c38780d307b2479c0d88ca9087a0844105983f28ba15ec2bb80a308761d3416c891106bd60fe0ba808708d660e623a84f0887b0f6492d92b12f7610f41308c789953034c38780fd01f632a2c1bc2e7048e6082c1ac7d92679607e013802b03254c7e10e931eaa1b20a4428950cb03b022c061581785225e02c06c471008601340789314b0034474819854922195fd60b6812aafe30fac89957eb81ee0c0266eccdd26e55fa6052933cafab02943ee53df84be4f7abcecdb72cd95d0e47b88868007233c00187fcae7b040cb3856fb88fe2422b50d2692b9e1992671c62319c55a7e1eb95b89947117465152118f424842b18c3a1300130663d08c18abbb0f24bfa55d181ba577209fc06d027d37f63bc8dfca8071d84a0146558eee1952a03c79d280d43ce36290f2a5a71d8496955ab8ec25f5218ac3152fd1505636d9414a5ef0ed497b55998c1656caacac479274536163ec8d84aa4f0124a9353ad8eaa4eb2ac2c0392d41560e03e869aa6bf1b6ca0a81d726bd550636d866f282a55049d2556b82b259c26c2d5570f62361439886bf0f9d555e35986b90f9e1cfc2d9553788ea147aa52c24f2aad52863be956aa92b123c3748d84a8ff13ec26254359612170c588542f9702173c59e469f8d3e54daa12c6e3294d501633e9404a823034c8f754098cfa4174abd9404a6b31bc43399358a80b1bd42818714a7931bc438a539b8cfa2e9a9c3c08f10691fae45887eaa6b3561498653418c3651fc82e52cd82065292959c24f06fd4a6636992cc99af1bd42818cd6a3cb0e845dd4e1395d2388458f4dc18f06384a109cdad1b8229b46358a6b0bca034c6d087830886506433484f109f211dc11b82130a2e125c043859923c949ae1ce8b0c86570e741955229873a2c428f0c39d1639475e2818718a38b14243698718a28f1bcc38a46318dfe18c2467c157119d190638a8641095d44d630d86d921c543c635f84c6a1c71e6c380824f121141763aa95949f5b23b43564e258b922d1a6cac79d1b29388e24b84f49c431baca084e1f8e1e502a354c6a90b613866339893c9c2f0ddc1dc4e13888615f26ffc5b50b6e1cdc9a04dfd8dfe17a43e44de38e02378a6f2c25505ad0a3e30997930c2909fe13f828f0d95378e37f8c649bc3173c5a34c898ed632226eed7a324b93656387940684f3091c17182789b0b34fc3d84d838eae48a2097c12f010207e261dc67d187535363599505098e11bc2924d45847e48926a1c04f009a06a269fc7370b6534561278c428c6311f43184d0d8eae4e6a685c18d0322566a684c6730c9d34063b892d48a47148c9b44cf98ed20ecc9ff4cf78de64da2675d76f0325338e31286911f7133369ac937e99971e146804cc9812e5bea663d38b0af132b62c1852b0eae23144768cad0a9d33161e58701049e5252656c641198514fe33e86cf0ee21d5c4a989510a7e4d0c476831f8c660c7c3c6453f8cfa186c3b887970eae254c4a8934311da14fc4924ca9a58a1b2416c48f3a3d623ca638c1ff3045310e381847d253127b624189ec9873034c0d842a18d820a825e2d7e72fd616ca42ed1a923d621725cac66f1261195637c865492970e9c12586df12952c4e86195c5043126762bb8d290af9248e3ba85830a56232c476855d2792330a2b0c6cf1211106e2b0841b265a34fa20dc99d0ac234fc3d08b95124633e43ba8b131a161bac1c7841b1a1a2f1449691a924fa33acada8c4304aa306220dc9230836338c5ca899d178a24d447b98151886342436994049627106c49185cf19c5248e61c8b950b362c4c29489231bc930e65ca981518722c4c57c96af29c222149358de098730da4589c99d162530462bf8bf78f0e14cc8f04b9596562674ac18bf70f0e34fc299899d0eae2e541e18cc7078e0534666857706d24e541ad81ff042e387cc118e22972b2fdc60887871a7e26742b08c71071e2e5465485330f4230e4666824f0e021dc4937894f2396438c1bf817b060646ec3a78cad0ece2f1c36c8cc4972b15841c786eb1822267469f87a10836095460c851d172a32a62948b9c972b1f845ca83d922cd31e618a94a098e326741de8bf70fba30443c38d3f0a6626743ab914b07b205342bb939522560da461c8ccb1bfa3332608c99d083635142948ca897ef60544ce8b13172e538457c499d8ac234ec4ce4bef86165e649c29401005a0dcc096499d88362672441c3c711052f5697886bf25252e6e8ab915b0f1244aa2d7c6c90932126cb3780308ac32e6c2d7856107720c4c69f8b9d0e5e33da5cdcd3f0b5e15842cf83b8972b332427f8cac95bb517c2f5499f8efe1d3a2b0c5af083615841d9899dae862e6a3d9cd4110b115863d985af077e0c2c69f8acd133a2cac0bd8add078e1dc43ab93e1110a4c1c4768957255249bc380899f198619ac1e3856129c6) (ReplayFast.packedGroup 6 0xd9c1b682e503fe199c1b087db2ba64882491cc750b06248ca29989c89c362243b88a43078e508c4a888ed17da253c46d88c512a622e443389e50c62619c30d8769063a1d4439c87370e6205341c294530f161e3c33586810d060d9c1b6941906c2378c0ff8051042a0b945058a09313a31943318429088224cc63f852d3066120c183830909ba16c427080df02fa2ae2499c48f23da46e2172c3c71266495c02282e507da478c6628109011e1cb41838ab9957200dc01d854e95734b7c3fb881f192e1f9a15ccc5b3112290c1e3942312a223b4462895310ce27943b898670ed20c743a887390e6e1cc455e8ab917f637c40a68385192a1e2c3c783d90d021a0c1b3836d19224dec1b0824f03fe0acc15c82e507da4b7c3f691e3198a207c084808f0e5a0c1c3f28c978822048c2a74bfb8ed2316c55c8abd3112290c1e3942312a223b4465895310ce27943b8879730ce186c3a887390e6214ac6618bfb19024e4c49293110d021a0c1ec8367026a0c24648937b06c204dc12781ff10560acc17292de98b7622452183c72846254447689e50ee2619c3b487510e6e19bc3c58cc3070a2e02521c9e531121dc4c3387690ea21cdc5218c5b165e19bc97a895111da1e2c6618d8098b762243b483cf314a316c49691a91a0238da62dc76931120f3cc5289e50ee2619c3b58c951be2160c66194531c59290e4f298890ee21da4521942312a223b462d83cf17f62e0464ac7510e721cdc89a4c5bb1121dc4521942312a223b45f698670ed2312c5f9d5dd1a252fb63a887393051290e4f298890ee21da43a8873907860f245218c4b2ff6085c8d1892d256210a446493bb19f9290e398873907864ce41e489e531121dc43b498771412290c4a88bfb18ea342cab88c7e9487340464a49e5b112619c3b587690ea21ce439898611b963404a4495dd12a60d9c637890307b262841ae463198b662243b8879730ce1da439c87371ab262c4397818d21ca52446f187c112a62fb44f286311486290464b46318ee2378c3e0895326861e5c30d8bf32882319462382450c6127960c690e513c6279464b54418f2e091c3188d9297db186c6988c6f17da301ca208d669ab3316c3b498a91ab2616a6c0c57f125633f26acc76918b6619cc4498a931560f1c6c083d93166356462b58b38ee21f144a9934317e6170c7064d81b1121dc43e2895111da316cc3387690ea21ce439b98a517f662ccbfd8d811a6e44d692f8367070a1e3a6c0c7c512a64d0c96985c30cd6376c63f9419226a11f46c058b39aa6170c70458abb152622462d877130ce186c3b487510e7234c467a8daf0db211fc1e387c512a6254487188ed316962a662d876931662dc4c4483c731521dc43e285a718b6619c3b487313156316cc5bc769169562a6c4487710f8a254447689531206316cc338769316e62e469098a91aa619bc48d84310852492c69b58a98ed2316c2d3988930ce3564c3f98a8b17362243b887c512a6254447698b718b61da45af988930ce1dc43e2895326864b4c5f986d918b6186c23e90e331721da458158b98cd662243b5876929c638b2c5bcc5b31121dc4c33861b0ed21d4439c8d311ace1b6423e90e3316b31bc1ec98a52ff63712c59c769166a316ec4498673162626c62d8c61a37e2c9262dd8890ee21ce439b87310e5e0634a4898b3128a24fc8d492f50f821f14ada86ef0dfe0f0c6308c592b36248c62d58b3831a619c9b9839b257562c63b484ecb1371dc41d0989ab15f17245a558ad8b12106ac55c953268625445f98d0d1c1a38dc8e98707124637d26acd5dd1ab162a64a888ed12a64d0c64a8c7f0cfa2fcc6618c572f3e31d2c53cc6518ea4ff46485855b0aa3402c52d2f5307725445cac8ed24b26224c3387390e622e54c1d93a497f762242c1852b17f5628e37684beb1374dcc49f91a9313562860ff8217172a3712c4fc6f30e0231aaa29c7711a02514c82e589d8e123252c4dc3c70f8962662e58b6ea8270f24a0958978ef22dfac4ac3a1166551ee2e28b6e8d571f1c3e286ab28f513ae36484eb05b9624e16f82d8b123093c4f6588f8e6e1cc42be588d8bce4b02c44d88916dd622e39b91d0b11362245c6988b0e6e173c9ea8b48b1171da45db588996de1da42e28bb6b10f1bcc3e358858fc649ca17ec24f07420b9c9b982fd056945e63369178b1075e4407f8520b10319b49e4587f8ed60f649f9853c8cff0b9c37b87950d9e186c1d083c5049e4dcc4a3893f1292219c47b890923d61fcc92b9459297e491c43983f507f2088c06f84cf0cfe51cc0af93f0b0fb02943f15867b0ce1dac5b4587b928a23b44a389030ee61d4439c87310ca260ec3c65867b0ce1dac98e98670b9e1dac39b93d5168561e60a68dc0b0ef0f3486183350a7b1ce4398853cb0eb3344ae991a2b0e71cdc49558718096012432a586f8b96106aa40d48107ed61b63b993b3126161ae21481ff0ca92fee3a88731119623b42af8bfb0f1d61a6ada91cd10e5619e3b587691749619637f85e70f811f4e1eb87d2b0c70294a77585592a625449a188ed30a94336367867d219952263b894891a01433638b90cd12321514476905cb0c3372c6e7867d1b79617e4a388f72ecd61763dd8769014a5ecc6e587691b9e1dac6de867d0d9e1cc4b588d670dea1d4439c88690fae3714386877318de))) (q (ReplayFast.packedGroup 6 0xf248db97e517d10b9600c873704260ae49ea85e90ed250bcc4487710dfe0f1c937895111da254c9a180190e6e084c9ea879730ce186c3b482e5316e1b6464c847d25a6500c87189090cd607441228be30ed632425f1c0190316061cc4487710ed21cc4c4e866331121da45f68315141230ca4fac77113e92e5600c873704264f543b48be30b9e2e525f1d88b16712e568e88b5e94db173c9ea8b2089c319bc48d4379a4924b12172d88930ce19bc3b887510e6e1cc4270401985ca0064c3386d731120de453687510e6e0e14398814d0afa10a42a08b950ee20e841e3937526e649744a286ff11da1dac62e4b958e621cdc0a6857d00a61d446e08a9101460e849ba8c7a94db00642e282128ed70f6464a43798032084c2e283790ed6622400c98670dae0b943b887511ad61bfc534c3a1078e49723b5c2b90bca17a45a94379b1120064109986f06f2622400c82e50426619c3a88a190ed60e849b989472686282cc4498671a6a61fc6868dec8ed7006417282b90bca0f1c1d0876a93eb5f1482e476bb1120064c3386d70ee21d449b9925d128a1be437988ed17da381a1bcd88900320b9410982b90ee21e5cc3387510ed6160c2f2852b13ea31f4379905d268224bc49687ef23524dcc1bc926e93eb1b5c1e5946b2fba2e2a3b5c01904260cd62e28b7480330ae43b483350bca2e04c4482b9066a179c17298670ed21d4439c8737070a24ac0a6988f085200642a08d8f0ed6378c499c3d930e91dae15c85e70ed20f1cc44877130ce49bc4a888ed20ba364a2a0c77113e90066c44821305720cd42ed841b029a623c02984290e6e0e14172837730ce1da43a88dc10ed6150406980a323ce005c00c81928a831dc430d937b0a8232446a995b50db211fc87189528ed71dc450c937b175a15063378540866b1da4c4482e504261ce41e38a6918fe0f644998e090a7a468c10b8cd106ce10a4958813526c2376a172c33514da1da468282e518fe39041d88c1707a6619cc3b8e09172a24648d38e0c866b29b41728213057262243b485db0bce179420d8be317e62fec19a98a718ad0cd6c4482130572176c20d85e50bce1dac3b487390e6e39041e98335187a286492f8d76987b0f4c12f8d211a6e354c93397bb2832563c119941697f7170c1094bf385ca29b45f1988904260ae42ed841b0bca1da45f98c75262628642e18d3697e72fccc3398890cde1d44acf986c97e71cdc1c24be3b112084c15c85db0836179c3b48c4b19da2864c2c4a6d84261714594875131120b943b883cf27b229b44a288ed172a2e245f68af694db4f3456d4a0b8dae1dc4379867d0d064dcc86683e32fb91a0e3798771128e251449f88f711da46a438b878d07ce577a172c21331121dc43a8870114161a0c1e4938d0b8a0b92341ca6905721794c4487712b6a254447698672bba1da43418df494d36224c3387692bba3832505c213141617145944a0bb112619c3b48bf293eb19bc9d9891a926760ec95446318cfa3292109c63104262d9a318c63131120ae43b898670ea21ce439b85e10bbe27d436b893323a231646ae8701079249741cd83a117c633a2499c9f50572178431887390e5e282c67483c71265282ec45863093eb0ae42f086310ed21cdc8e88d668c631da4bbb82138ed218c4276988b14162d3c109986714861b5cc4482b90ee21d4437f85e914d249741e183c9078e30f44f989f52b7129a639c839b07422c945f18b629417290c31882b91416345c2e38d5e89c34a0c954842912a215cc47693c68427290cc4482b930ce1dac3a8873709c2084c8e887bf07861b5c3b88a6909f629b433e87151232245c47687ef0f1a0f849b94a6d9b5a29ac53680a30bca3682534c70f01a61b5c3b892c509e210a402984eb03fe4b64a718a690cde246cab997a494d329a46d580a30bca367a109c4e10e1e0a9cc338a430dae622415c87710ea21cdc5fd83a126064aac92e817b0de652441094bfb89c26224c33873917f61cbc5ec84fb1d4e33c25fdc63131612ae6a718b6a89c3290c55c8bfb126613825fdc3c709c12ae652187390e5e2ae455ec3c716492ae65928933b0ce1b5cc4487710ea20e844994a438ed22dc2318d8890572619c3b4873727aa18c46d785e71ace286463795dd1b95282e2f38b648c631d44c44877130ce1b5c3188a0b313e290c1e48aec9487619c36b98890ee21d4492e97dd16d9282e1d083c7313e4972318d8670dae62243b88751143218c41d083c712674dcc92e92ab128a1bfc6b188ed17d918c639b93d5143213861ec82b90e721cc499c84e10bce17a45318cef2616366a270cd5f19d229242f2930b1ab90ae6318893309c2619c15c98890ea2282c36b974516da19f4bee83e12911282e37986ff313e28646b24933b1120ae4c3389330dfe1b5cba284e114160e845924a0b8c621da439b9777031a47624f2c8f707da1c5a499c4e1169e1da439b91d12eed248e07580e504f51386c4482b930de1cdc31893d531121dc415c84e10f821c0437f85c516a6286457b4683879e3252270c75130ce622415c894f0fde1cdc31893d50b8a626c9e68b2905cb0f3c9ec8ada85732794c44876905721384172858317010b96398876930ce62244f28a43078e508c4a8877111da2fb427089230e0223144a988670f760c743a887390f161e3c33586810d06) (q (ReplayFast.packedGroup 6 0x85422344c38986173255dc6b32f09275e1e783132b3626541e7807326fa4b2c11a89d706023014861807526fa0f3c965823507620dd24ebc3cf0626301c01e80432b36275c60984ec93af05341e78313180a33444eb807925961e1c9328abb032e5654bda4c138d6643c255dc14d079e0c4c6028cd1003a01e49338447180e097caa889d70082010c965836726fa07fcacd878724ca065cbda857d182615fc39b8647182a308cad58abb28f62b1a55dd3010cfa2b043418aba9847276c5538a9f14ce1d5c6154c1597622b1455897a51545304e01e804109da1bb414f82c30361301e1e78c05218601d49be92cb046a0ecc1ba4a6588362992602c3cf25960d9c00d937d046a0864434831300ea0dd49ec89850032302c1cd83b303fe566c6028c0715972a642e28aca980f218cab889fa90c71c041e48862980b19544f0486385c2218c9a44c038c0217fc8c74bff8c0217fc88849d780e6006c9be83cf259608d4189814d284e0e6410c81ad0d92275ca854bc985c20ba450249d7835a01cc00b81b301aa110c9e986090ae919561e792cb06ce4df40ff8655288e1af487997af1bba279a32ac65518020f3c965836726fa07fc4eb8c0910d253946018c05180e1d4cc1149d7879e029469c8ae88cab4df41e792cb046a0c4c4eb8de30ee20f3c965836726fa07fc3c3831326720534862927f03124e2c1088215038e1954ada8bc117921d5cc118bca8cab2b5c4a888ed12a6240c3b887570f1e1e342bf866b0aea10a46f5865518462f245258c2693af0f3c965836726fa07fc3c383132672566c4eb8bff218a1d5c93f81892716085460998231829378e03a89d106ea171460583b313c53776312862321e6276cbd289dc980337745cc841b180137761e783132b36372c56d4ddbb15a1e3a6e5c5bd15ad370663c91da9b63144c2784dafa02a136c8c34dada326462c269901699d312546744da18dfe610a6cfc7050efa30da6c9c06d00e216824f2d2c5194a5042341c7530da21bcc3b8868313ca0f841f1957c93cb1a0c3a986d10de61dc4aef97d713ca254a341c6d10ea61a0c6d34d8f8e12085c63294069b035f9c8f697ec8cff0b9c33f94be9aef0104b6f4941848e4c121c3c7a9031a0e1c4a04d6b831a37fa6b2c04f00a615f25f3c1ff17cd358e28984c09abf4d4c0624d5d8f0249526acc0a51b95354e045947c9a6f12ac26a94aa9a6b055c41a4d2187e20fac8a54d1780a65c6a68ac5ef0996177427e851d2319344e7d4950a9a1b50fc12f8709042e33440d082dc9a170f1caac47f5ad5e1fd4be74caf8a5e32ba393c7270b61341638088808dc31be412586e1236933f6170910699e30eccbfb4cef8dd60ed412c94430f7133b61ae81a306c133a638584f88d5b21bc3564ce78d7e5f7c1ae4ca588d2112262dc77b18b5325e643873d27ed32463d08db10b71196629587790cb11f263bb87c891eb14e429d86b911e9125e24b80d109f1158630d856099130f7469c4c8381e20bfa63fc6d5301131f630d86d7252e4dca63dc6250c461a5a63ac24b074e0f1c440c88118ea1c8ca494c75a4de1c7c4404c6ba82261acbdd4c678da21e9a632c6690cca1024be34319847a07da131c31904c60e62477c70125ce23bc446871f2a7d317610b97ba8d5346a446c852f0bca1aa49b44c5b8df6494a62cc7ad27d21c5a62bc3b121ca0c34a00961f2709313e04b803083c71e840f14c4b873e0dfa61ec72d0e4e1c841d083c72f463774bd887a6982f123cb9f4bfb835a02740d84bf3a3ca2cda5f6c7850e0e30dc10b83d901a62f6447c82d3028247ea5f4c019008200fc1a048f58936123c64447698462606a33fd4df07f1006633f88f500321da439883dd30c6307a539c3d7183d292e367867d14e5291e024931e94871c14172493391ee5fca33fc933164a291cc448a4330ce1b5c1d08da7149636b4c4488f514860e84c3386d71b4e24fc52598150cfe186c39b93d51a5a28a46354a4b928e23dc5239889148619fcc3386d711ea1cdcbf9863117d2292c6334be9a7aa2fa2525d8891486251c47b98670cfa1b5c33f86f50e2e0b7c9428a4711ea2ffc1ed825530f6356c6d54a4791ea1cc49fb893330ce6224521867f164a186c3ca86d70742369c4a3989115e519fe49988f50cfe5ef4674467f948623d4c3387312f7a291c52593f71aca19fc62c4be9b02a313a5f1c61b145224543184a7385ce1bdcabe49338ed224cc47a8be314e229ccb4f48efa79a23bc973493396da23d4c4498670c361da4367867d12661bdc5f18daf0f320e4460382473012120cbde8d6697c723d41e897b292670ddc47a893315da0f54bd9493391ea1da43988c6f07aa49ccc2e988491eb24cc47a4b958eea4a7a318c6f50c612bee236844694db1bf43274a298f363452499c01912661da45dd49338e6e0064499801925ad24ce9ea8c7285fb1bdc33f804505f923d600c8b728ed71b2425f45418e6e1cc42cc81430aed13863ba93ba870b03c41618c8285cb02943e742b9a9c62cba109cd0d11ea138200cd8890032084c3b898670ea21cdc5ca86ff05721b5c5348afb14d90ae615c80190e6e16d215cc0190e6e622415c93d50bd21dc4c33861b0ed21d4439c818d030e062c1728ce719fa1b6423e838524961dac2148541165d1dae5148bf7249624cc6198c4b042a) (ReplayFast.packedGroup 6 0x3a7c0ad95f3044207fc0248f01038a0c9c100884f109a211443a8e0706de3e0cb2d87ed0d023e3a862c0e701ba0f9c86250cd833e3de27c1c1ff1f063ae4647cc8f1dce0fa406d8f79034e3a02647c367191d43167738f79033e3a0280ac0952b993e0e1b381ff026a526a7bec095016d3dd681495fd1d3e0c740ac81229eb71bf413480aa9e9f022c31286272d825bac7c484cb09b65d947c34f49a7223e1a788c22104013c2e06d80e71cf5219611b88649dc719bc3368bb09c8b1c5c93c8c669ba3374402886bd0d8a0f4c98d8dd18e963742721c03f0c52189c04e810d006138f60d3811c9c733acc761864d1d7538d671a8f929c5f38bc7744e379c6e118c2308f9c9c6f51a47d54e359f42193478f4e3382e648ca717cedb0c9a3bca716c45d08c63e2a703cf012d223c6a6facb731776172c5ce4df19cc2399c2a48e4c9ba33744a134ded847e4a2a6f1c3332c3137763168f0a9baf0b2c7794dd1830a06249404c0998123ce2479d41511e655626e6c6b52be1371e12188648dfb188c31486fc9b33542cb134d919cc212ac7c44d8bac6e3aaa67cce531dba09bc76c4cc7846e0862649c47918f5323e39e874b19f1308e25c8420980f1894313856b0891218e9b393728ca71cf43a586250c520d7c489949a8597594476c4231980e308c3118863014a36fc6478c23180e218c3ed838f014a0b2c11883670c4a1b3c3aa86531b8e1bc43b9957c991f308c6038863014a3742603c7e1180d302674b85491e65301e31186250d22308c1658fb88463188c312869104612ff6378959c95f7188c313970491af18943138afa8463308c118886399c60b2e3128c928463308c16586250fc22ff464782311e7e0294329c2e9181108c616587e1014a30243f080a505960be41538625184608c44318bfd191e3d5c7d581631e1e089c2f781d703a6301c71e836f0de2469c43a887f1232213446b92590402165422a8652980f18943f080a51b8e1f840528c2304620b2c39a8bfd0e7a1d2c3118625234e246492c8a39180e07fcbd54bfd8c4602946df48638fc20b2c61186bd0d86188c2bf860b0c0e373466384f517fa218c6c58fa11f6613547454bfd8d7a1b0c27a8625191e3e847d98e8b09aa36445fe8d990eaa30aa6e6c62519b23734647960c9b9b218cb064cf9833a0d72663cdd305f1324e4318c8f8cfa19b471e48638c4618949678e3287c319b449c42cb871e08c49938c230fb63ee41658863021600fc7ad8c8f07c2331c77a829107d23e0c0d381a327110f860ca819d03363e0c9c483e105223dd2647cf5b2bee3d0c0ce83e71f05218e39e874b0c461894314835f2936244c7a182e707b2323c3368c9285971d2c39a83410c4618947dc8f111eb63aac193886284631cf43a5862304620d141b081470c52188c11881fb068a523c165829719aa3732165c041264e188c118873d0e960d141b0835d0596069c9c442cb8e961cf4676423180824c9c39e874b0c4618a439a8cf9067e08c411c944f03ee0b2c0858ddd2712375c39e874b0c4a18a410c8cec9bbb03c46e982fe85971cf4362874b0d6a189431482ca9ba71cf43a582c705860d726e6d6691dc5356639e87490c1615ca67cc23119c3188c314828b0dfb08e40fb42318dfa08c4afb8cd525361af436283d92c4a066c16c4cd58e7a1d2c66a423184621cf43a5836106ba0674afb46fd8e7a1d2c31186250c521f6c1c781f7215608e41ae8361033a3d3c37e960c99b33bccb3e8edc998f3dd47ad83ef1de90b2e165949a9847596c6118cc70fc1308e3118e2f0c4a308c71c4cd586ba06741b04cc7814a373265cc4c50849326e7738e611da203840ac979c984f044c7a44c23976219bc7dc4c138ee61d5433793b30ca130067be8f2496275b3c4cec4750a49219623b8c7a90c7338466a866f19b11bf65dc8ba70cde2eba2d4cbaf177219cc5da453581f616a2132c4752631098e9be83cf259605343c383132672275c29a817704c606240c2886502e6020c37e81b10aea3d04273861084c70f3c965816f02ee275c9be82350f0e0c4c99c814d0732098c0a5826510c91bf61e783132b365ddc9be89d703121e1c18983cf267226749c58211259608d40a6853502ee06144328b1307361bf41b381ff06ee5e34600886315d929ce20d8b98933b1e1c0a683cf133a4b2a432c787042a30cc66346fd879e4b2c29a8177010605343c386fd2b463d0237ec3cf0626566c32acb73172216f45ce453593ae43cc9be83cf259608d41b381ff0f0e0c4c99c959b06ea006498593ff19f20cc49ed90c524fe06249c582150caa304c29a86fd14e62eea37ec0190f0e1bf443292fd2c5521966e98e450eae608c72146fd984634e464d8e451c6a1bf43b9866f10ca4e92611c0a518de373c6de87732b56292c6ac45358f0e0f3c189959b26fa4b2c11a837513ae4ce49858cf921e600649ed93ff218a49fc0c4938b042a14d419893d91846568cbd78c1f25fa1afcb158c271bee13b2613cf4d2e9603d49d44c23879e0c4cacd865518e62dca60ac6df1b4d304e5d68b6b2eee029469c8c728cab4df44eb83cf259608d41ba878706264ce4985837715da4df44eb80190f0e0c4c1e7933927fe0e6c9ec92cb06ce07fc431865515c9301e65c8dc7181237346bc8dbe84c7509c1318218822b04541c94c05805e)))) (q (q (ReplayFast.packedGroup 6 0x188c3148e0703f63ccc134883d1cc20a5c1f68f60907b023407180aa8047202c76880c91e960bdc0ad811f006e1cf43a4874b0e86188c31286290c4e1cd419383251e023d840208e0703f258e401181fb068a0a5c79980851f1e09a478d8e6101c60124b3588070ff653ac8718f872ca64e3a405c80b1dce03f446b8d98901703247a5815b023e202c07380e101b63ccc7308e811c0e00f4c0b804d184e3a4c7c68eb9226a4b32405c0c91e96056c01b86250c520fbc1f483f31ec23de47998ce1302e244c7808e611e360c9c0e28875054e0be4134880b148d0bde3118625043608bc7c784770d290326872932f019220f47998c8f1dce039c64d815905ee211440d83eb07e23de47b083891b6e5d2c9cc8269071e3c041de831d121600440914db785ee20f47998c8f1dce0fc47b083eb1ef20e24073815921ca206c99786c50d6a39848db80ab298a002c18e8f75053e0ee264dc0f901e64792647c0c901fa05cc0e088d78c1a3e4241ec2f721ca206c08f874b0c4618a439a883d1cc200f404b944f302e3c047b083430652235c7738159024604040819281009e3ae241ec0c921ca4cbc6db8c8f1d02022c41e80aa991f36dc64d80c91b8e3e3c17b90e5103601348d3809d1e0208a40cb8ee702b2531409182690202040c9408eb9269a438c1c282a7191e3c6a6dbcdb705ed326e17b8c9b1b6f038406c8ee7032e3a0264dc31d2bfa3c040648dc71f1e08a4872932f193602ac0058f8d25d636dc872881b006e053c0bb816902e604947c58e2d1d723b9c2fc91350b17162cb9d4c9b819220f61348dec85ef326c41e8ee721ca4cbc76882f71cc238f479981050192206c35e86c3024601740ae81512dea59ac7c58eb9093e09a423a96cd180e13e40698534993743949978ed105ee398471e8c9b1e6538f607191b72cd5326e41e8ee7063a235e0b992ea907b3b4417b8e6101924394997966d04d246dc6f68f3285ef3b440828db70192439440d883d1dce0564091831d2bfa3c0446b82f70452371c7c748d781921894313844f00c2371c7c790e308ae46d47c3882b088e204c26584e728e63a0241ec0c901f2439440d950b0c1251947c542f7819203e4768810521ca206c773815902460c74afe8f0106523d8441e8f33047e0a4417b943f077120f677381591da200dc07387fb102220f4740968505560ab478d83491ef120f601b8ee702b2039c3fd883d007a032408f87490e9618a4313804d012a00c408e81691f1a06ec2f785f91f160b5623a85a481934394422811f006e1d243a586290c4e032478d8049202a43cc799821f05aa3b9c0ac83eb1ef2462c1558e81009a488446b803d012a38f401848d7a4420b540648f1b21e63ccc10f804911ae00dc73091b7193548868798f3301923c6c01b804921ca211480a821f05aa3b9c0ac83eb1ef2462c15581a51d01462e7c4918b11ae1fec40886c30d6a0bc413491b71cc25ad474096851da212fcc0551db895602c216ad22121e63ccc0648f1b23b63de415486bd0d8a0b540b986c30e921ad40e084bf0b6612942765221a1e63ccc0648f1b21ca211480a932f01ea03bc8f2ce611d0246dc04580aaa3b7032478d90f31e66087c8728845202a012446b803703323b440ce819f1d723a040a893f12ba146de311862904d209bca458f00a1e7439499790f31d0246dc7308d912e5146de47e86290c46513c78090f301923c6c872884510361af43628f61065259cc13495cd012e3b44082812302b205447738eb90a6a0d2c16e50f3a1ca21140648f1b202a206c02691a71e0243cc7738159236e00f404a928102023df47b091b98652048a8dbc0c91e3643944229015234e235c8798ee702b24cbc73091b704d23644b0251b79e020874078823f05ee0a9c64751a7809a08fc872932f0c4618a402095fd03ee513c18e82691cc25314b3581511da2309c75c50f38192355a80acf890c4618a407580df01ca3ccc7408e611efa513c80a8f611e0209a4b3940c991ae3e2411a929b019203ac06f8f3305863a0246bc44f234d0326064834f1d7205446db803725be20acb3a40c9846a4a6c15386230c5243cc4158813236e3ccc1618e81303a032473084cb09a6513c7c38f0111ae08a47c751b786923de431182251e020d1419883e31ec1439641390f321c946d675c86250c4e113c8d38dc71f1e115c7c384490aa224727a4c44f0e7a1d2c3a186250e6a3e2c22a964d1e91469e3118625274e4d528c5c6230c4a1c4c3488f8ea1cb3c6c427873d0d7a188c31490e506961f5c7c8965b1f1e088c8c58201038a3c0411d81f7071e1f6a8c5cf790e7a1af43eb83c90461461e07481baa1cb209c87251358aa2189431385550ab63e2cc288f86a1e70d3c872d6751d713d6e02482230fed36de02480471e360d3c75c4cd583fe0d9c66a48759f2221d40af81631dce56647c5487586ce07fc43a949a991f01247ad4875a1ca21d401f82210092013c08592810112323c6db8f5b9e0258cc0e293a09b6f188c314944f1cc200d46db8f5a991f07fc64750e58442188c312844f1f224ca48728eb900ca01842278f8f26aa38b422b80ff0c0e3e1c29284cb09ce3a04064950d102121d61b38e0710e943c63378f8ea1cb188c312844f21c64ca47c750e3889e38b422b8f83980e3e1a703c74b0e6a338419f948e90eb) (q (ReplayFast.packedGroup 6 0x21963049774817b02f47cf84d31f2d20f67d28fb50bee3eba17bd5f505ee154c2aa8eba85ef3e542ad8ebe8193013c0898318817b135426d8f92804752a40554005804602f476880052d263a7a05ec023019202f417b8e811f1a16ac3a486c302f616e435e8f8909ea13545a94593ab5205fa17bcf8d009a001474f8e431da216ac35a86c305ee12fc3a485b92dca364459f458b88d6301a17bc023019202f63038f9080473e2c3a480051d3e3a7475c80bd00461b0c17b810d0b723b4439e8f8d0aee5cba011c5510aae008a17bc749000a3a7c74e80bd1d723e2c361964d00123e1c2ab82f71da216e45ba85ab1f190bde7c580051d3e3a7475c80bd025a59340048f870aae05bc7a582f72a463b9c7a48157008e03242f781df1d022d8c4c580db0b1502f67c580051d3e3a7475c8157019217bc36186b51f1212fc05e8ee701d2164c08681df1d323a040dd8e611b225dec41d45939f1202f477380e90192001474f8e9d1d723e2c2f78ed12de2164c70a8f8e817b1ad436184bf000a3a7cba797bf2a4613b47688025071e02f46c88f8d0b562cfa405c73d0e92013c02985788ce336d470e8dc50b7a38222d6c04d27f1164e31286270aa2155cb818f868a3f11d4b33448782164a02232c31d23e910aeafc920481931b0c3a486b51f1a16cc0648ed10b5610ac2638b85167e17c42fa8d911f165dd4773442b9f1a032476885ab0d861d242d980051d3e00fc39e86b50c4a18a4313842b009a0254b728031097e042c75c913516ea15f423496528857001474f8e9d0192001474f965f0355032636187490b663e340028e9f0e7a1af408681df01923984af78097009e014c6b281931d7213e495a91351ada29e2064c0051d3e077c05480c90d861ad42638e811f1a1af47c484f51b2217cc26a8d188193001474f81df1d0203647c680c901fa03fc7738f330bea3d3c407880d265e20e464d81bb02be3d2a064c0051d3e03240b884750d861ad405484c703be3a0406c808b1f1a1af428f84cb09f2301c75c80c5101a20e420081c11dcd10062fa956481933e340028e9f0e7a1d247c580c90be23a742bb8b7685af05b4bbe41df809a390a064c5510aa6008e7c380098c4a189c65240078b2262b42c94005800a03247a5811f0456089c7998e071e0100160048f8901923d2c0ad80051d72040c0118e6103be048c00380eb0ca63cca0efc0c91e96188c314831d064e0c947808f61052e07ea011c0051d72040c0048f8901923d2c0ad862301ca001c091831d064e593c78040078206011c7c480c91e96056c01b86250c4e206440f882525be113c2298f872e221122002c0091f1203247a5815b023e00dc3a586250e6a008c002887b103e077c0038e81008a1fdc42282d71e020d0419381230022077458b836f2cb643c218cc6290c4e00f462742d780123e240ef8037004603247a5815b000e3a0402287f7265e001440f804f023e1af436286230c52189c0208e071e66100418e81230202002c08280311da2025c73080ab04d20c648558f8f1e360b5c38982ab15fd1006064811f1c0e3ccc0228f4b02b600dc3118629068a58e40fd8f1b1f1e09a46d9400780123e240ef8005103e008c02780c91e96056c01b86230c52100479980071e0201046138ed1020a048c18e8325068a58e40fd8f611e363e3c13482971eb63984997883c800f001440f84011e6600247c481df0046013c0648f4b02b600dc19396a902463b440038011184e1fdc01e88451cc209bc0ec440181923d2c08f8e071e025aa40d08ed083bf037c0748e8103363b9a002c0091f12212400280eb01be40547998e811e36074e11982c3253500160048f89004603247a5815b006e4b7c0258049008a3e1c78d8e81000a0214235846d25363e2c7c782c30f123ccc3898bb0800b00dc0048f89004603247a5815b25be0114740804b1f0e001440488ab0c4a189c2238c0709963e2c7c685f70a1e143424f81d301565b9473041d3808a3a040248f1b04d20ba41c28f328047113c22f84531f063e2a004c0c91e96056c08f80370e961cd417b880b1da20414004831d0682048c703881f1e66008c740804501ba4b7c1f98ee71f2203f430681c102ea059c7a440238192047c3a5873500120d047038f331e960fcc1f390cd1dcd00260648f4b00123b9cb2e80091dce202c768810501923d2c0ad80230246207c424811f1c0e3c040ef8e81011e074a0efc6250c520fa47bc8913058e0be478d826928a1074e0048ee710163b4408280c91e96056c01181231032203406d9685054e4dbc06285ef099653a2004c80b1da204140648f4b02b6008c091881910621af436186250c52189c0048cd51e3608cc329821911ae374c740814d2f5e023c0bf8f8d13ca35b2004c8751e02202c768810501923d2c0ad80230246207c4048f3300123984137883c80133ccc43a8f0101fa202c768810501923d2c0ad80230246207c40d881905ee13ec01b86bd0c4618940048acf12da2c5c58a97952d6a481433881d31d020224ba987e501ba2c442438b0d25be16b42a3842b08021192004cf3310ea3c044058ed1020a03247a5815b0046048c40f884910360bdc312826903be5144a978f1b00122c5c33888651f1d19c60648f4b02b600dc33890c50fed21d64058ed1020a03247a5815b0046048c40f8809023e) (ReplayFast.packedGroup 6 0x35ee07380e91e6e001467c85451e7211d42a68e971ada3c2c02695ef1972189431384471e7a3cd43a486c30b723b2c09a873d0bea16ac2ad857d1baa181c7a14cf981ce3c2c6b68cb90d861d2467c8f2f034a3b2c2dc8f3d0b562d9267cc3e91e563c9cb148de31d2d32e6026803d012a4a040a38eb48137038404d942d2de92bee0829688817b115c96f4005800a582c05e48d78c4618a46c6944f1ded23463fb932f2de916560829670817b0014b3080bc884b090c94a40bd800a188c31386b5017a1b0c65c40bd817a00143a586230c521cd446b842501d2039c4238f9d1e6e0254a2780b71e0e3da457d85951d460d0c2a383291619165646b96b5071e074c36187490c4618940ef85b92bae38d46584425817a001446b963b0c4618942ca8e37084a586c24f96352bae01c470a8fab1f423e64754854716d623440e684310192143476b88bf103a026a468c54711a25a5c08083191dad32c65d68b6b0b8a2e22607cb69263a2e924c5cb6316d610c45a744259316530c2124c018c46189433e8673154110962ca944b180240a400288d70b2a02f4b1d8e150849121e0278486884b001446b8e37017a010c31486271f5610940b0804f021632c401880951d15300600288d70b2a38dc05e963b0086188c31286290c4e33e46bd8e15009e042c76b8031012a3a2c6078cb1054e513c79f9825180135eea258e15084b02f400286251d861094b7885512415262e4c580049adb039c0708e589ab3155c3fe4d199f4212ac7354cf982c2057c7a94cb1808a02f40028625181e06ec1538839107e2034a3984cb246e32c496f80391e0e5c647814cb184364a6c77b4c0fa66a5a12423c0e92cfd143e35e86c309de3d32212ced71f423b0c71f81cd9f565a047cc40bd800a143c0e680bd131603bc39e86bd0382067c30687d708491bf60e98d56884b1b0c31186b50c4e1f6c1c796b5197102f600280bd0a1e07342ca84250dfa262c0e0961b1cde1af4311860d0c163a147438e89181e151caeb8e831ab232c2212ce8b2c163a1c23186fd2c163a1c0b6873d0d861d2431186b50c4e58d421295d7025a3a74ba7846f1d0600940808e710af23a142628557240a17f41c788cf066b0cd45c046fd8c46189c03f8d188b2b2bec00241cd817a001431186271cea5c14b308ef30dfa3b641148039009a010c7758461039a582c77785951dba33646b680eb1af6211cbc78eaf02164a0404a8cf9069e3b6c23294509af703ac45f960b1dde17f4288849f09565b947294595839a3bac02680430c52189c2ca80e51ca60254018810b0ca6073402686270c52010c775859501ca394c04a803102163abcb058eef0bfa074c078873d0e92189411f922508ce3ba471785790aae18446ef4a47878e2cba2cac6fd03a6073476d80491de63bac2308ed9045200e42ca87f910aa3b6c77982290c46575c71794668b2b582c77781572cf507367798eeb08c23a440e68e5301ca291c2ca815b02ba3b7cc068eee8b2b1bf476c81d31db6012477982290072010c31186270fee4cbc6bd8ec50b2a5bd26bdc1d31db601343148627013a309c0188eaf0202549a523c1cd0dfa1b1435a8cd919f20a7c5714595893e10920e6ce91039a05746bd41cd809a189c3148043012a00c40808e911dd63bcc37e8ed90c4616540758edd03a63b6c0e281cd054e0b1c6c88db3024620644269521148d36ce18e858d2bf536460e9873d0e960d920e6c1d3009a189c3148043012a00c439e87490e963d340e6811d0ff706941b241cd8d7a1b0c312814903991656b728ef30dfa3b6411480391dd611846c892df11aa1fec45f849f2c163a4423086230c4a3bbc2fe85470a2259dc2ca4d918c46012c5234d7bac163bba6b6cedf1de61e246bd46fd9de635b476f822f2cc23bac23086230c52189cb058eef02c61e246bd944f0dfa394c13484252bae039424f8ee90096471a6bdccd9176135b6814960b19ab3bbc7488ef30a8e585a287c50f1de920f612192248a1f0014287960b0c1e262c3118627107a11cc2108cd5038134662108cd58d861ad407e95bc993718a4313804d012a326a652c4e7246d326e0188c8f8e921d2c0cd8197023920f67dc883d189f58f45cc450facc2001205ec0050c4a143c26592372c6a11bc05e4c3b8d9e30ea611c151259929e626585e11af5230e73184db1cd1143e28788c2948f575c77448c3800a59843118627000a5c1406086bd0d86291c2798f990c461894461450f8182001435e86c30c461894214850f15f659842798fa111872d644618b5692170544b9e481590aa205241ac5ab0ab620d240bc6230c4a4ca2287c0050a1e1b0c21486bd018213ec27980050c461ad4312862716ae2d6440b84c508422ce423984ab118639aa40bc0050d8610a435e80c109f613cc40b862516b2188c5ab86272e0a3b5c461c66f16b9205e36184290d7a0304279873d0e92032440b857905ee2d4240bd60b0009143e3a486c302f616e421486bd018213ec2798b530a1e16f436184290d7a030427d84f3169d143e3a486c302f616e404784290d7a030427d84f308a6037c31186250c4e242c24f84ab084201fc23996bd102e230c2878b530b8e2d5c5ac8b5f0cda0e3c05f8e6a9217114c06f890a948f188caeb498b810658d2485d1bd2e31235e311862708de308a43ac3cb0461))) (q (ReplayFast.packedGroup 6 0x39943048df12d190246727817d000a0ffc72780911cca037c72581df1ca2041c73484d103b102460488e4b01ba39647348cf91cd6392c214873d0d7a1b0c3a486230c4a136c2be84f91ade35c43378d7481230054729800507fe10a4727873d0e921d2c39a81df1ca2041c0ec84cb1cd215f46488005081e1b0c35a84c72d9a16ac73385451b350056030800501c2036c56e80912c26392c67c81d31cd6395c0498e6307fe193400a8e4f0192394408381a9086e5454b2441a98126398c0bec55b1cd1032600280931cc60ffc0ef8e4d1cd2156c02ad70f12390056070809115ba584c67c8e6b01b6392c0e98e570126398c3268055009a309c00a4055800a188c312804100aa2a7a00ac09101c22b7406d8e4b03a6395cb098cf91cd6024c731864d0d8a1d2c3128e51002a39741cb8b2f06f606a202ac62d1ca9005600a803f090e02440708add01b6392c0e98e572c2633e473580931cc619340028ce11caa18b40d3873d0d7a1b143a586230c4a397c1cc8b2f019e1f5c43a8c8a802b03840488e5115ba036c72581d31cae584c67c8e6b0126398c326804d000a188c31280c919c239543168015153e591a00ac09101c22b7406d8e4b03a6395c72a81c5000a584c67c8e6b1c9a04140498e630c9a0ffc02a80610076022400a87e9115e20dcb5b843702fe178c73440c99ca2074c72b8cf91cd61b143a58e5d072e03240be81a9834e397a0bec62506f62cbc32680d106fa398a064c1d31cae33e4735804d0c4a069c72f837b12e22cbc940864d02920024731409195ba03a404888471efa01340e98f691e3e05f40d480c9034e0f947bd41a98c52188ca278f072bde3a8cb3982692f010326074809115ba00143148623289e3c1c064862d1f42211c0e9804d007a025494080d70e7a1d243a5811d06ca090401e873d0e92189431382c70a1e5c0c90681710aed05f607480910c522b74311944f1e0e211c026803d012a4a040808f7d00ba210c424881f02fa547475e417d9ed200f40d440c981d218a456e8623289e0244783884703a63c7c026803d012a4a040808f7d1ed2017406488431092207c0be8ebd0353121c8dc8ea282fb0174a8e40c9838a017c0ed82692b9902463148add0c46513c06d80050c4a33e40488e8b1cee18b40648e830c3205f474383db00a2244c0d4834f1cfa15643c48d89086205346f441a99d0e3a0c0da80051ce2228473795ef03510f6e06d809102fa0324741800515ba33e474586290c46513c73b862d01ae39e43268559047e1af43628e8d1bda0bfc1c782dd07b61f6a2acce871d16188c3128e7d0f12389a0bec0db01220324741800515ba33e474586290c46513c73b862d007a035c31284750f7e156473c864d154205f23dfc4750c32001406d809101923a0c1ff8add19f23a2c3148623289e39dc01e80d7009e05ac04382331cf2193431788a31946127c290462f838a017cb4e46198122032435e86c309f11566028817c83b301740308cb88193001456e8cf901b6024474586290c46513c73b862d01ae0024234837d1d12014c002862323a607640648c071ce63a1c2d585451b51076601e873d0e9215dc0bed3150ca5024e273837c8123024439e80c915ba1d2c0e987fa8123013401e809525022b740e98cf90c52188ca27805501ae1d2c0ec809101aa0a9c493809306fa051c08080050d861d243128ead1d623acc75d8e39038a0ffca908b2f0b7205f4427437d8c4a189cbb2409395ba025406b809101aa0a9c0ec804d007a4a0408081d319f218a4311944f00ba017c7618f251e1e121c75488fd02462064426972281230764026803d012a4a040808add03a633e43148623289e015402e806100be001401d873d0d7a186426584e71152343c7cc8ec31e4a3b5c7878e4907fe121c0d381c51d521f5c7c082310f7a1efc47e81231032207c45388310fca212421980930122480cb4885590bca2424317818106fa200247ecea90c52188ca278f0f0652588c47e8f709a1f18a456e8623289e076426584e71a1e074c002873d0d7a1b143a586251d923b1c7568ed32d6e07140d3864d115a1f5c1cc8ecf165e215411883cb2a41343e3148add0c46513c67c8095009a00f4940810103b2132c27388a90e961cd439e87491922074c6bd81a71a1d35ee00286230c4a3ac471c862d0b563802687c095009a00f494081b5028e06b20bec0050076188c31281c50c5a1f9c0be8e0091531d2c39a873d0e92324456e81d300aa001401d86c50c4618947918f0d1daa3b047cb8fb3038a0ffc316864d2d6e380445481a70fce0e640be8d0e99f311dc40b41d995ba0254026803d250202dc3148623289e04040e9805d00c2035c0028cf901aa132c27381d91e463c741ff855b197332e409c41d98202017409b8add00c2017c41688271056212c419889f1af636347cb8f031eca16ac0e28181073e0e740ec4d8d826a00141ff84332d6e156c17b8fb308ea205a6bdc0051daa5b8c7694d6d87fe10ca67cc095009a00f49408cf90202017409b4cf995ba0b1c1538095016e074c3148623289e017c416885519f20f9477f97231e3133e678b97231df930d661a8136997320ac44f843295bb039c7858d6d01d23cdc65c804d007a0254940810100ba001467c854d1d2e57bc7658d7b0996139c79e8f350bea16ac2ad8add0271) (q (ReplayFast.packedGroup 6 0x53da1edc07d0102590c9024397a88a0064b6a4319810202149cb812d00325c9a16bc79d0f460ef2118ca7316cd05f65988b3302fa2cac1188b23164a0b5c0be98ad00322c1c1b48b2b0ea21cd439986cf0cfa336c2e4879315a22c8449a952d11ee491c5764231964a0064583836902fa2cac3a898ad04620b5e59687670597172c59a42318d9e19f4ae4940482fb08c40be8b35164a46fc2e2920e82fb08c45938b3302fa1dc400c8b0706d21d4439b8767165a0b2c3c6867d16610b2e3b8893511ee0b2c59491d12f3e2c8c59086d90c622cc2165c92d235256d4576897312e261940518b2284632ccc0be877100322c1c1b487390e6e2c942c18c81125a46a446495b524fa2bb459191d11652179496e92f5026a23e459741df966a074e2e28b2482fb00645838369166e1d443988b3102fa2cb43b38b35164a539c4a288ed23ee290c597417d96622c9400c862b166e02943b68019160e0da43a88731279e1f3c597870d0ee6292c25240d189f6183a048c09122ee134c8b9409189b613548b840118022034400a80911d5e035c0e08083010231ea008c0910022001420786c30d6a05f4068801501223abc06b937901223b0c06880151d5e004402e80d7000a3afcb268545001206a475d838f2f2a5d2c24f8ead1ad20b5cb568e8e81a300540488eaf0022035c361874903a6596c76181df01a21824b2682f70b660cd46b441df81220044002840f0d861ad40be41d3800a103c36186b50e6a0e3c70d84bf017d05f675e80df1ce212fcb7240c98b6613b2048c6c30e921ad439a8091019205f40e980d10c1a386c30485b305ee596c3a4873d0af258fc19a8da283a7035c6cc809083531b0c3a485b32eed05f60d4809102e60324008803d01ae1b1435a81d302fa40a40968de3053a0084012823f23fe02e20bec091019200440d481d30c1a1d2430486c30b66034417b8173007a326c0ef829102f9077e01e874b0c4618a439a81df289e0d0c97541df800a103c3a4873d0af21b1435a829d0476077c6c58a6083bf0e3c8ff84ec83a7035ca8541a98122035ca85801101925e5406b9205003e5ad4048803d0c1a1464488817d9d1a03747a140c98122004406b8005081e1b0c3a486b5097e50f4a5a838f0b7213b2048c011002a1d243a586230c520244762810701920054008817d01223b143a486c30b721e940d48edd01ba39d40498ee90e7a1d24778857d0ab65cba0d4c7490d8616e4002840f0c4618a4a278cf91bae303a048c011002a001420786230c4a18a40d48eeb03a60c64048805100a639d406e8edd289e33e46eb8e2f1541074e00a81a91dd600443118629021a077c73a80dd1dba513c0e941df800a005400881a91dd60434748854d0202035ca5a849f00ba024ca808ee883a70014748854d081e188c67c8dd716d106a600a80df01d639d476e81a51b2105f600880d702fa5d2c1c78015000a06a40868e910a9a2dc20d4c0150c4a0c64048807100a2014c55f8e751c5e037440b8edc82fb00440be8091035505f60be80151d8a004406b8005081e1b0c3a4874b004a0474902838f0b72074c0d4965b1bad074e00a802501ae48141c780052caa5c74777854516e106a63118e030b563bc20bec0151d8a041c00887490e96188c31480c99dd6037c0758e751dba0244b5a944f023a09a406480151db2074c76d805d063a5144a8e8842819358643294091807a18a431385ac8023024407181a904620324b26800900223cd475a80e31e72155c00283ff01b239ec00a8edd0e7a1af43a4874b0e6a0b2c0ef8ecb020e067c0ec817d1e790b2e0718005081e30245b140118ca606a404880d9002a035c00881d32a1639d2008c653019233e4118964d001206a404880d9002a0174030805f01ae001416583971dde3b6c7178ee907fe155c21b970d115a0044b4e4397872e355c7464397847e1cf46f682ff071e4fdc3ef42cb8122036400a873d0e963abc738819f06c908c604880e504623e9407280151dd6038cacc8f36846306a406b93790122038c06c80151cea3b74049801519f2074c7178ef31dd20134757847501ae0014207873d0e92188c3128ef10afa156c6f38a7f05964c5411c8e0702e209920d4c09101c603640728015000a103c36186b50c4a06a41cb82310c1200247578e751dba3ba47788cf903a6156c2568e2f098e34ca118c0e5002a08c21cbc2310e7a1d243048e75012615f2118ceeb0c163e920d4c73d0e9215dc04880e301b200140d480c9072e08c400286251d0e3ce467c81d305ee3c842568d32872f0014207837b8d861ad4263423185ee08c2064c09101c603640728015019108c625685451a4506a604880e301b2039400a800901933bac74286fd1e6d024600a8e530122398c06480d11cca037c0758e4b0dfa3962068c6092c9a0022064c0911cc60054729873d0e92189431382310aee0324235844701a2392c06e8e592b3239b2068c053002a394c3148627191e0344069803100ee06a2118c73d0d7a1b0c3a587430c4a189c39a8009089a4e4427a92c5010a06a694d8d5681930054729816d01ae0702048ce4f0e7a1d2421480911c9a040c734857d0192156c00283ff08520054729873d0d7a1d243a5873503b2230c725819f032e05f63eb8c9114f208c2064c55b1c9a040c00283ff002a394c20781d909a2) (ReplayFast.packedGroup 6 0x1d745374a43ab4226b2519c32113de173c4f94a2f8742284250dc9ad0da21bcc19086530736284450f8a270eba4dac3b8925c94230f2c5084a15a64a4dd2508c24f1a09279e19089eb0a5227a24f1c9e30cc2276a324c04100861b9432449dda62e1f1a4e8c6f30e2d263612f83cd1ab5244e863854d204d242e88684a91fad22863799284902f0b7c9334543808e242a190c32104d2205c48989e70ea61dc43d287bb00ea01cc01f804300ee01e49e68945127e23b48d482131a024bd4a11898d0cd61e343c583e70d2a15fc3ed830130010c8648989e7102e0c8445086830cd619cc2a148a18642277a2a1d4e313b90c864e8891311420c8437685cf14790c8645088170f76244c3d287db04aa27444f387530ee21e5c03a807300ee01e4b37839b06422a8c34d9373127e46a410994e325ea2ac2190c075007e010402180770c8a4f8c335837514360da481c878d1eb244dc86783210a85228612a88171226279c03a807300ee01e437986d1114259bc1cd8a109143274440b891313ce1d4c03b80790dce1a6c50588171226279c450868293a3279c48988170082010c4e88a6b0d0619ac33e954b14cd2846109974493cf2ec440b891314de1d744f389e1279a24fc8d4807500e601dc03c86f32b3a19aca71821325ea2ad24f3c91314de1d7401e804104aa2ec436889e70b9e1e9c51f839b2b7d279e4898bb10da2205c379825500ea01cc03b8079128e24fc47b91a904264bd4c438ab507865f324b5c07500e601dc03c896a93b346a443a498da9c62ac24b8c6611341249e3298a10922726ec4c289b500ee01d40398079042619844d0881730aa26b247ed1cf0f4e0e9c50748c3942a19f450d48ad955619f456148a984be3172450c67329c62a7a43ac5e11b41211e30d933690871b3436b86d1294e2a8a420c3a123c120de376829e902f60544e147fb86d232d23dfc0d32efe5eea37ec3bf0ca51b663b9867326191a561b38369142616e61858be88a8724b42a187fe8047022c06c80233039084ec0a85b9010e084c53a8695042616e404386fd0db2298c2f28a5e8edb034c38783d905b20b4c364821713c91b6606983d9003a612436c84488dfb1a5406985b9010e5b5cb6c91e723a61efa34ac2130b72021c37e94d10b72021c00e83d90ff605343b6924b088e189434a94e28ff71bf410985b9010e29242f48a5e8dfb084c2dc8087302a29d234ac1e32db9084e2dc808704261a5437e801d07b205343b687fb25620c2c1ba4801a7561e4a3fdc01d302a085c223924b0ff629142e18a988ff7007410b8447249625f42f389948f7f275c0c9476d8f0e0d7c1ad874d042e1d0e223857c8dfb16e4043821313ae5b5cb6c80d323ce474c0c94695842616e4043814d07b21a540698a192c4206c234ac213029a0f642dc8087003a010402186950dca529c3228739311e5e1c95846958b72021c10983e10afe1e1c0a683d9003a6054bcf869b29c6111c2be925b0e9a07fc92f83670d2a1bf45568ac514b62b2456086f518251bf62f38a5114a65e9452b4695951e2a645498a91152a1d84336986c87c31e1c0a685771e821d3447c42138b72021c10983e1131a0074c0a8695148a17942f48a331456612437e84488d2b16e404383e1131a0074c0a87432f92111434a876d0f7e1fec2f48a530cda29523fdcac50cda2b023dfc03f00861efc52d8ac1086241142a691748f7f17a44be476d955e17a4528474387b216e4043801d01a6122c3b6473393ce177c4ec46fd8d36538a29ed415074633321f0c2130b72021c020804307c228bc37286450d321b94a5380410086545c1ec83750a790f862dc808704260f6400e87330bd21bf402080430d320f8432286e514551cce0208043302a291437294a70c8a2b2434c873907b2468c29e8cd1085255fa109c3d90b72021c00e82130e661d0c06984950edb279436cc2170db11d0e33087430b9e2a223a1c01d088a5f2424f803f302a1db452d8ac108621484562874309fe410c2a485a123091db633085e90b9e2962399c7fb0cc2605456586610bca173c54b43e1803a010402189e50d721a64322421387b216e4043801d302a1ccc224876d0f7e084c38780d32efe0b6416f87fb0bca2a3c54886f907c22a4a3fdc5c314ed084e3df98150b72021c399876d042629dc2f38a4c8f7f16e40438733003a1124c24821314f6104c53f8a7b149a127c02185210d2a2a0427f9178842760542dc80870e661db42f48a510826294c02182130aa6168452b86970cde45fa109c21314ad1db600e844915162b0455684130b862a64c248a5b08621d0e52d849f0086148456284ff22e11cce1ec801d0dfb085cbe480d30db35eec16982550601078e3c380190616078a362c03d0086358a330c7672849194e00c830b181516e6c0a804d00a616e43298a5d23de0f6430c465380a660542dc805107b2496c54685e3153618642d9862b80a2013c3a6873f06c91866028804d0d921afc16e45b98b7218644c085e9132118660298051009e1e1c2be874d07b20d922dcc05300a20134387977f1e2516b694a93e30601143e079850e81431804420409f81aa00a4013809f0142488c5f284468637061418d942689f3139c27c80d50cc2124404f86ca8ab30b0c1198c828a1f11a4273852089f303cc23484e72d2a111a243c035008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc03b80792b4632fcb17895d135a25f44ca82470dee120c2e38c7d12ee19244d0409186422f2434a89de807b006c4dd40178036005c048866b007a290436288ad158d00f6048866b0642005c343892712d600cc0208043007a27bc51e8a2b29ce1b444a388f7297e140c51a84c9146e191c3228a2d0e621acc17244c9802e00f451e80910cfa28fa01ec0910cd61b14435803d13be276c33e89e0807b024433586c5064200f45028a010cfa281a01ec0910cd61b144b588810dee1d7c343803d0086539cbb5893f2f8613ec8f584c92d5e4adc511488190d6024433586c5064201cc03b82ff12d6006c0208aa317920f046174091864201cc03b82ff002e25ac00d803300ea024451e886b13be2f241ba8bb106d22204535409181220c84039807705fe25ac00d803300ea0b9c1578375158e29c41b48881b0fa43ba435c32100e601dc17f801b148621aa157d85f29cd02461908017124e25ac00d8a09140a27c44f7875f0dea56744e48a43077a252a00ed001220a0ac486d4017803a249c190801713e2295437b801b14b21b744b5803329ce0b9c4a388f70e32142452780a5149100761908073007a010c03b801d01220bfc4854091924e005c52a832105ce27c200ec927002e295419089f105ce01cc190807705fe249c0398079093e148488b40178d0e38ec19082af140a13fc0398079124e127c290801701aa00f400e8043088e0244442888109b612b47f5488186420abc50284ff00e62202442c03d095a3f9a440c079124e127c290801701aa22020ebc6b303ad0abe4d6807300f2249c24f85210d0e005c19080d5008213fc4428f051e123fec15783dd21a50abe36982ad055e4a646218914910b22141908073007e01dc17f82e7205d22164b5832100e601dc193888505fe0b9c873488580ea01dc1ba4881807a010c80784ad1f7d21ae1de98188cc31e041e8934682430c14b57886b0655006e00d86610f4a0c8403a8073007a010403b80790ca61a6c17f8375053604844f089e31392272c4ef836905ce19f487641218cc2006c3298041064201cc03b82ff179204845538c2f1439048600d807700f2198434d832100e60bfc3298bc9024201d41ba93bf1185048601e804121923f5413990fc80370484330807500f2006c1db85a5110201dc03c869b06424d344da8963134225744d689850cfa0b842c4911a9103299454e469586422f2417389c88b732434c1583490b71075e1908073007a010403b86c11465006e0eb801b00ee0c8448982190d291fee3d886eb07711a56343878100ee01d41ba86950f621ce4ab146958d0e1e0435987ce83af244c0eb868700ee01d41ba801b064208643c083dd19ce5eba0ebc12100ea01e42d287fb03ae1e6c3d68687003601dc190891304321e041ba866100e600f402189270a4a13041ee835d06b60c0c0a68881049e0f1434a97e3154e2ad45438a95110a32dc6574927af7a1a1a489ce3b0d0d23f63678be28d2b00ccb968a1314d61a54bdc488182420c844fe89fb0b7e27ba3fdc07700ea0dd43438321003601dc3c0831307a20d7443482188eb70c84127824b13910246048900f20221344806473380325582090c97100660c840908a0d1b0a27ecab889f2824326d4190807300ee0bfc09046878066270a090c12105ce26b2090c1210cc201dc03c869b135a19f4891412180661f640528a74806726b409089b52bba25c401944118d9e0f2438092ef24ee4aa21d7c0410086529c32386cd2ff10e9e255910885c70c146624033806626ea0ebc07700ea0dd401f8043144e283c3fd8a1e824304841908033141219845008a0503ae272417183b313d60f1c5e4953b140d0b8e329812083af0c840398077076e0bfcc0c41218642281419089f3064227a40198a090cc22804039803f0082010c03b82ff024227240eb82e912250486190807300ee0bfc0198a0900824a244f38a0680670c844d686f3124e1d6c1718a43074e27cc34389e9064227248e7894711ee217c9a183af12b201cc03b82fb0da200fc01e803300820ba4ace976b11fa19ac12682490d8a28040eb91c31f9a409c20896f702423302343ca430642272400c8649140e280433e959c874f0b8c18989ad124e1d6c1d3865317d20e6c1b38c6712920f241739364874f249c3ad89ad0de61a1c1d346c58082010c8ea4687807a010c34384c0874f26b449382e31486272c1d395a1129d0e9e4d6892705c6290c3dd83a713aa611493e87330d8a273a1d3c9d705c7249c3ad89ad0da20b8c1d38a1b110228544e64881874e249c4d686d113ee220450f8a0b091e17145104a0b924e1bb49a2494b8dda00f40208043129527de1d38a1b12d5252ea3084c691030e9450843a785c6249c3ad89ad0da21bcc1908041008627cc4f589c90dda0e9c500864927c6191450389e90cd61dc4ba383a524ba25141e188ed12950e9e19089f3124e1d6c4d68a0b140d0b8e4d686d10de60c8417189eb074e092c9b588809297325466189f691fb0c8402080430e2e4dfc33591d514010b8e493875b135a1b4437980410086252c1718a1b141e23f4be18947144623dc37297f90c891d6e3a8875d0eb619245334a43864201cc01e804100ee1bb412c8a3385fe0a7a493ca33079226142e78a45135a1b443798a3f0ee2577c92e894f0736290c4934a458ea6) (q (ReplayFast.packedGroup 6 0x3fc23b85209537071c91a805108e618f4855827f13e25b2a54cc1032c912a5e3ac8369179d1db61e2839d0ed92a5698883f702a605842af4a9383360b4a548cb770bca2e12547c0f1010d2a365fd81929517013c028835a8a2f19acaad451580a208dc04343298a2e14540434273a07a452486a827306512a262f285e716a12a1e64284ff18bd2a0628484fd16b529fe5cb8b4109fe2d52194c329159d29ee83b907f0e26420a53cd0ad1f965bbc7fc4a7780320c341d9902c94eb1dc4c25499f8a66267a539c24f07960e0a538c305073a0dfa537c2df13b9010e182804294d71d5c6ed433d8eaa23ac47686330f1a07441b3833c94cf3b8c618953c89471bcc12582e9078e0e7c6a087b32932245425146598eca0c1432c408381064f9a532c6d30a124f224f2c9e507b21b244f982112f75298e61b8ab694bf0c1442347c9842e1f2252ec3c724de4734a154a5b996e334c3b28dba94b3095cba84a57847e08ec14d441f8972107a143c0f9050e0264b904a55806a038c96f4a538ee2176c3e04a518de64da4527d7e112a5293617482e118a929163bb87790ee22912525c36703fe33b2524c30b0679003610f950d1022030c005800d1869255606c933513691f26383946d087e034c1ec82dd04c2097450f8031028e23e23e3c5db12aa1f1c38087c50ef24b04a1187c9149109ce7ef827321a929265d58b5d16fe4b0c58047c98df21f223d9c24b0de60ba43d99820948b098c6f74a4387ba5392520c24f07421bdc17386d13082221c4a392b3147f1c8c6334a3d823e0d9c19f476d87f24d2c49044978f0a1c1c61b92a70886053410a849713f615f21a4c7850e0e30dca7191a3042e4b0c21f83d90eda034cbdd84eb09ea09541a447998f325bea132c6d504c928de01a803905d209d251ac46f0a4128ce0de81bf010d09e637687a1091e515c5074265806a00e413c400380060992516c0031ba128ae0018d16944f000c6e04a2580063602511c00317d92886001983e943f000c63c4a1d800647b250dc003178928560018c329427000c8e44a0f80063442065c0030195283600191fe9417000c9914a0980064c52503c00323f5281600195fe9407000cb01419180060642500c003291927f6001945c93f7000c9c54911800624424fbc003234927ce00192ac93e3000c94749ef800648524f6c003241900c60018030810f000c04349eb82ae35621d3c9eb095a0e9a4f5cfd1094e3f3a4f4c3890779267e3cf899e8147000c05149e7a3e65aca4f1c70d0e0a08624f0c00308ea4c224efc155026d0c6604284b92d7207bc21341f186320204042812d272e00b40f8842293b7127c68a42fd878a0bf234ac2250d291006070840093af1e146c746318d9e18c24eacc7317751da600c8768939f1d1403c49cd8f464f7a4e5c6bf18c927262e598ae89d71c3c275494b8eaa252a091c1510245270e2288d6c93770eb460a48a9879a22a24dac0d93039052e18b814a867b006419e434380320d0a19fc019067d26b600c93ac93430894ac249958ee64d624c2c6bf1a9925f6b1a921886570c1419545af8d7216ba4bbc79913d925c63ac8cda92d71b54abc49638f425e6a4aec7552fb925663b897d692971dc4bec49339a560012188c0190621249e001847904824caa091c1030245101e20397049227242c486c65f2721242e00c96a292030a34bc048f389520242468c1510206156c2198e9491870ed4af148ad8766430a442cd0126ee550a440c7e1277121ae1d995e290c705840af878e908717f485947eda7aa56dc247979f27864c3c234846b243e130430886ed2e990d0600c83408ec7000c91c92c68eb7000cb4546fd8b5612ac59f46c58ab65bc234ac26f2d4e00340ed4687806a2342329c0db15f519265d28bbb17665774581464787560eb456744339026227c062800f086518ee11d874f0c761a6a322c03501ca1fe22dcc03501b21fb229ed79501720a5404c44dd80fe01f434c44c98c9e240426e43af86b6503c1af43978dea140c33986d92af61c6a1a4c0030d2647ea190c0d30e1e4d3a172c7530ebe4a8a0ebc4752a25024607096f480f305c41cb40778d9e1dd42c2940880eb1dd42c2905c80e7058c07587fc80871d8c1d1824b0a7a4d7c1f388f28083000c3a392a1259100fe10b97bb1b1d00f6014802d032500ce1f997f08037055c09c40178006013c99f4003807a00fc190807513d60e8400b830b17d20d9c50381d700822804431937312921fcc1fb80e7128a23b49d28a03128e4d0c3a989590d0e006c019807700f2281434d82ed0cfa550c2dc982b0f1a1e4c3f1987d06920d3c3ba816108b617bc0019062808300f40eb803f064201d44f583a1002e0104021951727c61b34048875b00e6369a0ebc32100ea1a1c00b80410086075c50092fd2a2d075e01e80750642005c01f89eb140e0c2c5f483670d0e0f0c1d09373128a23b49d28869140501d603a82e513be1a1c0eb97ae85cb0b9400b8653073600f400c884300ea00fc02189cd144a289c9f18da7144624cc4a342e585ce0f1401e83a1049e005c00c884300e64dcc3d387230eba4acc44388f714d6299c37b83ae80eb09a401f801700361bf2039c017127e25248f587f306fe0fd4181836717d100fe01989c3002e1e0400c803f008247741d8839b061a00f43ca832100ea) (ReplayFast.packedGroup 6 0x74417e8dcf19ea36f46378d3111fa359a17ec2fd0f2224d49a188f72fde5d9c63442fd936631b467982fd1b750fc63dd859b10d2341430589e71a1e099c16083f1249e1c3413382c113ce166c30587bb10d234141f882951a2a1e7c3eb873d21ed0fc66428c370a86423a19dc33b04ce3454311879f0dce1f3487b433b8b361f6468a8267296a4bfc27642c7adca1c2c66642a38dce43da133c2c10f7615fc2cd86070fb2099c37697590982546c1518471104210240528b6316de2dc45b58b4f0ea64ed2133c59b0fb2099c0b894c302e204b408885b509d9099e160859b1a2a343c22287d90c16181c3dd833b014a2dbc5b88b3b233e18fc16384c3181e52dc5158b67074e05dc55f83f104cd18fe3a98b630afe18fc5a7433b9a1e15fc3359701282e02945b78b710da2200419d8b0c8e971f643dd857f014a2d3c5b18b6f16e22cec3a9863fa76a171c5b58b65294216e6bf396e8898713c4c2995eb196d111638682ff05410b063dd82c10c4e189435a86230d861cf4b0598511a22130c2228607097e614c68a8d05296a16e465144c385821cf43a4874b0c46189439a87bb0c7e05c4b498c91098617bc303860b1a1e3414a3a8ef31cd6346476b8cfb1ead130e1c7960b0d861ad42ce8475098518fe16086250c4e614400286230f7611142f786071a0a3aa47d98e6b1f423e6426888bc888b0b041c787e28583166c30387d91a2a278c1608289053252d4222863f02d61684bd784710d7e32e2222c7cd0f9627a400c84448c7f0b042cd860b17d206c2160c59b1b26278c3038d170dda1e4cbac84c108e218fc67c8d2b1a221df443482c1139534ae2cd860713c6364c68b84c108e218fc1458793091a108ca8287d927ea34aca8f463f89821e4c24684230dda546c3cf829f0c7e07a4bd689f09a2f345cc0a8cf89a8f11c42024d178b36364c3ec97af0d661b0414f8d1709d9343e0428d0e9a671c343e6870b2b0134ae4f487310fad345e2cf8a2503ce0ef24f1c59b13c633863c083dd0c165ac46704d1580fe01ec2d04d1188f21a64687c0810b41278e3c089e29a0b0294b0a49e38b36181c4f1859b0fb2557c35f85b709d90b1e1638cf9af2250a42d044458f3e1f5c365848f0889278ea82955e8893071c4f142c785820b1cc15844899cf0a4c9204ce18b7206ba66dc3ab1669334e37395c2951f09045474ccd9c4602e265fc1771eaa168a65cc0b3016a5d021f8c71307e11116a66838919d50fc6222912907e243b263ed74101712afe55f8c7c996f1ae49f542a18d660a8265ad895176d32be33e86731a8d29fe53f8a810a062ce2641d6412c3930de6418c3699473a2c7d98ed70bda3e82204c79f3056528420492228f271bb426247918f221c7c3c94c9b979e206264acc9507ce0fcc8514c95a2060fa484644f393e613ca647c3d128652ef617482e717791db6173876c990b4284642912d07ca44922ddc6d10b761d7a626ce311e6238a22cac1590b291d7e3af8c6693cf181c4f34c0f989a303a642c3e907de4512641c3eb07e644c2628d4f5251531360738c50981f314407580e31f8d1dae30085f523211126278846b08911aee35d876a97d31e04bde85b981da0254607426784ce31322a1c713213a16e2133c267244e2fa42a14c7da112424c1f6909a88931c2c27a84f109261122603c0e7180d3136626901e984f301c0758c26989b4074389902497d313ec5f48713189916e684287132131111684e83ef21f910262048444818f16e440680c68a87099c2a1905498f321140ee4c6580a208cc0434a8f809a2a3a62fc051010d31760e28f1098ab400ca558fd698a3314407080e91fa131467e280e521111c6e38d8ff501b23f122e8c5ab0ba13136844908f20a611842a14c37a1da0fa48824c07a8ee51c47ff423f847208fc1a0471d88de301a38dc0e101b63ef234ec71d0d3a1c6a61ac601222d30ce36887531c89194e84891170c02400c84890330ca641da603c0f9180d30be89d83f3216d302e0ac8c0a950f31345438c50984f03747fb4c1d80a6119c0434c15820e581a609c0dd01c63eea094c159246204a2607d3f701a927ae02389ea981705740a890569813054c0b0901a980f5b5cb9840bd809602f25f6c08f02fd2fa6812854320b12f962e08b9097c7177c2eb8b90979f2094b3a4bc9979e2f8c2f78bc8874b24744138c2310660e940c0473b8e8a1cec0b381750aed2f8e2f98fb6979f17bc7d38bc98f3a1e7c3ee4bc58aa22e5e26997192a56270a197c019065e1d3a05dc28d01752d9e0b58a2a8af31e0c2bc4b03a3465f249e1802f302120063a983ab06d220046d34adda89a2c1c1cf8ace801b0aac00648d188a613444684acb8a9a12b459d4ac9959212ac2538fe4959345ec2568fec958f400c269910e958b36b426a84d120252b0e03e83ae958315348334abf87e20fcc8924ab78bb62dd255ac79b049e1bdcc0394be95635d748e84a2d85d22f024e6ca2d13992abe00c86250f0a5322556c9f124392aae1da927a954f30744fe40418e960102001c04d00050c96c0a87e0824f05540818325024d22f6253845901ca143445f88bd112e4cbc90b96d0839307240fa4aa389a65c64a958434954312e407c846f02da5bf4bca9531010e00a40f7962c91a705844694a9f88b24cec286475b81e601340bb875a953b))) (q (ReplayFast.packedGroup 6 0x4a20a1c085019a05dc3f197a11aa21f842d293950f5a0edc3bf93f7278211d423883310856190c26082c919065ef453f876b216904a62a1897d1a2e17d40944085819a0214b67950a810b0b5c0a180cd02ee16940428d5708e25b3c1c58097296a31f424797772b8249121c5c0cd035e0d2c0d5414385ae03340bb97a10b4a11c42608d5702850b5e066817705a905260d88e0f022600c2066c14903065ddc06682d72d9e0e2a16bd6cf26f20b5c9dc80cd074e5b9437487b10e621cdc2228d970a8608c43008c2f1869111623a951109ce521c2d243a785ae4ee40a483a71b2e2c4c2a1897d0ca6153435b95d704621c4c3008c2e88570edcb5a438b82e251141db842a819b13940a481830b9a03342228dcd0f3a1e1c03c40cd8a020e2c22281712f42139406681490306354c2938cd90c461894b0696172de63be2293c79d00f11406b6284451d3a05240d544e5819a11140b8929d098111160a484e5019a0b5c9dc842309821112272c1832eed11166cb814393c61ada066c149019a219423a81ad02861692066c2d702922c4c0c184e5019a069c3c884452eed13960a48b1310ca0e9e2b581aa871703bc9bc42d7ad8a0b5a1c4c0fd0a490b5e0a492b907ba1f82164d421074d05265618149032e06940d08d3907125b94bcf838b2d265ad41448299052e0d0416b96e52f3e5ad469897770f620e3c3988737059215f21c4c149032e2b0c27291d3133a5a4cbcf92f11a8e309c9dc838889cb5a4c0a481971586068427280cd2eee4ee422287912aba0e22222c4450dd2139cc4787b089cb05240cb8ac3133a5ddc9dc8423071313046cb8ac90a8625f468b86b70bea1534693414995865a4c0a4877f1a724a4c92a8bd507121afc272838b012e00f465193b92c125b3c5898c7c89cb2b0c0a492931a72068c0cc8bd50efe4954b4996cf162626142e693b90846365c4f3414982925e7c27296cf296913960a491d32f3e4bc46a386b90a662b0c27287b114f21cc40ca81750a0215f2272c51d184d0526b498ac32d9e149ca5a974b05320a24bbb879d277229ec1c787b11b2e00b40a4811b26f21cc4b0489e716260d8c272857c93cf25f44f3854d0d6d149eb678a990a4e05d42d28071010a2882293ca990a4e15ae0a1856b30721692293ca9915865ddc0d8838909964ee46cb96cf1a322b1423a8527091657046958d9507712b1621185431592344254ccac32eee4ee46cb96931626108c26089e3170a29fc8bb4a7995862c4c2118a990ad629e254ccb131586108c26096930aa22a6453f8c2e94f329e45648ac51a22445c5638c549533448482f8fd72066424454c922f0801358e82f8c2320652676079899c9587358c04e81a1034a1f843bf96b127ee21a456180d498271e741da8c129ac75b146ab4d5982ea16926abd3a90fc1354e3bf87e09aa31eac3f14d4d88d6111a609cc13032534ce834906d0c9a416a698cc95170b2e146988b610bb62d4a698c5d90bc22e425c2cb9d16aa179c5c24d2b85ce564a543c2e7150d1c4e61a9117158e2d5235bd1830e264432222d6832a0a1adc2224d19a1de42440af871b1fae400c89090910bea354a688d00507e652ac7ec4afb9ff252ac7e54abf8c02461a53dc0972e960ed40c949e78a862afc3008d108ca7150c53d89e70ca625f4617860115f52fa65f492049a2f464ca7c91209a23411cb14906a88474ee423884232ab9278e4be8acb13c530c661886329a0b0f64aed4ce1964253845844c95992a43ac89783eb212d2a263c2982e8bc7178c5448b530bd22dd22f1cb831722178c5b04caf995e338267dd27124ee2742410c821053d2f8e3689744956f0bd4179808695232a445ce8be317052a465488be3156d33e6a9a871899eb1b3c36a8ade99e7539c9d591ae99c335446a54ccda1c2548a65cc0fd0c122672562cac51b5e36b2651c3bf077a0a5c1a04c9f969e2d7c2e28b529923037c0759002939711d44e54c8581c6039488b47fb8ff60ef2637c6d10da62d2a5b3c6d12ed2319a38dcb670e3529e685b8a79217d099e13394ee986f11d42604abf93ce150c4be96e7157d309e5648b3b13922d02609c38f29991c4e389917a8847130437493b9098a12342114c0f866a2d8a603d63115a20eb459a4be98dda0a243654b6781ce304a55fd06f20be1c4c83549e7980e309a006c0dd0019278e7eb8ff30e263fb24bec97d2065272e04185a292fb41443899046917b15342538b3a900340cc2a6910c8faf0a44705479188ea149a3a5c70d280d191e970817e8c7f0b9cbb143a7874e2d022a1d0c12121130e161835a84cf5ef413344458982546c245847112fa100c27743f189161ba4262426784ce1114b5a83f0888b166c68a860b04ce0fc4ba5844487e3166c3038d0f1b2634541f8816b010e11c426084790e950fc62cd8d150c160fc2006c155001911263008c9e888b0f740d743f19a665eba19fd4e319050cee35a86c3097d0bf63238ae707522c72163c389077d0b06185833e8547573c9e2835c84cf0f742cd86071a1e099c15182c1233e1afc3868cb9249e11c4bbc844930790a8e151817104ce530c670859a8547099c4f382a31a2a0b1a151cd0f1a2a099c3cf82fd08f23444a0b8c7b0e0a0a8a17ec3dd06760fc43dd859b10d234143ec80a51a1e0b042bf8367248a60546aa830b0686) (q (ReplayFast.packedGroup 6 0x414419390d89b5f09649eb4b97972e445a154c2a9220e43741589002972f443c801910d172e41da6d6c32721dd1d163c38d9917ee15dc3a287491815331e2fe86012129197e32f8cc6875f1e1c1d7438d8f460e32605c78704c637e2290c52118150a6614482990d9527f62ba805313f9366639887370aed34e60798d989817302c69c8157203109f613e84dd8cbe13726d1c7871b4536662738d989b4305346d081ac9b470534a2d925e9b4305341ec8e2a827f4e5c0989445027d366623485249b2f1d344f74d918e621f4a6c7c59b108536361b487711545362e3b88369060a0f1c42e94fa951701bc036837515153626374849a9acf0f246b391ab266110fe17c843e9b03020cbbe4d7f8dd2300a6bdd3ed026214ec8ec49e38796278c9594c318d9e30c2646c2591919148e29785229ae735ec2f385e51ae535ee6bf85e91bb135d61e7975a93df0d941af8f5513dd2fc653c9120949b29345f84d71833613d26b7c18d077533f61e49331247a4d2221fc3c919f908563c28ccb2d8610fc10a4d6d862613326b4d3d905f2441a6b3c3c925c932361cd924c989b30b4108828b23d20b4a5f3c70105c24d245f3827697971b5417488a1181a19ac15c4b038496093c5e5444d889a457224cc6e30ece2c0a0f5c6bf0d920f640f58e0507b230b424c4a4ba76247da4f2d5690e3202a423d947e83d70f640f5849890e705ec17383c510e6221c8f58867111a490c52583f4908f5d0ca5f47bf849e0f2ca4c4687989a41ca215c2e70da610aa31fc24f078a18fa327c7730ac71bc43398a390c9e14e60ff84290f7d14161ec91d10e9a14ec29c862b0d0e2792266d1a30ac63342225c771266110b690f844a84a33864a6e8c66840318743ca86d10ea619cc3b98c671866251c4a2890311ee23b451c864f0e2a47dc3c5821f085a141426681630ff2242442a824f04a208020f5c1eb18591cae27f86d3078a52fc3958a2912290c7e47687590d9e19f418f884694830f1452048f191e230324e6c7592ad9158e09a85628c3332341b2449b8916273224cc49b0932186401847c9a2ae41842aa915885af10c416b47a78f92279236fd3730f4e1b7c56f4d638ce630ca534c7530da21bcc5344d578a56533a6a9c20d2a5135461da9552812f025c609974a8987027407881a1098603526a3c55b229d031e02280c6990f321c28e4ca38be2328a69cc5211816408213ec46d04fa1452643cc51190e53a2698ca5705360cdc1ba4d2b88de4f42202c46f08093486239851487cb348487f83e5220d07860f081ce9a4f1aa44964d198206233a4d6c67d1359345e2c08b7e9a2334445b745898b1234462c28b62999b03e4666979499b32b942c28ad8999b4f5c1b148dd8a5e120c46e4ca3a23217fc84641c9ab9e0724bdd4ac194fe2b0263ec6e926c52ffe5ff8c7d2111323e24784950a3931f62fe908a98eb03e4a5a4c5980fe560a62ac21706b5312600c94c894cf1bc45334c37a186063a5e7cbcf107130d62c487570a9d30be3b895390f19309e3aa878c940b281497945238de6148c2d84c1b961a16f458849ff860a0e744ff4a5f8f36297a604c5c91699300e3f087b697d31d746334b998da21bcc63a4b418dbe31d2421cb4110852cae12b803087df0fbc89f4ac7980642ec2fe90b690872cac42190b8958b2b145634b418be217d42f990b0965717fc300918c958f42fc2ff9198958b17c42fa90ba95872dbc2de8b8c95832a045a34aa387924db4ada4a99800a12b42538e6494f71dc41e383051f5a46ba53cd16f07ce4502511c0e701c23f4a510c471186d27a6002845d08a23e624f3c7871835278e9839756842b085401849cf878e45ba4bec17b14b921861e38b228df70f149594423878e0f246244291961a2c945b5960f15e50216042829108461bec1c7955105f11bee35e87e32525108e3f08e1519c50d061e483c5166d0b1e367957c85230d0416380852b661f5c4be82912aa21f8437d842310c10d761ae84c4933b5ca4a5489b490c32b2416a8b408e8719943a147d78d265b3c97c85a486830b1c04288610fae2674aa887df06812676042897da8525e442d24861af3e5dda1aec48d10c10d0661397771a8e4bc216ac2d5216e17d48c942d58be6180485f42c7810a11d4af2951309160b1c16a86931b2a50a2163c08508ea5794163814d0682034ca1485a4868321940d842c7810a11d4af282c723765dda163c08508ea544caf282c713d25a4c14582d502ee50a41a087472a590ab639c835c8553402c15482ad1ff90156229805491df114c551441b9732106c693476b87fe114421b403380661daa3c8c5fb03751dae87783e9220d1d8e41c883b104a4cbcb6481388e27041cb2446fb8846130235bc0db03751a1e51194e28ca703948ed464384664a1a251c6d30945190610e94668b5b0f24477456b82a254922a1c0f51999149e3c08c8e8a430564604441f88de107a280c21d2f11075e30381d689cb1cfc4e744c995161d8a222c6d30c8110ae37b9840874f1d9c62c403f8f0a00fa1c5d33d0a41032e1ec80ca85af1bec26442cb81c21a1a164c2410b59050e7f8826f21ad04a6412891c819b2c941658b2a813302645f44085819a378c0668085025203bca854129828603340bb85512f4216949ca847508e20c744be8543029a0a945608d6301ce) (ReplayFast.packedGroup 6 0x37c26984329497055c08194b291a7118c4694a318cd6538c5c44a2d85ce28b2513d3172bbd281657f8af515e25d24579411984c62c8a002c005023127ae0028c0a871b00141c64299800a0a624f4c005190d0cbe002832e8af700142bd49e7800a33324f1c005189102660028098933f001487b4933800a339a489c0051bf123c60028aac91af00144cf48c1800a2a6a45ec00519d50a1e002828684f3001413c4883800a4d6a29ec0050a79132600284c884ff001413f463b800a18ea272c00509c913e600284f883c700140f14079800a01e2405c005144d1efe00292a48f67001466f474f800a5dba3a4c00524211d1e002952c8e7b001460c44e3800a138a15fc005057d1cd600294cc8adf00142b74311800a0c42399c00528710b3e00282ce8dfb00143994363800a0d8a365c0050d951b0e002874e8d7b1b448a346b584c62d8a34bc7c125ea1de45bd468787920f1c57646718da21b745a3462991825ce2249c4930f4d189e3b9836b0cf61e32312c30b06c1188e3b9867311e229b22c5ca4b0aa71dcc2a9457389d64b122a9c6f11a11152e0bd98688a4702945b64511814a2dc227bc0a516dd13be3b8989689871bcc37f8b5a885b49ac592441b814a2dca202c39d1b150e3e2f2852287171c043df437d8e02278a1bdc70119f90cee2bf8ca285ef069426141fba34210b200ac3d900290046303801083af0e8444141cd829a279a0d4c39d14f5002637b800882930e7c3d940c989621012049cd65154d01160a481ae807f11b4489401584aa00fa008c475071500261e29242800b00540088009000a103c36186b50e6a01143dc94ed10ca54242638a99010a2d1a022c0110351005600880090352541c31186252bd21a5c1c78015039a3604a1e8fab1f4217f462740158012001420786bd0c4a0cec1bd951114165be4b5a964d238100460088009000a103c19d860d0c12202a008c009000a004430586091bae1a1a008c0090c461ad4312873501920e3c70d943d0d22024c36187490b6600240028fa11cd63ecc56586fd1d525efc76b4009802201b403880090b4a2aa2008c005081e011419d801108ea0024b338005002a596c7798e910a9a585a00ace15000a103c022833b002211d40049667002a00149f785a5192605ac7548ec30a9a5aec7d94045801201140e6c6230c4a3be428885c92c2d011600880090b365b3c9f78c931de601147d084752a6e16948e981770b9a37340eb960c808b00142538601083500460048005081e188c35a86250e6a004477c804506f607342e585bd0a8a18a4af792f305ee1ee40fd8ddd170d0bde31186251c2219c43378e02839b585c00840458012189431180111df214442e485bf16de28146d4866f1b550046b2d80091de629f411840098e7a1d2400480111aca364a008c5ef0e8e014c028804f000a103c39e86bd039a2a0c1bd88d70022585c60085451e42298a008c9e90022001401d8fab1d8627ac7cc40098bde188c31280451b9a1a4417b86071c2a00147798fab002a116c2a2837d00121544469437d800a3eac22d80151f663e642a988d285ef01141c785ef0c22385431286230d220014207935506761af43618ef31f42005417b84cb09de162c2b942f78afe18943138d4d000a129c31286230d223ecc7cc82f709a2152c68f8d1d1a3630ac5f54093800a103c19d96170a221514049404589ee0114002840f0d861ad4312862706fa4b8c6e086070e7a00143a48ddb0a9a3aac0b88de32f250df630386c30e9216cc1be46878a22338a2b9c005081e4d547d08ec3094e4ef2288c6250c4632bc6a48ee31a9d0bde00286230c4a0bdc6578f991f660ffcb698ca7082913de002840f067603221bec68719c50bde00286230c4a129c17b8d491a9e22fc771889709ee3e6217bc4a70a21024e2538f9c808b17bc002873d0d861d2431186250d2222f430885b305ee00241be80930aa215dc28981650d0e0ca47798fab0436005422d854502c2011217bc8bd0e7a1d242b986c30b663a7417b8c0e8d0f188c31286872c2e24cc2e785c51a7922f631286230d2217bc0028dcf19aa18a4b0b8fab1d5222f47d98a611f3228c41ff8553093e5752530c00508b6005400485512d4928c67d986c30e9216cc7d5873d0ae63e642a98d231b36171c6d248bd8c4a188c34886292c2e3aa4002840f067622f47d0480b800a29846ed41cd809e014c3a3880b146207343118aa515052aa6405874700a6013c3118625132226dc4d189a90cde0732552cc0112662aa2541c80b0e8e014c02786230c4a2a0c5528ab31dc60732627c005189e374c20d4325864a0be26f1ce9d0af9377e2c683649ba7374c7d04ddbac2e338a6ecc3c716650116002803b1f563a2c02287fc9baf129c7d24a618a8a3eba4f5c54513d518a653080048673543c18040c98d861d2406441fb8c4618a414b833903f537562f48b5a9ba712a47354dd1974a0e845964a7d8bfe3eaa530c5452cad28c60028623146229842098a7c9b9f3a94b3c4c7ba62e1f123a3c07100de31ea150d43b0ad504663a3811919d507e6150829b196e49840fc46198c320d7a0fad1570bfa454a013c02703e901f603e80812cb1371e04282669b8b1e1c1b04dc1a43e111a6dec7712aea1e3a4fec14d0f0e098c5fb981f13f936de11180bc9b6b1ba4bac4db3a286)))) (q (q (ReplayFast.packedGroup 6 0x4cb08428f802657a20d1d6672065067e009819b2006059c0e0912101ea03f47eb8d37222d02f6085952280670d4c03c40138026417c0a6801320be02f488e803302d60a3a019c0bd223a448430491170026417c0ca90770b5600cc81981050336400c648808f09aa047e2c980c4817b004c82f80bd1d3a40ca064c4770a2902f62bf86132242004c82f819520ee519408285ab103220c40cd8bed2005019611780bc80672acc009c0130065009e5e781ba8027004c30780c9206605b40139077020e004c88b85ef224216ac2dc8fd701ea047c887846b1456067c03285510ae1067e07a91170996135480180952dca5ad47a6819f04aa354c91b93832e810196083972511ce23a441488ab102604e4032805d28e61434801849f2dc9047e083845309a2156cb9288e711d220a445584330272400c02e97152dc9032601390770026445c89080c9221e13442ad972528be2472064c02720ee03242a3911d224216ac0ba811f100217bca5b95d7093e4ee42b88551123a308c413831d106622740c085d306ee0e941de90fe819305440139077020e049441188e50026445c2f791212d1a17442ad849f094e443ca5b910c804f004c88b80c9221a0b440cb90031922009cbdf903302a2040c16681a31fae332489088d1221e1fb464f93b92bad009e01382a1af7e40ca013c4cb0026445c0cb8c9120060b44064910d008e17bc7a2803702a2040c0d18fd701ea5d346648027096a12f424f84f51b621b042338403183a1ccc10d85511be60a84aeb846103de448c86589ed1b590b460cb97bf20664484064910d0026445c8018c9111a2443ca5b849f01924434bdf90330a8e4474238801308060b442a897372dd10b46064910d2bae4ee420197bf2066151c88e91212006004c88b84d5192217bc7a2891d104e20ac417932f1156222cb958c410bd63f5c89185a70cb618e419a82630e6a23ea064c40f2f7e20040cb8013222e0b3406484590bde400c648850d117e22ec44b880d082a003c06242cd832e400c26a9120834752f4b9540c9893e12a40d140138bde1824890911d02ae1554064910d0a8a116c60a9077119e004caea849f095a068e6648fd681934484304911d0aaa03245259032819303242018609223a448407e85ef02da30740d197bf194a5c5c83b82db182a118caeb868f2245068e8908609223a15540ab90032f7e41dc2d5938681934484304911d0bde443c22a81a320665efc8908609223a04d42ba855520ee16ac06485b716e9068e2aa81a28067424430a803320ee041c84891210b560b347eb8401011a191a166c1351e8a1adc28981ad03563d3416682d106c51ade2f7909120ee5a6484880db2dca400a2dccc85011a15b6255949f01590b6e2a8911d0a8a443474e905f2242184c30785752f7e5dcc83b8fd70b56023469a41a38a8e3462019c033013b17d4890403380662b2c01981a3013a0b6c82f41a382b21adc0198177034615b416d905f0246206c41d81bb1a1e16e22b6c0191e8a1544611905f0ace15b418586c29597587c81946b7a23a17fc0da81a48b7303a406d91170006400a16dc34b069e068416d910683470c7401981a3220e027482f834f03420b6e86e900305a60ac425f41a58c2608c204ec033242640ccb3a903302b2209c412881b1072532c55f8801222e448435b840120063f5c04e96fc83470c748908033242600cc1a5905f20660564b3a882510721adc0d29002806700cc877815f034a068c801905f2242036c35b883929de209489082db0276132c26d85510aaa178c88785b922392ace74e905e931752ec01797828ad7151c4c54127a24217c4118402782e643bc0b3905f02ea44740b69033010203d489085470aaa0a8448e8327104e432c40d856b024e0c7487f9209052e009a4f6c24313d91ade2fa86b6887f1eec15387db087d15de1a38576955b26642e28988950f4c3c2da48638e1e1c2491b436d90c60db41fb4a4d88ea181c2d24a3f8206153409242a185422472165c4a3059525ae1d08be8874f1b54174885f11ee0e9a4b2d5e32aa62b7a4b0c709042e1994a368c55048611b4488817313da03bc16948c585d22b4a10acccb00a60852165c6f30daa0e7c125814905d24f844b583f50e320fe4113846102be0b2a0e4c1c92b9e08e47d847e98ea61dc4bff477ba3961fbc51f86fa8d6318743bd8d571279153e30d867d0d6112fe1288af92b16563457b8aed140a2c141e3825115f255544b28961150e0c7400c81e315ea1de42ef87c512a2253c4ab88c51196472c3f98a4d15de123c37495331a760e6ca52837f0e5a0c1c1848a9515e64af48f88581054a04dc2a7882b081e0ffc25f84c70fd203e40449204949b09445264a8795d628145828aed15e614a45804a0584a22be4ac88a0515ea5e7c1288aef149b55dc57c4a058aa22c041ee97bd10d2281457e425184a2293457a425184a22c143bc8aed078e5554ab783a12ffe2bfa128caed2ade0e84aaa83dd2f7a21a45788afd15fe09445804a4d95e6563457b956f2f3e173c57744fd950e341c52684fd17f20b846314aa98f6a1f72553c16d05812a9640a89b495372c845a48b0903522d3254ccbbf071d2a0e3ac8a7d86d236f253dc483071d298e2778b830eea2ee21d3c96b03a20e9a530d5dd162912de12d8b2a896312dc25886ca8867) (q (ReplayFast.packedGroup 6 0x2da24bdc3c307924f749ce8bc090bb1d641b487710de6289c1e4885d19ea55f433e8b6892230ba41738ad710bb0ed461b41e591860794340c2e915ad07960f2895316de577c1e1973516ca244467b8b6283cb578c37988c307362b5c34088f7074e09145b786d50de630345b581e5097d1a063798681094f0e6c253468187921bcc4a9926f04c6603a00fc6f3003d0bc63aa8771078e0e741828369080a06a4be882e310ba0cac0b0888d125a07541fa984b01ce1a0417848f9829a23e2447c6d107420f14173877b111e245c1fc8601297d1dee1d0877a8d5b0f44af043ed8da21d4c70c843111fe49642c587ef1232319c1f68c0c86570c141e3839d0d5a0caa4b9c7230e3e0e7cab3496f87b20c2c0a68cd092cf028c25f49618cd6257ea7184be924f2db412882e729c22c344938b710fb2388425649278de20e846b14911878e098c592413b82a64ccc09d490f85ca319a071ca23211a038c7e4437d860a0e741be48f5876a430a478c3c32e65007600e8960896f007425b4493803a124a279c01d09e523a600e8a3291cf00746a248e5803a2ada45fc01d11e10ca600e832884f3007413c4425803a10923d3c01d0f4d010600e8040917700744f048ab803a5c2a450c01d124d20f600e883c85930074164489d803a23d2405c01d1015211e00e8a248147007405147cb803a287a2d7c01d0b5d1c3600e8a1c8d33007450d467f803a283a315c01d1425032e00e80ca8c4b0074506460f803a28222d6c01d140d13a600e8a02832300740c84213803a4a52100c01d1401070600e89fa834700744884193803a27da043c01d13e501c600e89f080df00749124031803a00c2036c01d010d01aeaf495070d31014e2fe867e80a31bd4100404f8de633e2026c6e9029100862819194803f350448a88a0803b01b40358053009a013c00e89bf003e00840da81c100a20e6c037860d0c161f6427885751362271c4c089910bd20f6444a84be80df0084029804f032621942ba8991131200744df93b9134601bc03889b713621a6c33e85832335064e4c4806d00d600840e0801d137e007c0cc8dff1332014c02780710c1e170c4bd933d311e1682028c01f07b201b40358021038200744df84bf00a21f64af189b71362271caee89a280a300744df893b24f626644c485c312f5008600f8021079e25ca010c051003a26fc010839d073e25bca6d895e8043007c01083dd138d00864db8051003a26fc036806f0ee200841b383750032064c25f89432aa6257a0c9c3d9003d008600f802107b2259a010c77100a201b401082e312de04b41604051803e0134027839b00a225cc1ee83d9138e12fc4db877130d205ec0d54051879e007e4d88e0f034625cc035806d0382084c4e383c7003a26fc010801f2b76064c3ce805300a226dcaef862b1516496c4a991d1155e264448189811c3226a2109c01d29ca26fa0d1c01d137e5d6c545401d834605ec00e8973031a2ab200ec9b10da200744e3806d00d601bc0388a2f03ae084c4b341a3803a271c4d886f30da201b40358051009a013c0378071034625cc1d083c7145e259c1ec84e904260b4c1b38a6e834700744e387a5079e50fc6be8d4327b212fc0da85ad12bd00764d889b70ea6367c4d487730ce601bc03886990de21b440358051009a013c38684bf05fe0b9c0d182af2afa00743e5896f06ce1892386c9b70ea6367c4d4867317fa257c3788051009a1c3412a8de505ba0b7c1ea8d63074225ca0d1c06b00de0a9c17381a290531bd48eb48198ee25624aef480185c22b8a3f6ca8d03591cd688a911b0bee447a399c2e7097d1c4e389911286770cec88c85f521151c4e2f891108a6314c4ab5465b8916196a35bd0fb21f217e484342578dda095c36546ab8a1211fc55a465b8dda1b2a323c6ed0e650de62b192591232034c1bc8c0d048a624a1bcc61d0de219cc2b188ff24b2243c48c847b06f118e6c568d168bd71b4c28488472d5d174e1d583a1160d174637a847d09fe137a2dcc90b0d85164e44389530d55052637986d505d2092c6a0839f029224544f24571925228122b7c22b045e1c5a286d2a72832316428a44db85c2000a256c2f90005129e12383a6880f1c2cb50435383fe0dea165c6f3078e0b2c942432f88fe0e3a166c56f255d0a8631e8407065d0a3e1f6800283470bfc001409d866e573a001c4a700060274848419faa2a1c4a093c6030461004e0a99478800744840cf905f051e049c88e8175054241dc08380132006013407780031456021c88b910f08e2156c88696e1115e20bc09e4013824e44740cf905f0026068c2a8855b221e11aca7f41a381820a84093911d034611d4238846b172d068e0cf905f054241dc093911d02ea0a3c00982cd010e219406b911709aa51cc4088829123a068a166c2a1033e417c83b81070026014c035910f09b60b3441583532a1643ba166c813113e5bb4b8c89c31fae445c166910c85430a840cb9003095a445c26a8c91024e44740cf905f051e054408188d1221e014c235970b1fae51bcb7644ad8332441c0cb9003024e44740ba819f20be0a3c07e84751456317c043910f21ba0b4c2ad82b124b627e2093c013024d0a3e147809d094f004c118447787762a1a1d2c08d10690a3e147909086a7067c4ef905e85b716fc5b242d181d24b7c41f8abe859b) (ReplayFast.packedGroup 6 0xe6c0c38d3b093e079437980990bc6298c3e08953129e23dc8e581b10e2212fc1e4843d13460c5475381af034e0a5c25c9549162a538459641a78f0a1afc36086eb098e4f0c0d381ab02820d5c31286672b9620820d3c7850a3617bc134879d034e035401482f30c260b3c3d587b285e7181c94642cf8a4248ec7f78fc11f86151cb1441afab0206bc8b791f51e9a181c81e8fdf25a2026a0d8c4fb0dd60f6406589d7035e0bcc07180cf0ece334c0f796fd053d02c6042851909f61b0401883b50736061c69d849f03ca1bcc04c879d02f600f432385e314c61f044a9894f11ee472c18a84bf07b2275c071876719a612e405840e38d22320c85e869d07d645b2058c6eb0d7e131c1da83d9007a146c36085ef093e09a43ce93ed029237dc3b38011305a038c14f970903de18940a7814103621fb4167810125a2291c6998137104e20949978839016206ec7e443158792478c4d18b0706d207a61738a268063021424f80990dd6123ca4a85b32fce1eac3a6853b096e258c0188df70cfe06f60f48a59062a0824c174031896e00c20c3c0851a76061c24794952b6e16cc30681950e9a1cfc63e80b5182e06f44f74187810a34ec24f81e50132061ca99927b2bc6182c0a4987306b7178c39c86f30f2e298c3e0895312a2253c46d825716362e345ae8ba30a5a120c52f85610b6250740be425784ae615458a42578de61f044a888ed30ae2a5c5bc4187873606d424f81e50132061c1e18257310e577c5c685e716b9095e1e1843d0b51062e58883691719061e042849f03ca0ed469d8099030e4cf40be89cf0e721cc42f1814d0a8206fc4f74187810a34ec24f80990c16061c2f18787125605340de81bf1b2d061e042860b0c1a1eac1da8d3b0bde127c0f286f30132061c1e484bf06b6538c12b8c831a5e465ca7185ef093e1e940c58c83209a151cb1485d520da23840ca881d28ca42020c5d4e3275e0f840c5435b876a0f2425f87ab0cd656bc6d189d70d2e291c3488953305a240c49881ff15260d6a0c5c6eb03f6062c6418257a75e49a40f788e8831746242b5904c830f127c13487a522c645a40c38d2f2079061e2a3815d0baa2384471881d10125194092865320f6040447d8fde810b127c0f2809904ae5e341188187170a1044042950707121f840c543ef965216f4592418ba2de464c2818860810b08c404287e115890216042859a830f34ec375879d091e2604adb83ef2fce062c0c3403181660a5c0188c2d062a1c42216c3eb000510463758c0287df1cc4c13418b83161c343e58c4c84af127c04c8d3b0dd61e741f78c0307b2061e24795b72fce211c0c384b704ae1c4418a829703d2131cb4d898487df0f0c24f81e501322e14c43894f23965ea469d83ef085a10442d443ef893e02640f28d3b2f520f0c5c29887129e472c11885bd07de16a61ec84be83cb02645b986390b520ed459b879b076e2c7c1828bb91312079405297e92f3e4ee439c8b91174e14b430d867d139a1dcc47c8bae8c7316a41da8b370f360edc58f830517720da44c48b6104621f842818b7303ca62b4042913f231e3d547d485248b5335fc20d927a83cb2ee43ab8b6113ae2e0c5d785a90d6102663ce897b0e8e079404c97a91311026604c87e11c41143611886391a210ebe0a68da327de0eba0f2d7a903ca25ea208c91116190fbe5888b2924522482148c71f0e461d946628b0683cb1bcc04c879d0e8e1f8471084bf04620f240f28291133225444a788ed2396268c3ab98ad0db229f458b42918dd61e7490d8747097e38840f282e700060a04b639791246647f497585a50a1a18e41f7409989161e743a386eb1a7636d428980b508220e6c1da8099052e1c1c4c884bf079226644a7843d239606d4308857f0522268c3ab88190cd649a464149a396365abc5994999abbe4aa45d5443d887a255a4c8c79d08220ed469d874713132c1459b8bb929c22c7a208d27b2522106ca9995e30a2634ec3ce874702fa12fc4c494e1082126265308b1a88232e8c1ce841105c62eac9fd8a62930334fcaa9497b92f634ec584497baf522d345a48b210a522cea0eacce50a5232aa039c7550cfa1b3c3b8895312a24d0c47b88ed14be550c319914713a24174613852f08b60754039485d8e621ce44f746b58f0e278a1f7d0bb07de455a029c1491676014c35a4829945a12b235acb6f16e62c3435a82310fb249ec9dc8b6912e22b5c1da8b2529c215c235acb6f302a28143c08407961a538459282e72eaa2b5c36a897116d21ad44149665181a2d3c335840716d51ad648c88ed23621ad23ebc66b0ce62ae2029c14916762dccc0a8d3b15ae0ba436a8019306a08c43748a0505f253643dc8b250736371c1e283dd220217fc02941e596de1eec3f081e50fae52545b247d78ee21eec3f082310de6294c4a8886f11da2b5c586984b0cd619f45b4876724d2507c0e88907164907963dd87e1046209a417480030d261f5c9198ac482932dbc59d81e527725704374898105d2052442e897b1939260659d81e513022aac56b498196760794ae0897b1619079659d81e512f6260456b8d3b161926063748149164925ee5b78abd2bbe253c8e583690eb22564339866b063a2daca71842d097e24464908b2483cb07944888b6f10bb1ba4a6c8b0d0dd20da442e839b07521ee439c897b1296))) (q (ReplayFast.packedGroup 6 0xe1c1e38b268237254c44387bb0bde56d4a09872915220e1c59396af0df62c3c1cf8d3b15b1038e1a48b5110ea2dfa042c11b16f623dc37987bb0bde04c4335866d16f24d4490580e3167a021456c811d024249b2098c8f712061bcc3dd85ef2ab6246c59e8429010a2b6436a811d0e2a04865a884fb091641d208dc8f70236538c28b8b3c823b1bcc281926c82371ba43ce87090236123c365825d108d046e45c86f30f7617bc5ba8a910692468c5a884292b2d038e47b86f30da614249368ad904aa340c56c86eb11ee556c33585090da622e445a82a70de62decc408b790ece16fcaec8b75241661245a885e108fa1744011844481ab172c5b140cb8f3a0a5c14c84b52a9102de5ce85bd16e502d63ff892d14d5010e2de82308083010458f8043016a2ed45dd94e7128e23dc59b818f2fe62ee205acb1f016a2ed40028bb5177225c45744041808202dc0658b1f21860ed45da8baf1af22ba2020c0b5016e1ba4065849b04be1e7438480410d9612341e6821725625f22065c043166d02de5b985c51775010e5b980b50b4e2c7c5da89d50086001457440438fea010c6bc84bf0cd63f6a05acb730b862d32058cacf06d22b9204dcb1115b633fc5c64097b0e2269a029cb0915a633fc5a4403d96da00f41da8d55012e00f402983b52aa61ce4b9983d304a22dccaee8b6e812f00f41da95e316d1014e01e86eb076a300a01ec053007901c64948030807b2dcc0388b650de6052456b8b6f161a1b4c01e86810ee233fc1b48759046212943eb957c807b17bc01e407196ca01c44358adf1b7e052423f80971b3a36ec3b882e90daa5d6c1e195df19f6254c335961511ee506494c8d60812f0e3c0bd8a7681031f848fe407180e22dcc029c05304621f6449487d91051014e16d805280e32d94040807116dd020637986cf16ca2dbc3b887550cfa0204abe89d112323724049c3b3061a0cf2040cb6f0eaa0b7c0a48a2d05d202042f3926717e90206528867d0d9e186c3798d0128a62214a44895308b6058c9a188f70f321644319871513a215bc46a850b04d6274cb4340718bb61b3c3798a530cfa514c4a988f70bfa1c52022c7570eb21d54659403d8b7e08c2018c2e90959004633e984a800b34ec24f81e501320014a99975f2bc60044042800524f600c430398732a6500c604280052a661ce439b87312bc65d7c0c38d3b093e079404c86eb0c2200c42cb859906ba02d403682631b42053401e981f0afa582422386bb03fa571c107829d0c1e3712018d5e3013200461ad8148800b061c0428d3b093e079437980990dd61e741cd83b500620044038817b007a607c45e874f0236001430a86110f56304c405876f0bc6343c3e09245129e472c18a84bf07b2011417b8c94800b0044375879d01021b2c03883b5006222f408d8147000a1d3cc0f8085093e026428d8519012e026c3c389eb0e8a024c2a084e90c4a083c916409b810a146427d8081093e079404c81870062004403886eb076a1e740a4817b073634ec37985e314c61f044a9894f11ee472c18a84bf13ae0f64058876701c5020624f81e5010a0264018801100e21bac1da879d117a043408d8149007a1b2412a8281051202cc26384bf05e624ac17385e3206101c624f8099030e0204038825504b602ccbb8863480e302040428d3b0f0e04fc0a58011030e127c04c86eb0f3a1b2c246849100e21f2c04d8519016e18942cc81451b3215d40bc8f41037a3014be98664816f08240f0409b80221bac3ce86cb092212343e58081010a34ec3c3813f029601c424f8099030e185430887ab0b2e06f46d0835c8103021424f81e50132061c0188011076a34ec379879d0bc6298c3e089510102026c0a480b3016e0a5c441954904ae2c6c5c68ba3166614b452f40b7893e0264042818703ca34ec00880310bc61bcc53187c10102026c30886eb0f3a02cc365848d2dd212443e58d0f248a345430a87ab09822884b0485a1037a05ac038811d0e7e13241b08643053e52ec33180cb043102ce144951a8137253c8e5895111960ed41cd85ef093e1e7428d80970136091412a825b050212fc06a871b07920c544d1843d2d3205249c98b0f14e22c9a04dc519093e1bac3ce86cb0962429c05980b7013641f42a68148816f41048278607209215140a4409b816e46047f186070136151c8be40b7820a05642a696ab01363fa2059d071217e4f9481190a9215e04140ae96aa8103511430986110f561e7404b8519093e1bac3d98149272e04c43c28081005a02c43648285305e37da058c4fb0d9612c423d95c304ae320c5ae8b7f05ae2eaa04bc28906c500460588031030e021469d849f03ca026435f86c1076a0e6c24f86eb0f3a05340a48011257206ac6d083c307b21e4c26384bf2ee2146c14880291bee0bcc3b3892b0aea1d3427c86571bd637140e8836705ce289c58d8121166500460a68787076a0e6c37986eb0f3a00f404b80110a3224ac4fe857507c23d043a68bfb097e488c1e18dc506ce0b9c4398a271665004628d814d0dd6166452682f30022131c42e80b3016e0f643998002812f1bac30a84c50f5602d404b40b18d7e00c41da8187010a127c04c86eb0162185430884c531461eac68a829708e2343c2d0816b034e00f404b8a892c11069e0658e2a816302c404285190a3613ec3608031076a) (q (ReplayFast.packedGroup 6 0x2d74a0c8998823b013413486f30f2e047425f82f907920a044438953311a2e3413181e313450a0612386d505d2219c47b82b524da133c26a8f3b247d047602686f3023a2edc5a08290823b007c33594e31906132c9a89237009a1b54131924b16662e341cf824b090655a200fc6d505d2274448b88db122a46a408e82810512007c026829184c62cca144d27d09961bcc3dd80e304be50fc623817b0bc62dd43e084830e4d0a0608e86d505d2274448a91a91232496400f82690502061c1448b2316a2097c6238cf716a50a261e186f306921a5c3de8285165e246c29c8650850b1bcc190926704664a2c0a44281823a1b5417489d1122a46a400f8cfb25521de40c3825b81c62d444548b7a830f028c08c411d8daa0ba44e8804d122a46a425f83c92b6a46b40ff93570de6091c15a94130f2e1c9463f84d9023904fe1318b2e824323dc090411d933213bc9538b5c809b1b541748771009a007c67d83c9023a12fa026c04d07360a02026c13f0cfa1dc413486f3030e12fc01895b5048e0a044a983a70099061e335833f027e19cc33587710daa0ba4379926903a2061c12d926f12a6217c47b827704962f2a0c3c13f0cd649a4339826904be21ac1e6943f29c605ec1318c470392061c5c48a7b16b10a0609f867d2bc6013209fc13f04d21eec3ed80310ce619ac603825b0fd209aea718bac84b7538c523413f84d21eec3ed80310ce619ac3b886f329c62eb44dd8753127e5dac8d484fb04c6052208ec7710daa0ba44e88cfb0d06246448a88f7078623b48d4984b1a02047459a8b1d2e6a098c5c785e5027d047636a82e913a224548d48d010ee22464476984b19f649641e1879d023a2c1c1858251165e246c2b18a3908522c8c0ff85e924b6030208ec6d505d21dc467d83c319e21b54174877119f60f0c4e8891523523404b9a891911da612c58882630bca047212bd4e31689094655794e3234623e41a4840b2f8d01361288b2d094601345a142518ee21b54174826904a20d9c1b48b1506260eccbad82c114920f0c74e90ab19f60d843c28c8284a31dc436a82e90de6094458a875919fe55f425f866b067d09463b886f329b25d6c37483c3168633ec937866b1906254c4a888f711da4a645ab941916f232045b4420f8fb2106a104c6f12af907f60748448835f16ac0d741e18a8e532a0d7c105011a03942b641a7974e01060208b90829717bc3d28df481832df4060817917062c9c5bf81af0296069c56c41af82f20782060cb7f02f22e0c521817917062c9c5bb8b7d0f0206bc56c93f70181063e38084be82f32df4071c0e3161e2c9c0bc84bf073a13bc171417996fe05e45938187031e2c3c0dec759078e0da44ac418f81c605e60bc818f15b106c650c85e283570f1c125839f1975046e5be811b16ee06ac0428b8283572df408d8b770a061c0c0d58ad924da24645bf88ed03622dec36c8b6283570a9c060411b96fa0a9c08d8b830fb20b9c5bf800305f2388458794e1164e3644a0f411b96fa06ac3dd870316fe0f24aee95df16f2254caf188f7094e613c08d41ab8f760f241538b7d05ce000c17c84cb000a2cf4c4186d3253213fc7d1891522ce28a41e78b26818312fc3dd8b7f029606f45878019076e0304a998b3c818312fc0de8b0f07222c9c127879b05ce1bdc36991c5035624545bd93570c3a188c31f8c430d5610a40608b5119d22dd20dec7bb02965384baa8b2682972e045c1814b164e06f40f0d815170506f60de87ef122e12fc88581ab16f5052e5c081bd128a23b43a9839107a22c3c1b4814a837b1b44a738da7161e0e841c88b2683632b6438281b1256e2c9a0d8cb7f035f60540d341ab8e0a1df425f94e114822c3c69d8b80834f12fc12783c50f3609a417c80312f5e1b5417386f70e161c143e68b5116f63cb488186730c46135c63f411d834e2e0c0c7811d2b6a12fa0d3c2e90daa4adc36086ef0e0a5edc5bd839b0ce630346198919170223b41d981a6831f2dfc37984ef031e2e040c3801f250a2c9c48c88ad11da069ec258b0e831f0ba436a89bb128e23dc6068b7b188a1a0a0bccb7f11ea2e040bc8b830d06061e335867329c62dea0bcc75307aa4f6458794e706d22514476814ba3ee21a45bd411d929e1fbc25f82e70792047458794e717022dfc67f953b15b2230c5bc411d897e047456c83cf2eb610fa0a4c7bb0f8256d425f943f18a606142f181458e1e034c24984f4827f251c08e8ad90242430c456839b1702518c5b1412192a612fc27795b4823b40dc071c0d517021b445938a2f097e2e6456c825507420f1c3798b630eba25ac955894716f623dc68140d5964e34ec56c84a3009a2cf2042c0e312a6047425f808501aa2e0208ec7bb0bde0a9c08e8b27079e0484bc68ad902631f840184121823a2c9c1e782a701c6253c3f787bb0bde2e043ef94e705ce0f246b48b0e823b04744478b80823b038c4ab87f3129e472c4a988f710be1bcc3dd898f05ce0b2c8e2811b95b2001459e40e38f7617bc08d84bf023a621c93892a9152217843b78b7b070e2d445938707049e04845c080e3197a2b64215809882430474c4387bb0bde2a441c38b270236223c25f411b8236047608e84ef25a904763dd85ef0239046ec4392a90bc22dec1a48b5081c71bcc3dd85ef12a6046c25f80e316f61a5c954811d9522) (ReplayFast.packedGroup 6 0xe3cbdd82d902f6082cc269812827f0f1c00f83d901a61c3c1538f7f20124b1401189e71fbd04860518504815b007c379804f11b604fc25f812102c20f0c1e3818701a6064c0718ad1015a33dc12a8e1f24b22ca416f89190e7a2f6436692508327013c46d813f097e04840b086f3030e0d2434b87bd0e1e1e8c861831b0492499a0c3c13f097e048402788db02c20a241e383c30f762c8c0fe819282c31bcc954926f0ef20a2412d4121827e12fc02787ef0de60584a738121255249bc38f8c6707360e848618b0712de2cba090c04f0fde0584a73813f097e007c1e183c704c6028c08c8ad1160e09540f180cf1652179c0904161827e12fc00f87bb030e0f0c1e382630146046459a8ad102c2001412a89351642033c47b86d3148e30a43398b32830f1e1c09f84bf029a26641ec801d29c623e462a81ad17f60c2cb8389fc8293028c5c2413f809e472c00f83c9030e04fc0a4877b2d5e09941268ad51a762c2a126c3c9030e04fc02781490ef6472cb578265049a577c00f988d1346078c69d8ada84cb2d7c58e988d03c62e3a0a4c24d07920522126c263030f56d43bc83c92bbe2dfa09fc3c92552013c00f8263092e472c5978ae10ef65abc5d68d3b162d013e09f87a3009e098c0c3870f0692430c18d9267148a092624989330509061e09f87bb04c612fc53195b4809f04fc0c9804f122e1eec0c394bf097e0f340fec2632e6a178a0c9c3130de6504cc4387c1097e0f0c6868a44830f1b44369801f0f76064c2f3838703f904fe379892f11fe02b409f8161078e577c0278917003e1eec4cc81910da61b440c98187311a07f656d8b3f000a2e3a0c9cad5167200145af41918e2a52fc4b0418783c60f1c379979f16362d245ae839d0da62f1cc2782451a0612fa0b0c01f15a22c8c0a483c3079212fc12a80cf0242179c3de8b2903c62fdc583857f235e2cca067c709042e468c47c82dd0882033c3e54149abbe2cca09fc8ff015a04fc24b92a9009e245c00f87bb15c2028c25f94bf0da61b4404c8bac828b14ccc3c40ad803e1bcc060877919ee49f493795b507860f1c25f8ad116462ca41a48255092a31ac523404f8de613ec02780ad01821de467b927d24de56d41e38281097d02b6056813f092e266209fc3c912cd0486c43811da5ea291a056c11d0242179c056411d823a2ca41e395df171904866808dd9310d047629987bb015a13fcbcf892b03c615fc54d40ad96460f1caef8b5c809f1e8c27d8917003e1bcc3dd8387009e4da41e7826315b20964bc681491702291436885c72f9a2cf425f86ed2826486c2f1404f8de6098c5ba87790291007e379801f122e253c93684fb0159007e02781870ef20eb43798b41023a09a43f79463003e33dc93e926f2b6a0f0c25f8b252e6a0a145a940ad8de6013c5a0818724fa1de408e95b5097e33dc148401f809e1fbc9e68721075a216c51b937329ce472c00f81870ef20474335804d0daa0ba4379895312a2255c48188f711961fcc93684fb02420f0c1e484bf026202b409f83fd262217a42f2819106365cd40a28b52827f0ba436a804d003e013c1d681870ef2216c3f794e726e628dc4ab87f30de6254c47b926d0cd6240c09083c9097e04c405683c309f6254446593cd0e42518c8e5816102a6157c2f485e503225cd45b240ad827e017c114822f04ee09d41fe824d095602b44028abe827f11840fe83fd06de21dc43d887d108a4b7c322892304ea09240ee4131b0e2538c4d3412187ea0fe4117815f10f22afa027c11d027e0a5c04b8231308e254c4a7885f11ee472c098804f137a0b2c59a404f84621b5417487790bbe013c284984712a6217c47b894f2396064c281812109f60994374879d09161b541cd83f1015209ecc1b8245097e1c3c365426584621b5417487790bbe013c284984712a6217c47b894f2396064c37487bb1805064e5908979059504c604b82690f7604c404b82310daa0ba43bc85df009e1424281804d04d21eec0c980d30642499c11986932fd648cc13287df0c022bea132cd891691064e04b82310daa0ba43bc85df009e140c0268b5c832304845ec8b29132e0b2a090c97f05962c8a04bc779052e047400f804d0daa1bcc2f78097053212fc09083c9048e56d4936895310be219c1328b8d031a06440c987a9108e0e6c5f342658de60f243bc95b512a6219c4a080df10be09944a888cb08c20dec111804905d21794297829d07520adc1fd93112cc50ade750816102a64b7214ec52f0bca1de4ada895111960f2444a8a951d410a6604b85ef0ef2007c02686d505d2314c861943f073605ec5c685e50d52013c42c86d5071e1abc2508489090660844918a16812f0a644a9894f10be219c48188f72396025c14b804d05d21bcc25f83c9056e0b2c5994097852e007c335804d29c62ccc04b82ca85331de402686f31bb249ba14bc11d0de6224c44688f72352350493684fb030e1de467b927d2b6a12fc148c14905032c8c5ec8b28830f047409fc04d16fd047608e801f0cd6061c4a9894f12ae217c47b91cb0fe604fca0c897f0596046209fc281030e255c3f9894f2396254c47b885f134e0b2c09f4281830e254c47b89570fe6253c8e5890310be0134c3882cb0521061e08e8297097e0a041e381868503047400f866b009a0a0214bc11d003e19ac02683c90503))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c8fa8f15295e017209ec08f0113066c73f405d8c42186c02e405780c6188430e861b00ae3dac0ae815702c63a6c75b8f47069e3c54102884f108a47d402ec31d066e077a02bc15b1d6e05547a381511d36391c02b805b9e2a0d4403c405782aa3d1c02d805700c6053c310861f0c3a186c102884f10a221544228811105a017473f80ef032e3db476681070fce04f4044808d0ab6396c7b196f9145609a411d85011df5017642281551e8e054474d80630c42186c02e808f01163b3472d97f5240e0c740efc1dd1df5017602e805b00ae188430f96bf0fce3d7408381991d99056e02e80630c4218740ca819d03363b347ae8e7f011e056c78a8205102a5afa0adce47069e0d647a3815b00f23a6a0b0c2051e2904fe11f83008153171456b4009815204c400486f502c21b4c09f8bbb176e02b44a988f70e2a613c25f866b0ce609aa09fc00902c204fc0ef8211015a254c47b86310d7a173c3358b6927ea061c58642118b9e013456b41df8b9e2dba09fc1310b9e2dca098c13101522edc2e78b6f026302a424f84ed02c2002405481310dea127c09f8b7116d25f9c3a9976b15ae5e6458683ab16ce16ec17387d7140904fe0548009093e173c4e48231027e2f549e79035170104fe3dd85108263127c276867d0eaa1e7c23e86f50da632643188c312fc22dc448c81d1126a251c3ca92592366153c1cd824504da2b5c0988b630eea38643c68b6b06461df4586833d06221d34187869882634bc40c186b921e902a60048161004202040548a43046204c403b85c916c60b6c3bf9815159a101c25f4131948608c436995e316d2265471d8b9e815302040988d8505010206010800902c202040548b6e8157007c57240a9abc62e8c30d8bb90f2e11f437a86d3082602ac25780a9003e02b457289530dd623dc4848719048a477a055c1df11650206010800902c2020405587710f3a1bd4369849f2bc604fc108801902fa007c056895312a223dcbf088ed0e2a4a64c278b1515be320c16f84bf235e1baca068cef2fb61c242bf828719921842108c13f2bc61bd400f80ad149e092209fd5e3027e554c00f83c71d4e2b7a09fc019049902ae10791fd04ed020601080810462002405585c916d102ae2e48cd716e6276448a40218012058424f813f0e621d9c3d582110a3a08c4010825b015500861188dc7158e541caf4869b0f9e1c146418020842308446c2827b05032dbc2e18b8c84f708446c2813f0f561d9c1cd800904f618c464c8917007a472c0be872b0ae109ee5b485c3170d084609f800902c2084412dc76704b609de5d38c9916e5096e3b38019003e02b4126895302fa23dc1da863115bd09361e38ea716d214a458a4211827e1d9c3a880090dea05843698ba316de2ee420980ad14ce254c1088baa8323007c56b413f80121bd40b0849f00e214741188191027e371c126825b1a7635442e48277018216144ed427784621dfc5928b0d0bd64fdc502425b8462094e2e48ad6849b1bd409f8dc7046209a417488432bd26134389413f849a1f843d893b90dd62e9c5748c3b05d2103c09f424d8f76007c05687e112a65f8412d419180e204c611880ab8b922dba038c39b0012058403880ab1772083ca7740ab88fa1bd4369801f015a2b944a9894f0dd634ec6a888b5117223dc8e58b1b1666613c94c8715060a0f1cab482ef0cd60e04129817b12be2eac64194a3088a2dfc055818310062e3440685e70186137a038c39b001211f437a81610da601c412680ad0716254c4a884bf120623dc43792990e2a0bb4177866b0ce61a1409881911a760994a718b1684cb1dc43ac8369060a10142948a5d0b2a0cb20c8c0ad12a623dc00f819115c1096e3d893b90dd62b7a126c47d0dea1b4c10787b127721bac1268ae915be23f42b8424d8f3600c4125854f12522e9a038c00902c2093410787b10dd6096c59b807115a1096e10787b10dd61acc9dc83b304b600c413292db174d09964b887d1163d096e3d886eb0d661f44574424d8dea1b4c00f80ad12a623dcc2792990e2a12fc16f866b0ce60934568898d15c109366a882b884932cb46a88ade832717245b9413f893e2b24705911682432b6c00f8b9080132d740048b61027e00240908b5f16c234ec0c98b0a801300243dd812116be1e042cf8b530b7e08c410787d2801304845af9815097e2c8c0b086d3297e24549ab800903fe538458583c5093e0c2c1ee92b116a2099ca72851d16aa16148b0421191ee0642105d5511409077e8d480ac830f013ca73416189fe048427f8b5d09fe2d7c0b08b0b030e064e3b8801f015a2b544a8886f11da612c335867d16ae1d9ca8f81d1120e3544591418789fe127c53f820f29de2d820b0c4ff16be127c53f8161041e2d84710807115a9058627f8b5f1a7604fe0268ad48243173c5a7404f927e1fbc8d4804e81c72d7c62d8bac80470f6415380ad12a623dc37987bb0e1e028c0698349024204fc12a8e1f2f760b7c17a81ff0422008c6ca80e3078e0584637871909f64b120b0c74714321f7c7c240e383be2ca2011c0e3015a254c48186b90d8e122c043899f028e008c5978a391665008e3bc80ad129e1fbc8e5801f0de60f1c0d9802302f617944a68a5d171e34ec5884023a012008c7ef413f8242028c07180d30e1e0f6400f8adb15a2179409f847b0d92) (q (ReplayFast.packedGroup 6 0x12a472d94c31d9a5b9473f8bc52dfd004e0b88e47298e01e2006c47902e2188430d806708b211447b38f630b5a3ca40068ee1027a03f4427806d1aee211477d81dd03b60c74134826f07b6396a006c1710b5a3ca40068e7f0eb60fcc7a3400d82e216b47948479002e3adc009883d0a2a3d1c0068f148027188430e80f91cb6137478a82ab154a080a005c8a311362154406800b089e019c22d845908ba11447b58f671ede3d8c0098f2900c63a6c02480f301f239fc72d89b52dda0a9c15584cb1e2a5e1c017865e8093188430e81710a2a0582009c00b08ba3dbc22c8f6708b63dac4528823002e3adc02b85ad02e228fc74d400b80ba3b8444d88251146212c00b8eb70016035c0448012801701ec74d803b114a002c7b580171d6e011c02b8e4700d20124794822b043e016c7a34049802e3adc0238057114a00ec034821b00163dac03d8e9b02e2226c45388bb1ece012473f80f11456054a009c0131d9901260058f6b00f63a6c0b8805d1dc2225c403889b114e00ec0248f63028203dc72d88f32d263b32024c61f0c3a012203dc89b00c7209400b96751d6d012626984348017017477088a51046005c75b800b1d36040c2a497c08017187400b8eb71136229c04e8f630076229402e8ee100923b34412880d114622c4425804700ae018c03d816f1e8e01fc7b7808900d2089c110822b1df63c5479481c70cbe0a9c1618e7f13be002c061409d8aae1daa044c6210c36017c07380e11e52396cba5890104d2076c77d405d821601747b5854901123a6a031d4c300c63b3202ec8a310aa04f444b8807114a226c01d80171d6e011c02b86210c3e21947b3815501ae03ec07780f500d23ca473f8e5b00ba08ac11280af01163c547a38efb04d21f9404e81031d3505564328f6702ea228c42a813d1136229c01d80171d6e05040a9cf632dc23db20a0c8a51146005c75b804700ae18742358a2b043601a40758f2918ca08e478a862f1df504f630e845b08b211742288f6b1ece3dbc7b1817501fa03246bb8f150c823bea085c8a51046005c75b808929963a6a044c89b104a005c75b80572e26548a031c89b0093209400b8eb700ae51e201fc78908c618a403f401780ae04f47b5803f1e2a05040b4834b1eba018c7af80170436088c10f8f6f1e52084c2d680fb01e203dc7b38ee11cfe396c30182b112a9005e0858e9b006e018c7af8141007e3c54024813d1ed6015c310861d040a21540a9823b02aa3ca400b8f6708be02243fc401788de03fc00b41558282054c11d86210c3a00fc78a8205109a042c74d803700c63d7c1a58f5d009204f47b580572f2e3d9c2378a0b07d63b820a9c6210c3a00fc78a8205109e21140318f5f028205a409e8f6b0c363bec280826902a6117c2318f671ede16b41218f290e3a09bc72d41538c42187401f8f15040a213c422861b1df614040a0834702160d0c42b88df10aa3a6c01b80631ebe05a402480570ff2035c2128f6f0d120bac2c68f288217050401f8f150c42187430d810b23ea546418e8efb043a52c2031c0631d3a3a6a031c13d1ed6116c0a0834b1eba00fc78a80570c4218742a480631146229442a8823040e0ac473f81a129723b320a0c03f1e2a04f47b586210c3a3d1c1108205109e226474e8e9b02823d7c22d806282833d1c01f8f150442188430e8205109e04f47b5885711be01fc7b78e9d1d360b04422814113163bea0a0c6210c360c9c0ee411788e62924150823d0c7a535203fc61d0c361e2411784630d1500fe1ab8f5d069e3d1c1aa813d1ed6015c30e861b007e3dbc3c4822f08c61a2c48288df1162226443f836f07d20f9c18e8ee11e5247d40b380fb04663a6c03683271df6361c1468e5b00c63d7c233846f1ec63d9c025864480c7187c30d8549083100fe1ab8f5d069e3d1c0aa814d007e0d5c7ae834f1e8e0d641aa813d1ed6391c310861b00c61b0c4f1890b23ea3bec74d832703ba212440f83e91dc20654a328ecc80c70d641aa8e470e6e045c03f80631ec611b4486407f80fe3d9c044c0e901be0224770407f81ae05040644063827a3dac22a804b007e0d3c7a380571c8e188430d80631ebe23045248efb23ea00e474d87f7064e31e2031c13d1ed6115402580570c3e187430d803b2d0e01a443d88af114a10dc20c85830a920dbc2328e9a807f08dc1a78f4706b20d5c1aa813d1ed6391c02f8063044e08ac39b81171df63ca40e388c1246a3d7c0a6803f02b63d8c6c382a303ee059431b85ad02a601fc17d8385057a13cc26486cb113a12720adc27f0b5e10320a9c61f0c3616b4547806d1ece39fc07d80f709a63b8472d860309522a7a09ec16b027a054c78a834f1e8e018c11785672dfe3dba0a9c13d1c8e088410e822302a63d1c77d8f6f0f0e159c1a384790c75054e11082231e8e5c047b7413d829a04f477086210c3a054c78a8205109a20e40b580571eda056cbc98f6682b703a43c8413d8c4218740a98f15040a213c0248e9d1d3600dc30f81951d9a041409e87e682a70d3c1ab8f471eba054c77081951d9a05ac30f861d07ce3ca407d8233145622ec0cd8f631ece23bc73f415587ce3ca20a9c3571eba0d3c1f48f4680c7391c110822f044e3c547b78efb06aa0d642dc405d843e088c79488a11edd015e310861d00c6015c770815902be054c74d8f471d6e) (ReplayFast.packedGroup 6 0x34830909f002e00fc2a896932de241e201fd09f002e06948ac8171001a418484f8f77025a5a4c03c802d20f200cc362914e806711ac0249850801b003401f861300ae08c2006c16b029a168402b803f213e3ddc227847108d611d423c914d229e454c8ad803b009603a40068ea102be056489580332075015e01f909f0bea456202ac54d2299003611782230019005e074915301ce038406d805521fe3f748038513002d01567bb80e701c2036c87f8fdd200e5b947a684b309760afa006c00d225500fe0ca9079007e455c8ac819b200e023c05e907920760414a3285ab2bd900fe8ac803f0c12454c0ca90790b56066c0ce90072296023c06f84d50bda03144078833078e060201fc14d028e06540cd803f2a4640ea01fd4ed20f20414803808f257645647ee80d9046203042ee85d7023d00c61348030805f053caf4806c802f50dc134809501da3ddc05d8283052a43442718f4d153a0a9c161915b146a143c86f914d229e0714bc594ad2a41004e121915b08c2115c8a9914f0c1234a2006c34f21bd002e1ff84510829001e25c96e4800300047b58089002e3adc0038e9b0206006c41380011ed6005c75b80071d36206c0f040018026001c74d800b1dc2003472d80e100023d8c00b8eb700ae17bc0dd8f6d1072156c094401380163b8411885f51ed9002e0058e7f00023d8c0068e5b002e3adc02b81971d9a0e947b6400b8c3e188400b8eb7000e3a6c0818055008e003472d808b0fce209cb3a4001801a396c00b8eb7000e3a6c081805500163d7c02386210c3e100c00996e90aa2000473f808b2641000601f800b1ebe100c0068e5b00023db400996e90aa2525c24f802e807f003472d80010026038465c8ee0805f001c74d80171d6e015c48e8763104e10049978ee12dea065c7664013802e3adc0038e9b0206015400080470996139c73f80d901160172006c00b1ebe000420f80290002002cb7e8f5e800f001c0b880130001001e7b5800d000e396a006c0890002002c7af80171d6e12e4bb9854318ea3d8c7708ecd08aa067c0064007800e3bec02d80071df6002c7af8e471e8e018c01f8f6f297618f40178117025d00fe0448057007e17fca918ee080c701540058f5f002e3adc02386210c3e00b4080810d29763b347b7808d0fd601fa02dc3372c31001e0058f5f000211bc0038225044e3ca47a380ff11cd001e00385ff1dc25efc02d8ecc800f022400080171d6e015c0318f6f08c600fc7a38067107e23540038f730c1a3b842008f6c80cf01540058f5f000211bc00b8eb7008e015c96f8a5501ae239c794406380aa00040058f5f002e3adc02386210c3e18740318ee101fa05b4bdf8d211d9a3c54083808d18ee1902031c089002e3adc070813a80b7022402a80171d6e011c310861f020e02343f38827003501560058f5f000200dc74d80391df600d472d80551ed603e425c861d134a11bc00b8eb72ee60c646958dfb1ec601bc2bc8f6f0aae3d1c3c48a8480ab03e42378171063201b2024c7830b4100067b380491dc201540008f6b2d263a6c00b8eb700ae2f3c55f405580923b8400b8eb71d9a3d9c07486012d3101260058f5f00023dac2388f67002e3adc02380570c42187c0ba805b1d9a041c02a8e5b006a039404687e70fca200c0318e7f01de01b410d87f708a60124b7a4063802e3adc083807a80ab00047b5817500163d7c2388e4701ea22ac02a8e9b026607b40f88079084a1d0202ac00b1ebe00047b584711156016c766806300163d7c0008f6b08e23d9c00b8eb700ae3db42d5891d00aa4e1c4178f631cfe222c20195d72e4a132cb748f4d246e15942b488630d1e08343a1406382ea002c7af84712e3d016e0058f5f00023dac23880171d6e016c2a88f6d0ab63d8c9e181972e6d016e00b8eb72f7e3a6c0818037008e188430f891d104e20ac3f3806300ce396c045805a80cf002c7af80011ed65efc74d803708e23d9c00b8eb7008e015c4558197043639fc06f92de80c7002c7af80171d6e3d9c0008f6b2f7e3a6c02a8f63296e127c201891d104e4cbc416884b0c42186c03384611ede2284a5d8f291df6076c34a82692e9a396a02ac61f0c3a015202dc1971cfd012624f94b71ec500060248ee11ece016c74d80171d6e0004083806280033d9c0248ee100b63a6c0b6845f00163d7c00b8eb7008e015c0348e7f01de022400d809d10562094000889f2f7e00347668f63011a3074aeb8e5b043604ccbcb81f105923ca204ec16d00163d7c00b8eb7008e188430f801b104e20ac3f3889f007200d40068efb013a396a034cf6700923b8402d8e9b02da117c0058f5f002e3adc034807b007200d477d8e5b01ea022400d882b086602760f684671ec5022600b8eb70aaa3db203dc0df00163d7c00b8eb7008e015c310861f0fce017441384cb09a604e47b18551278501a602d8e9b011e018ebdf8ecc80b7016c7b6405d8c42187c6af405b802e3adc081845f0aaa17dc2a388ce80933d9c0da857f0c22049a006c61f0c3a155c21b400b8c3e186c005800d1ed6116c2a28418804b534ca8a809c801b003474d80171d6e1534b14400d8016391c30f861b02e200347b7845d082e127c0098f670952396c0968079004a02e43c38d14801b05c40068f67002729347b9400d80263d8c30d861f0016003420b849f02e2))) (q (ReplayFast.packedGroup 6 0x506a006cb1900522c7c0268b11001a015458e801f159e16fc014809880ab0154006c00d163200a458f80ad129e1fbc00f8acf01322c74420890e801b0ddc58c804d162200a458f847f0da6016458e83c7001a578c1cd838b004612fa006c029163e2c6c3b88b19015a255c3f9895111da0134588896912da2c54006875514a23a9c4fa948512ba0bbc176850706da1ff2030c04d00c22c42031c05b16390186b258b0880bf013460d405b809a016c588404d9636015c3a98029163e1dc40258b0d07762c6437986d1009a49740c685d280af2c7402b804b23a21cdc58c83bb02f6474c587849500522c7c04b80ad159e253c6a895531b2a472c583839b14e612fa02bcb1900522c7c118804b23a62c3c2ef8b1b0b0a514c02f404b80ae012c58e8029163e0184118979f161e2c6404b806280c3018458d40699632019e00f8063800a2b3a030c029163e5e7c5878585161621d44a888cb0ee217842f78b0d0b3635ec95e82a50fc2412a02fc881162901662e78b0c809700a458f8b1916160024584979f161e17a43bc86d10dfe2c343ae95a52a9e174a014cb0d16362c6402c94ef0f76029458782310b0200a40258e3b162d0176420800680b332243dd805904620294586405b8b8a2c3202ccc1b2f7a5e7c02bcb0900122c6202ac5cb161901362e28b1107865cd41e38b0680971d5c37886d9185624d45678867120623dc2a98a6508522c240268b0b2e9216f40258b0e809b1e7c38587bf0e8e196c2458b07097e09141e282e7056a498c34e40298cd62c7c58d8673162e528433e8b15161a61f40149351296e5ef49e185bd00975e7c5884049969600245d940479a4210941b040338cd25f1c3324013ab8234ec022801300662b4c00f8929169900ce02380330026540c00c80711a7601141cd83b3063a4ee402480ad003e254c5728adf17862b5a024cba71c262cdc5dc800f16e6092c1748939300a1bc449a8baf1986468c22180c0808f34ec4948044802734ec0229503076657043ce8b4715c6004c4948b8b08fe2cc45da83c70dc200ac5d44013aa060ecc00c87b1166234ec57195c1168e0114bf39557176a06ac5ad91d10a76004a019c0331a760f64022c2f9007e000a019c0190f621accae08d3b0faa00cc5a48b4715a601345a64033aa060eccae08d3b27721e74019814d03c61ad429b8d250fda50f46c08ac8806708c49dc8d3b2b8200cca1e8d812a0e109c564403f897e1ccc4004033958a272c16a40319c1a19745b2402f8146124a016c3d9019d00ae185825080531f64118401d8f0a0072013c04514b5009618b802b0226186200dc8eb063d005e0b78d308027028c3d3400fa7362ee2006cb1916362c7ca9d8b1480171cc41564007801a4184003903b2c52002c8ab80070a8e40ea005c00b001e427c00b85ef001a4184003903b02a2009a007c00f001a41840038c9b2075003e0069061000e40ec0818151024a05d400581bf000e40ec2a6914d08e201b410d91590c12454c2f7800d20c2054401b80470246003c0cb900701be135469b88d11fba453c664974d2bae127c0f78df300264ba2007c175001606fc003903b0a9a4534238806d043645643049153001a4184081815120f216ac0d78fdd001e453c23b94b7080649ec25e84b5171e006c6e093cf13aa061c5c5401b971e2e2cbde818713a9003e229883509a2156c00781d92401002e003903b001a4184b1480072076002c2388054801735640059153213e1804118400baeea002c2a8800720760034830909f2d1a006c0128fdd09720152012c00d20c2001c81d810302a204e441288390051006e0058551001a4184003903b0206054409c88251072427c00d8475004a3f74014c40122b10096b0091d30b99006e005855123fa11d4003903b001a41842d293ef02ee308c974831d068a072c6e2400ba2b25b6c84f85f50461001e01f804b001a4184083803f005a454c07e80070016182423a802f026d002e006906122ae1f2400d4007800e455c01f802d10ca454a003c827106600948038007229a116c2a2800b001a41842f78c1522b1002e44c8833005a454c0148fdd2dca34e424f800b229d00a60069061020e00a2003c00d20c2041c0169153000e3f74014c08d02fe16ac8ac4025801a4184083803f005a454c07e816d011e00cc02f806100b2036406e8fdd21fe16b4012914d08de12e4b7e806d287a01f401493f5084100960169153007e05b42d6915b0afe20b4458884b10aa209c07e800d20c2012486f8025229e11a403681a3047244ac5cd90d118ba18b4bc582a700621a32012c64d0049012601f802d22a603f40b6800d20c2011c7bb8c65046611a48a783ff004a1f9c32581c304320b1415d83630a7900ce047800d20c2055c4158813104e041c01f802d22a603f40b680472d0a0a9c01990ff0b5a456ca1890d1047201b42378469229a453c01d83ff004a36dc3f3864b21be070c10c4033801a41840ab8813007e00b48a980fd02da011cae890df0192456c231822d28625a1c24390d1229a2a847ee402d80ae41e402d91590b5613942da8049007e05b400690611eee548c697807916ca00b4a8180331a8e0cd202dc4fb03ea03441184057af7e00fa025d7bf20f1012601f8f772a46044435a8d2e807f427c8ac803f0bde17ec2fc91530a3e455a01fc231034a) (q (ReplayFast.packedGroup 6 0x2e82049c01f012602e4456943f02f602bc6228ba8817312fc6ba8cff0099024e00f87710c961be405c80bb10d65364bad86cd078649bc4a88ba100d2024a05dcb1919fe12fa05cc64b003e09a445680b90cd601a4a1f817b079a22b4934838704c607245be8b5b171635cc46e40b9a87e05ec057c771009a0e1c131984b1716349c5be40a7857212fa052c7db004a1f8a04fc131169102666038098813b34ec026407b87421d4c3cd86a123f2369a012c781013a1f643dd97bd07ba21a49fb8025018202945b8807b16662cc459783ed164501ee43487bb014a2dac3dd80a50f76249c27b40258f024fdc97e83dd10d25ef404e879f14760534012860b037e15d46d18d9900f60b3430c809f303e06ca012c14d004a4ae204ec7d90d5a0f443dd88690b3e098c607851109ee32c464f83ed0a45025e0408b5a804b00943f640958e6e1d9c8e881a680fb2b04118406d8bba175c5a94067b02a322a02dcdc506e20dcc036401d80260072020c67d058d007600e8033800e01f4022401d8dd61eda00bc7bb002e00740da805b00660d9c1fb888d2352577c954877124de2ea41a484c2806701043dd8017003a019c1b3839b2bc600cc1ce839f009a006469d896512962b8a019c0331659016e02087bb002e007403381b50ee20d9c25f95b51546255c3f983fb097e0b9c01f8b311a7601461ce804c80830d9c3dd8017003a06d40338051009a01040b981bf012a0efc60387db000d005e0338173036a1dc43dd83672a1648cc68980f501de005c1cd8331154612fc682809726ba016a04bc7bb011b1f840094017aa16344c00c80ef01ea05cc91980670f76005c25f8d05281a1ed43ee8c07000d005ea8580ef01fa03d4689950702e648cc1188067036a1dc41b383c92b6a1c044a8895711da1fcc53583fb05c22b5c14d8017196e079c0f9808d069a06640538bc913c607045b485890eaa36f2046c3c900320c743dd808d0aa2053469d87dd207e308c832408d879208c43dd85a301821614554916a80cf05cc3dd809700ce08c491995071a260f3c13193d90b46023486192bb097e06341e48a9122d2440c1708cd8811b0ecc573801f1765019e3dd801d012e05cc0da877106ce023486184bf2b6a255c3f983fb05c20b9c04e83751f520f3c1c38263257e4a4411d806715b62b6490285e504e5027601f8d3b1765023604b81b50ee20d9c1cd8aa307ee12fc44683cd287e46a404695df07662eca04bc7bb013a007404b409d815e1d4c3d287a3036a1dc43dd83671a2602741cd83b115461b7c25f8945005623b4034878c815f1e943d18173036a1dc43dd8367015e542c9198d1301de006404e83cf07360cc455184bf05a600ac6829830815f06d43dd8367003a52041cd83ab009a315c3dd801d036a1dc41b390c3097e56d44ab87f3007e0fea04ec1730fba48cc7208003252200fa04bc367036a52041cd8771218612fcada89570fe60fec94890c3007d01061b381b500a201343dd87710082301c1fb9481154622445d284bf11da1d54a2a878d188a2eb2028c405166a0eaca404041803a06d41b38d3b00a206d40204051976e32d466e8ba2808301045d2894b17650106a4083a11ba200ce4a58b30803b05cc020801d00660f240df84bf00a234ec04a83c716662cd459893f319061a0a04ad3f5084a4f8a028c01d006601441e3805d803e2cc2028c3c715a100ce00e804107864f6401983c9097e5cd44568adb01522b9a019c04107864f6418580512fee0ccc01980fb027d00ce02083c300660144bfb83b30fb6000a028c687003900ce00e868700820f0c9ec830b04be0e64ba697f706620ecc16f801d2e6a499c00f8b8b16b6179c3ed8142803b01041e1801d097e0f1459b93d90a6a2ba4170841b000500760b9804106e201741e1809511d2007404b8051175e468c3c2802d0e12085c21c803281330efc003409781a64b1427881b3069e13aa00ec09502e601041b8805d00320f0c0cb8195003a2ebc028870f17b24b142788abb0d8e13ac1a8891280a32ee45da8b6100122d34028820f2b81014659b89c1138a2eec5f98050812b01045dc83c3036a0d9c456954d2fee2eec574839b0ea64f344a487f307fa0ba45da405d865218945da800916990106020805d078650fc046c173032e0dd49758bcc80bb12fc1e484bf00820f0c20d805d25ee14d426d8ae880bb106c25f831302e604540cb837525d608d4154404180820d0425f40418786023420d8b3702e601741ba96dd25d608ec11a926905a62e9c0cb8dff008101761de805c811b01341e38b31030e008c004801f166a022e590800515a1022616982a9097d00b601688f9234609741308317142901feaa293b680fb430c56e407b8e9a15da03cd5c503f101be59f8b4d167229ec5a34069990659145d84067a4264e7c087839280c707546a54061826a149a02fc1b11521016e1df80598fba001a026cb0d0053013458885c5286a2c7458c802900ce2c7a006c00d1635015602f8230801b2c640068b0b00522c7c3b8804d1622016458e875330ca253c3f78055097e4e04633405980522c7c034806080ab018c586800d161601345888029163e0f24c46894f11b6179c241852d0b6205ec6778acf003e2c62006c029163e2c640068b0700b62c7400f8acf0dd6230c12c83b51aa22c5458d873911e2) (ReplayFast.packedGroup 6 0x61c433d8b25073a10140dc826481370da43b887591712269c5978a47060a0e74202832b13fe0cb40dc82290a61025613180050ee256d425f8149005a0474a11407380a60014548823100c601cc0bc809396ea02062de803c80e7001411880630ee2014c2c291b1035224b48d488c92b6a21d4a1192f5097e0f0c0398b5316462d642978d6c80e7001411880630ee246c449691a92b6a12fc02983491712291c2df8d891689018e02980050ca9014e1c3802700a6018c0608589236206a449691a9015a2cc2031c053004e5e7c0318b250b922c82031cc110351014e0138b7300a65e7c6044053800a2dccc568b37060a1e6c1b4875914c603042cd852b194202d2020c5bd16d900863b98020804f0014118401d85e219f40de401b80ba0024670401196da00360048b3a800b006ca77800d002200740028bb0803b004404d80a68023027400880a7001a014c026801b24f64cf43748093004e14a40be83b5008a126c020400d801a006c00e4053814e027400885a7012617bc01e8062801b029c04e8011012617bc006805300c701345928b6916de260c4c382f100e602b2029c095001a029c04e809300c600a45908975169225e404082f0801b024c04e80a7076a02ac0068ad31686014c5a483692a8212fc3b882570cd6551a055c0110b4e170c01e40a7813a00442d38093034d020629f80ac80830204261836900822b544b88b5a8083179c617866b0081026e0558bb0812b170c008405b837e23a43b4805a80ff104c3b086f30ee219f4a4295e707ce01fa040cadf003e2e8202bc19116d90106a7180688023006c0088041292a35ac49d80130ff602545a68081176901065c880118126006c0088d6b013a2e1c00d8d6b16220f3c13192f709de2e3404d818b15b612fcaa08a312a8d004600d87a500221c0437f809d008224ec02b80a7097e1fec42387af0af62d742948b4e808302740208b108023006c00980af078e024c05d877124de254447680b116222e1c0088b8a8163006c3d280b08177006c5c6949512762d245d887fb31160202058c05712fa37fa057c09d1652029e00d893b02fa1fea04ec01b0025024e00d93b880e32d3400f8ad280832e345b285291651008633982088037083c00d8bb10156006c5d880250dd600140208021156201760048b4880430104012801b1762001469d8b1b076a02b45a48b33129e00841e391cb187e0eea020c02500362ec40028b8d16de170c5a4401b80e2006c02e95e300824a445988ba1135e26ac1784071813a017602e8ae30083006caf1805d008201c41e395df12a64d0c56f867d0eaa33d431981d112960d9c0de8a4915be577c4a888ed12a64d0c3b88d8317a501c602083c70036578c69d86eb01260954a0d80710cd619cca718ccf0a5236e2049c01b0082578c3b880930cfa02741ce852905c631a2049c04100e306f404e404180360104aa9929102f9010600d95e300ba1dc43cb879d15be33d4aee867d00820064a9987b90d660c2c6ba833d097e2f6c48c802b07b218c4597837917b9010600d95e300ba2b7caee8c3700e2006caf1805d15be1d54379877117a2029c1b483e3008101c600d95e300ba2b7c4ae8093014d006e00d8d3b00ba1eb4a6c8ad1003634ec02e8ae3003634ec02e8ad70bde0e6c00d8d3b078e1bccaef895310ce253c8e589570fe601c44a888ed0ee21d5c1b687ad29b202bc25f803f256618fc21d925707ea0c1c06d81bb06d6214c10240af8eae0c2caef895111da254c4818673147247dc66181ff06ce48b406a4071878e577c4a9890300361eb4a6c8d3b00ba1e7401583d900462b8456a85531472386421481ff24b6035200dc39b0ee2006c038809d0a520b8c5b684bf0fae06f2038ce1700371eac02e801b16623544571401b8f560e6c012801b014e001404e8b2106d201c401184bf079207a2053c05d0ee22f441b48759014e612c4ac8935125a0f0c1e48903235212fc0588b2f069200b40578bdc8163162cc11864f085207fc5ee925b015f49f45ef40a7814e0a9c1e480ae80371eac02e87710f2e35441c38263159e02c40568adb15b21d644a885e50a5e23b4a44801b23ee19ac56f8ae126a2309493440a78cd619cc05340af86d21ccc5134093abbe255c3f9895111da254c48193430ee21d54367867d2a763a9c4fa836d309618cc16f82ef08be26845de898d14722f5a02ec0af031e024c00f80af084601741348b030bde12fc047c39f0ee249bc4a791cb06fe0c1c9f081091a16254c433949d1a8224b44b9836d10b21a9c17094591286359c047836b01b606ec41c883b101a20c4422947302fe06ac4bb8ee50db6077413a405d81260172057c093003e2cc4057879d0056007c5d4824b073e0f1c057830b0126007c13486f9255252744a9894f1206472c9f0817b018602f405d866b018224f405f8b5a81870f6405f80c3257206b46b9814703d616da061c1b507ee0d9c0e68dd5018102fe1ec870f01a6604c0d9860d028e00bc6b840bb878e4aa44a791cb27c205ec37c89731a8224b4313839f0ee2092ca4e836d07b202bc18582a704d202f405d84cb1432034cc09916d201206fc33c80c7017e3f7a05ec3d924be005c95c40bb878e4aa400f8b7d12a2232c5b684e108622d6a05cc3c71112342a057c093003e09a41dc804d135e2cc44d595e305e2)))) (q (q (ReplayFast.packedGroup 6 0x14192401180260f0c00a87d5000a004c2a880011522004400280390d2648cc17c83c3217e0fa461c80d3228237b41a7857309e1004600280390d2648cc1188c5100222b1a00ac00500721a4c91982f904621c3c62882d48027154402980050002004c0108b8d046216142a88a91002a45a2010c001002600e456d8015000a08c42a88b8b04ce0ba45c6858500424402009c0050026154400a8037008208c201bc00504ce143400282310072008488082e91b950086002823100721a4c91997bd18a2210a009c0610072004c02b4011807200140084015800a08c40328039079e00542de8ad7048e16a200ac0630f7600e400280150736569c56e4015800a08c403285bd164a018c002823100ca1f1c2de852f118e1de42ef87c512a6217c01b89570fe6253c8e5895111da23343f8803906fe2dbc2978a950b0a520c01092dd002a0fe40758604806f00141188037007626cc61a898280cb000401c8adb00c6001411885df0ef21f144a98b8d0b0a0f6425f82e112ae1fcc4a888ed1196217c03283f9079e2ca40108cc480cb00e40008adb073e0f3c59440638002018c1ee8b9080c70f74030c005016d01768b7842d217d014e002859a8073001401a800d1a76015201ac005046200045614013800a010a000c053006a009c0008085004e000402987bb00260014bcf851d14fe00e42f087e12325014e01a802716fa5e7c7128b6c80970d4c25f403980021eec0098097167100d600280010f761f8401385df0aa2166c2869198804306dc0dc872d0e46157c2ae878f002a0fcc01c803504ea256a00ac72306122e543c7813700ca20aa000c0050462000400a819316990056aa78001176a1ba40028c03093e079404683b8802347cc19c40018026001400880012a0e0e22000c0110b3e004c002851d191e2c4c4f4975f0b660cec39f93f7097e00fc17383b716622ec4000804a8023014c0028011097e0f7c00a401180a6167c00980050042004402e800d315a013400c806116b60c2c5a388d70182166c4ed406182620b9c59c83972f5e1c145a2405d80ba2ec2010c0050041014e030859f0026012c0068b33036a2ec43b6809f097e325c029406180c2019c03180052bd2613403081e3302a143401f911080cf0184002801900260edca99807d07ba019c1db800510d201ac9fa806922ca1cd41f1915080cf0edc002950729e223947198aa680c70014af4801300a66134031981509f9018e2fe85f32231018600296c480a756dcba68c7c80435e7c6c7401b84960e7c3cd86f50a060ba493686d5122e247c8e5885b18421fcc9f0837f304211f4240848507f20c241838cc10121005651d8d8e802700540268013000a5ef43f04015802a006c25f8b6d004235bc1e48b31073a0c1466286590eee2df40a28ba880435ef45da401b863a12546ca800518a60ee4a2697bd046200348e980c10a1a166c5dc85df22a9005618e8495000a08c400a8d9518a651341dc801b2ebe0ba412988c480372f64c248469092a3654002823107725d7c8e9976d01064bec2ce86b6802b5ef400684bf1ade2ee437b82e7000a08c400f80ad12a6253c47b91cb238a5abc045400d80a60034bde859f06d2000418e8005046200545a98b5b02322d44133858500da006c689975515aa0ba4010401b80a60014118800d0eea46c42c2892d1192018496e40158996014c0028231001a167c131801500da17645ba4015801a098c18980530f020014118859f07ae0da43ac801506be198409a801b236224b446493930079006e0ff8b7d0236608c25f821716f50056006826300a65d5426580050462167c18e8f551f5232fc97685250126014c0028231001a167c1eb91b10b0a24dc3f880150a0602045c540158c0a45841f59110801b0da40008053063a1d64002802702fa2cc400680c104ce46c42c2893511ee018c59180090dea140c2ee8077276a2c849368b2d165e1ba456887052aa6032c89e8f551f525a3c29280150166130417f88370c7a1022006c001063a2cc4013805329ae554425f84cb00365e7c1f74001863a014c1bb800d04d20da4ac380012f7a0e8c00283b9097e55442cd80670a1a449a033c49927e5008600280211eaa3ea4976852517fd008600290e9198e314489c400180e6009c00683a304d20c143cd8377063a1d6401080c107721dd48d88001125e51245b6402180e600142cd8369001a009cac380530746092c182875905d21b544b893710042074403386e30ece49a4c178243048243a42f890ea80e70da400695870416014a006c005001a08c2031d7bd00a50036006807300c62b8a039c0532f7a0014c568369060a1e6c1bb831d0eb2538425f955104ce03043ba852b016a3d447aa8fa91a26149477686011f35018e02997bd06ee0c7400280630182554425f94fd07ba05340da88692b023ea41d74063800a0da4182879b0eb215443ba91b10a5624bc05a89ff0c3a0f1425f80151751003656b8b6d00a65ef41ce8759060a0da41bb805329c212fcaa880c1236224bc436832d125a23242c287750e960034247806d00c614bc5b24063ac52157a029c00500c61dc4029807304c60da404a895111da612c535866b013600b4a0c84bf170a0df4592409b800a08c4031877100a601cc04a895111da46bc2c7984b06d229ac43789531206253c131809b0df2) (q (ReplayFast.packedGroup 6 0xf1c2f2942312a223b4c148076802f19ac00accc3007d001600280130032001c0168055007e14a4026801527ea008200ac0550052005433e8036802b00a4118802d007e14a402681e300a60c2c3b883c7002e309c1b388b700ed00160098231000e0154016877100320f1c01a80630cd60014014801d009a0c2c0f18053007e005400bc935125a4d0c8d492d32552619401c803d27fa00ea00ac14d0eaa19ac613878b06ce15fc91692d90ae9001602b800700aa00b400c83c7001a00149f18015125a46a4aef8036802b11cc003801304620014185866b00aa00b43b880170d6a14dc0a6805b0029005e0098231000a001c185866b0f0e01540168771029a005439d81bf008d0056309803f0afe1d5c3c540138bde0184002800d000e01540168771006e02b44a888ed0026030403a802927ea19ac986803e8027001c2f78061000a078c02985bd007d001e00c8015000e1dc41e38c3d00f60c0c1d087e900921d4c00983d916b61bfc012926f24ba22dc4a786a5002e472c5f08382804b030400983d9003200540038771078e30f403d8305009a0084bfe830307421fa402486ff1bfa17a4ba289510d9a232c42384cd00ca07ec02b94f322bd001e02480150ea6004c020823100320e840128007004e013c5b0830b07b201440608a63012a251c4a2890311da2ed470c97fb014501460358018809f24a40094049802a004c020823100320e84024802512521d4c5da8c67128e240c1ec83490c9e2eba012c02501250126010801300320e840208231002a0f1c3f48049143201e2024c70f0e922d1c2e78b6c802b006400a8bb9176202b44a787ef12d62dba00ac0410091004e0208231011a006425f80210742004c5dc8015174e4dcc4a388f72fe62ed200ac099012e0302009c019097e0e8450886d10026197400c83a114221b445b640138042006425f83c50742284404d892d009e112c3a98c3d0ee20054026986902f6060c06080510dba1b4469684bf00260062028c6d70da2330c33593f51741013e00c83a1097e006450886dd1692004ca3d8b8c8027004c2a595b6808362640278019008201441e38be480a301040278019074202143f4808a809f01042f780190742016401381e30182022c1e387e90bbe027a020c5ef0035008602b800c8033006459080ab00810066039801900922cda00cc04f0042013c028804d061601f45968b2500322c8c1cd8041014e4f8c9fa9385083a4e8a03ecb3100e608c400c8b23143212fcaee8b3280332ccc3b8804f00820064598404f966201cc118804f011a2cda027c04116661d4c0278c6680e717bc03e4049811a08c200cc051009a0c2c368804900320e6c0e98b2903c6030493e8951135a23b459686e5164a320451e8cac80930204028804d073602bc0248039007e015c0108bef005201fc6ae8072815f0e8463040a381462eba055c5cf1649014618e8050814f1c1c2e28279165102960268057004e014400340a38ee229a204fc09f176a0e1c598803701460f6425f8a2f03ae5e9c33840a380ae45ba04fc38707ba5ef451d88692fce2d6c060844d1751027656d80a90095026e12783cb0e021f0a03ccb8b006e171c5a3403394ae01e2008c011006502565dc802d13764dcc5748099174d01ae5b9806b000e00b41bb8095004d02665dc802d16e602640268c5727ea2cdc3358cc3125e1fbc4b58bb481332dcc035802d063a0eac0038027005a09645b98c4718e5025e131802d16e601ac002809583c631ca049c41b00c102463b8894512a24f2c6d3408d804a53ba045c14b005902162e08b8a80a301441d580408003000417e405980020162041c00101c500c60008030809300040244081800231ba03ec001019901de000864880e700045f9406d80025dda035c0012fa901a60008c1e80cf00041ca4065800213b2031c0011371018600087dc80af0004052405580022eda029c001171d012e0008ae6808700045c0404180022cd201fc00116e100f60008bac807700045af403980022d2a01bc001176500d600089bc805b00045dd402980022e92013c001077900860008c06803700044384015860a1e544a8894f124a1fbc34f4013af3e1de40bc401180020f02006c00101310016000804d077a001c4208cda8003003401c800115b60014118800d0072372a006c013000200f4592800d16e600445b1800504622db44c389832f7a55445a78015097d00360138013002200e40008b6316ca00f42ed8b250496600c1e3859310ce00341858b6f0ee2508c4a791cb18961c8c00d84bf014607340168b4f06ce2dac37f802080371c0400d400d8026000401e8b2500222d8c013800d161900866de85ff1335006e17082b3128607fc1b3922c801b00045b285db001a02e41be8dc3005a31b2009c0050086004a00ac3c50035004e008800116ea2e3400687570052004c3bf830b2f5e0f740a697610e0a0d941b38b8918e22e2a009c001171a2e440068029061600445ba8771001a00a40008005012a25444768a6b06ce0734025922c8023008400983c30022005402e8039000a0114153823117e22e4ca858ff101fa32a40779193202e2a044ce40158042005401a4021800a08c42a8800115225ef40364015802a0014006805504621614008855100a61bf439f803927ee00fc88c4015800a1f82008c0110072) (ReplayFast.packedGroup 5 0x2e00d85c502410026131800480074cb400b9037079e096492680090516002c25f926703fa356c00680570006007453c805d03de56b2005c05700060b9c0064009a06e098c531825924fe05ec926839b265a01340058021001212fc0128027001a1bdc01187c10026253c23d87ef24c21d7c03b805480271c043e08951129e255c47688db0fe656c40298b8d1326265c0c583c900260b946c68a7506da46bc63d85872055009e5bf804317062dd41e485c10eb20da46c687010b8a27745418c2f01ce234a012c00d0dde298c01380230f82253c3f7875f00aa0f24173836918f5008e5dc802d19e6160c5b94009801600840ff825924fe06140bd924d073640dc1e78263265a013461682170046002401286ef001a009c0148697177200b45b083ed175d00a64a9894f12061fbc3af8082804f2dfc0218be31705009612c88bf28165b94006829f00ae1b9c00e4009801a0b1400488bf00de2cf2011c18524ce1c3c04382930719008612c927f030a098c996924d0f46178c01084bf005e499c387893280434cb413185e31522015c12c927f030a4afc131800d054e0b9c00194292f2208cc2ac8c65065213c430b827d29820854c28400b84b249fc0c29037079e098c996924d009a0c4c3d181cf0042178c190800d097e015c17380030526002ca149791040204ac9759275305a320c6d9402184b249fc1899037079e49340068057004202240cb805c8043015c00580210f0a377c6764021b05a0072005c7311bbe002a00ecc830d22467200dc19116e5006600f804a802746c42ef88ed0025005e046806c802b023400b4013800e0242006cb6d006e17140188de12a9e0012000c00d0736001400997cb0001004e16f97f71ad1003600180151fc209c400d8007073600340094015802a0e6c1f290a501ea00146d7922a802b01341ce83a907360064be5801480370a3c89940178f020f5c0344015800e012a009c04b00660012006c04b27b20012003c3ad000e02746468004800f00141cd87a8800b0014046801b000b00640038013000a030400a802d00aa007401e8017097e468c1a48057014a4f0c9f1800c802f1dc41e3824f0e0256d40478951129e012c47691cb2d5e005a00ec019000e004c00280c1002a00b41e380550df24aa44a8894f11da472c00e84bf049e023cb57804b002f013400b93f4803b001c0168019078e4aa44a888cb000a030402a801d007617a421884e1007d0076003802d004600da00ac02d078e0154014801d007a4aa4337895111da005200ec05500c600b401a8029003a013401080530f4200ac03b402180c600b401a8029003a013418587550ee2))) (q (q (ReplayFast.packedGroup 3 0x97c5df8009000a00545c88b830f460042007c003000a015c25f8045055e4f640264003800a015c00780030089003e00b80130736006c0048005002a1e8c397942702f6003c9ec804d0ebe061c49f8b8317222364008c5c7169a017c3a395b109062d82007c005002e509c0c4872f0636006c335801500ae004409085c700e218ac007801f0151006e00283130012001400a802d015a255c3f989511196254c47b801904b2010c3bc8063006a1e8c0098399073605ec0c680530bca14bc1c7832f0d46120c01c803b0dda486c3a3803d097e19dc33a83c9112a52fc54a82d0802f0c4c0024013800a015c9ee939d0089) (ReplayFast.packedGroup 2 0x240028015000e00b400c86ed093e010c00580530bca14bc05689570fe62544465895311ee240c12c877900061e8c02b84cb24361d1c01e84bf14da0b9c1e4842f0d3a000454a80a107f1002eb9a8004800f001400a800f04be001c033818d0015001e0029735000a001c9ec804d0ebe24fc46c8187001e)) (q (ReplayFast.packedGroup 1 0xf3c00280150006001c01686f3015a254c47b8009000202049238717102e12fa004c009000e010c0058053000a0054016801904b200ec2418a988003) (ReplayFast.packedGroup 0 0xd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40969 : (runProg 6 (evenMask 217) (s40969,get4 s40969 0) p40969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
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
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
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
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h111 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z6980,(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z4230,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1680,(R Z5150 u106 106),Z1680,Z1680⟩,⟨(R u46 Z2469 46),Z5823,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u68 Z171 68),Z3589,(R Z7395 u111 111),(R u68 Z171 68)⟩,⟨Z1104,(R Z4606 u120 120),Z1104,Z1104⟩,⟨(R u53 Z1883 53),Z5291,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2680,Z6070,Z2680,Z2680⟩⟩,⟨⟨Z387,Z3787,Z7655,Z387⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4781 u14 14) u78 78) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2034,Z5560,Z2034,Z2034⟩,⟨(R u53 Z2821 53),Z6370,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4008 u14 14) u78 78),(R (R Z7816 u64 64) u111 111),(R (R Z622 u14 14) u15 15)⟩,⟨Z1470,(R (R Z4874 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2243,Z5730,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6594,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,Z7077,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4390,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,Z5177,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5848 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3637,Z7455,(R u65 Z214 65)⟩,⟨Z1126,Z4676,Z1126,Z1126⟩,⟨(R u46 Z1926 46),Z5333,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2723 53),Z6142,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z450,Z3833,(R (R Z7686 u64 64) u111 111),Z450⟩,⟨Z1296,(R (R Z4814 u14 14) u78 78),Z1296,Z1296⟩,⟨(R Z2079 u120 120),Z5661,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2917 57),Z6430,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4026 u14 14) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1504 32),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5757 u106 106) u120 120),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6666,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3475,(R Z7149 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4506,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,Z5227,Z1805,Z1805⟩,⟨Z2607,(R (R Z5870 u120 120) u124 124),Z2607,Z2607⟩⟩,⟨⟨Z281,Z3692,(R Z7488 u64 64),Z281⟩,⟨Z1160,Z4706,Z1160,Z1160⟩,⟨(R Z1972 u110 110),Z5392,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2745 117),(R Z6222 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3874,(R (R Z7731 u64 64) u111 111),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1338,(R (R Z4842 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2140,Z5685,Z2140,Z2140⟩,⟨(R u121 Z2938 121),(R Z6489 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4045 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5063 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2351 46),(R (R Z5779 u106 106) u120 120),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3232 u64 64),(R Z6745 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3534,(R Z7256 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z4556 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),Z5263,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z5998,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z345 4),Z3745,(R Z7604 u64 64),(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),(R (R Z4763 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2003,(R Z5416 u124 124),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6309,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3981 u14 14) u78 78),Z7782,(R u4 Z564 4)⟩,⟨(R u91 Z1391 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2213,(R Z5711 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2954 57),Z6538,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z891,(R Z4178 u124 124),Z891,Z891⟩,⟨(R u32 Z1607 32),Z5107,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2409,(R Z5798 u120 120),Z2409,Z2409⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z6855 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R Z7006 u111 111),(R u1 Z10 1)⟩,⟨(R u91 Z945 91),Z4246,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1698 65),(R Z5156 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z5830,Z2498,Z2498⟩⟩,⟨⟨Z175,Z3596,Z7428,Z175⟩,⟨Z1110,Z4614,Z1110,Z1110⟩,⟨(R u53 Z1891 53),Z5297,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2689,(R Z6090 u111 111),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z404 1),Z3799,Z7661,(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),(R (R Z4787 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2044,(R Z5568 u120 120),Z2044,Z2044⟩,⟨(R u117 Z2845 117),Z6379,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z7830 u111 111),(R u79 Z639 79)⟩,⟨Z1476,(R (R Z4878 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2254,(R Z5740 u124 124),Z2254,Z2254⟩,⟨Z3072,Z6606,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,Z7087,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4414,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z5185,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5855,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,Z3644,(R Z7465 u111 111),Z228⟩,⟨Z1134,(R Z4684 u124 124),Z1134,Z1134⟩,⟨Z1937,Z5356,Z1937,Z1937⟩,⟨(R u53 Z2728 53),Z6162,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3841,Z7695,(R Z466 u14 14)⟩,⟨Z1305,(R (R Z4818 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2083,(R Z5666 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6453,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4032 u14 14) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1511 32),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2297 46),(R Z5762 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3195,(R Z6678 u111 111),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,(R Z7164 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4514 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1815,(R Z5231 u120 120),Z1815,Z1815⟩,⟨Z2611,Z5947,Z2611,Z2611⟩⟩,⟨⟨(R Z306 u15 15),Z3716,Z7510,(R Z306 u15 15)⟩,⟨Z1165,(R Z4726 u124 124),Z1165,Z1165⟩,⟨(R Z1976 u110 110),(R Z5399 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2751 117),Z6242,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3879,(R Z7738 u111 111),(R u79 Z532 79)⟩,⟨(R u91 Z1372 91),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2151,(R Z5694 u120 120),Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z6494,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4122,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1562 32),Z5068,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2359 46),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3237,(R Z6790 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3550,(R Z7275 u111 111),(R u4 Z158 4)⟩,⟨Z1076,(R Z4570 u106 106),Z1076,Z1076⟩,⟨(R u68 Z1851 68),(R Z5271 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z6018 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3754,Z7638,(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),(R (R Z4767 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,(R Z5532 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2787 117),Z6322,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3985 u14 14) u78 78),(R Z7788 u111 111),(R u68 Z580 68)⟩,⟨(R u32 Z1407 32),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2223,(R Z5716 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2979 121),Z6546,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z897,Z4190,Z897,Z897⟩,⟨(R u32 Z1612 32),Z5113,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2418,(R Z5804 u124 124),Z2418,Z2418⟩,⟨Z3323,(R Z6866 u111 111),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R Z7013 u111 111),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),Z4266,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1720,Z5164,Z1720,Z1720⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5835 u124 124),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u1 Z192 1),Z3616,(R Z7433 u64 64),(R u1 Z192 1)⟩,⟨Z1116,Z4630,Z1116,Z1116⟩,⟨(R u117 Z1907 117),Z5305,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6110,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3806,Z7673,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z4791 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,Z5579,Z2056,Z2056⟩,⟨(R Z2857 u120 120),(R Z6398 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z645,(R (R Z4016 u14 14) u78 78),(R Z7840 u111 111),Z645⟩,⟨Z1495,(R (R Z4882 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2264,Z5746,Z2264,Z2264⟩,⟨(R Z3077 u64 64),(R Z6626 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R Z7115 u111 111),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4480,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R Z5190 u124 124),Z1782,Z1782⟩,⟨Z2581,(R Z5860 u124 124),Z2581,Z2581⟩⟩,⟨⟨(R Z254 u14 14),Z3652,Z7474,(R Z254 u14 14)⟩,⟨Z1146,(R Z4694 u120 120),Z1146,Z1146⟩,⟨Z1951,(R Z5373 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2736 53),Z6178,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3860,Z7703,(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1325,Z1325⟩,⟨(R u57 Z2102 57),(R Z5670 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),Z6459,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z4036 u14 14) u78 78) u120 120),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1531,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1531,Z1531⟩,⟨Z2321,(R Z5767 u106 106),Z2321,Z2321⟩,⟨(R Z3205 u110 110),(R Z6688 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R Z7172 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z4530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),Z5251,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z5966,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z322 79),Z3726,(R Z7530 u64 64),(R u79 Z322 79)⟩,⟨Z1175,(R (R Z4754 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1982,(R Z5404 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6262,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3883,Z7757,(R u4 Z548 4)⟩,⟨(R u91 Z1376 91),(R (R Z4850 u14 14) u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2189,(R Z5699 u124 124),Z2189,Z2189⟩,⟨Z2946,Z6513,Z2946,Z2946⟩⟩,⟨⟨Z864,(R Z4150 u106 106),Z864,Z864⟩,⟨(R u91 Z1592 91),Z5074,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z5787 u106 106) u124 124),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3259,Z6823,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,(R Z7304 u111 111),(R u68 Z163 68)⟩,⟨Z1090,(R Z4582 u106 106),Z1090,Z1090⟩,⟨(R u68 Z1859 68),Z5278,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z6034,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z366 68),Z3763,Z7643,(R u68 Z366 68)⟩,⟨Z1205,(R (R Z4773 u14 14) u78 78),Z1205,Z1205⟩,⟨(R Z2025 u111 111),(R (R Z5547 u106 106) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2807 53),(R Z6338 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3994 u14 14) u78 78),Z7797,(R u68 Z587 68)⟩,⟨(R u91 Z1422 91),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2235,Z5720,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z6562,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z905,Z4210,Z905,Z905⟩,⟨(R u32 Z1620 32),(R Z5134 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2455 46),Z5809,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3337,(R (R Z6882 u64 64) u111 111),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7038,(R u65 Z21 65)⟩,⟨Z966,Z4296,Z966,Z966⟩,⟨Z1736,Z5171,Z1736,Z1736⟩,⟨Z2507,Z5842,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z207 65),Z3621,Z7442,(R u65 Z207 65)⟩,⟨Z1122,Z4646,Z1122,Z1122⟩,⟨(R u117 Z1914 117),(R Z5310 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6126,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3828,(R Z7679 u111 111),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z5656,Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6414,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4020 u14 14) u78 78),(R (R Z7847 u64 64) u111 111),(R u79 Z734 79)⟩,⟨Z1499,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1499,Z1499⟩,⟨Z2275,(R Z5751 u124 124),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6646,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3469,(R Z7127 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4494,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1794,Z5201,Z1794,Z1794⟩,⟨Z2600,(R Z5865 u120 120),Z2600,Z2600⟩⟩,⟨⟨(R Z276 u78 78),Z3684,(R Z7480 u111 111),(R Z276 u78 78)⟩,⟨Z1155,Z4701,Z1155,Z1155⟩,⟨Z1963,(R Z5381 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z6202,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3864,Z7718,(R Z515 u15 15)⟩,⟨Z1331,(R (R Z4838 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u121 Z2126 121),Z5679,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z6474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4041 u14 14) u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z4902 u14 14) u78 78) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2346 u110 110),(R Z5774 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3209 u110 110),(R Z6710 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3527,Z7200,(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),Z4546,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),(R Z5258 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,Z5982,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3733,(R Z7566 u64 64),(R u4 Z335 4)⟩,⟨Z1179,(R (R Z4759 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1992,Z5411,Z1992,Z1992⟩,⟨(R u53 Z2759 53),Z6294,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3907,(R (R Z7767 u64 64) u111 111),(R u4 Z557 4)⟩,⟨(R u91 Z1387 91),(R (R Z4854 u14 14) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2200,(R Z5703 u120 120),Z2200,Z2200⟩,⟨(R u57 Z2950 57),(R Z6529 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z885,Z4162,Z885,Z885⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5087,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2403,(R Z5792 u120 120),Z2403,Z2403⟩,⟨Z3293,(R Z6838 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3583,(R Z7361 u64 64),(R u68 Z167 68)⟩,⟨Z1099,Z4592,Z1099,Z1099⟩,⟨(R u68 Z1864 68),Z5285,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2674,Z6050,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z373 68),Z3780,Z7647,(R u68 Z373 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4777 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2029 u111 111),Z5552,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z595,(R (R Z4003 u14 14) u78 78),Z7806,Z595⟩,⟨Z1448,(R (R Z4870 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2239,Z5724,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z6570,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z914,Z4220,Z914,Z914⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5144 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2461,(R Z5814 u124 124),Z2461,Z2461⟩,⟨Z3352,(R Z6945 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R Z6981 u64 64),(R u1 Z5 1)⟩,⟨Z940,Z4234,Z940,Z940⟩,⟨(R u65 Z1689 65),(R Z5152 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z5826,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z172 68),Z3591,(R Z7397 u64 64),(R u68 Z172 68)⟩,⟨Z1105,(R Z4608 u120 120),Z1105,Z1105⟩,⟨(R u53 Z1885 53),Z5293,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2681,Z6074,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R Z7657 u111 111),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z4782 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2038,Z5561,Z2038,Z2038⟩,⟨(R u53 Z2822 53),Z6374,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4009 u14 14) u78 78) u106 106),(R Z7817 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1471,(R (R Z4875 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2245,Z5732,Z2245,Z2245⟩,⟨(R u121 Z3039 121),(R Z6598 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R Z7079 u111 111),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4398,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1762 u106 106),Z5178,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5849 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3639,(R Z7458 u111 111),(R u65 Z218 65)⟩,⟨Z1127,(R Z4678 u120 120),Z1127,Z1127⟩,⟨Z1928,Z5335,Z1928,Z1928⟩,⟨(R u53 Z2724 53),Z6146,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3835,(R Z7687 u64 64),(R Z461 u14 14)⟩,⟨Z1299,(R (R Z4815 u14 14) u78 78),Z1299,Z1299⟩,⟨(R Z2080 u120 120),(R Z5663 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2918 57),(R Z6438 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4028 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1505,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1505,Z1505⟩,⟨(R Z2293 u124 124),(R (R Z5758 u106 106) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6669 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,Z7152,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4508,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,Z5228,Z1808,Z1808⟩,⟨Z2608,(R Z5871 u120 120),Z2608,Z2608⟩⟩,⟨⟨(R Z302 u15 15),Z3696,Z7502,(R Z302 u15 15)⟩,⟨Z1161,(R Z4714 u120 120),Z1161,Z1161⟩,⟨Z1973,Z5395,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z6226,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3875,(R Z7732 u64 64),(R u79 Z526 79)⟩,⟨Z1339,(R (R Z4843 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2145,Z5691,Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R Z6490 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z811,(R (R Z4046 u14 14) u78 78),Z811,Z811⟩,⟨Z1553,Z5064,Z1553,Z1553⟩,⟨(R u46 Z2353 46),(R (R Z5780 u106 106) u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3233 u64 64),(R Z6761 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3536,Z7263,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z4558 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R Z5264 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,Z6002,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z346 4),Z3746,Z7633,(R u4 Z346 4)⟩,⟨Z1186,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1186,Z1186⟩,⟨Z2007,Z5525,Z2007,Z2007⟩,⟨(R u117 Z2784 117),Z6310,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3982 u14 14) u78 78),(R Z7784 u111 111),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2215,(R Z5712 u106 106),Z2215,Z2215⟩,⟨(R u57 Z2955 57),Z6541,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z892,Z4182,Z892,Z892⟩,⟨(R u32 Z1608 32),Z5108,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2412,Z5800,Z2412,Z2412⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z6860 u111 111),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z7008 u64 64),(R u1 Z12 1)⟩,⟨(R u91 Z948 91),Z4247,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1700 65),Z5158,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2499,Z5831,Z2499,Z2499⟩⟩,⟨⟨(R u1 Z176 1),Z3613,Z7429,(R u1 Z176 1)⟩,⟨Z1113,Z4618,Z1113,Z1113⟩,⟨(R u117 Z1900 117),Z5298,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,Z6094,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z415 65),Z3800,Z7665,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4788 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2046,Z5570,Z2046,Z2046⟩,⟨(R u117 Z2846 117),Z6382,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4013 u14 14) u78 78),(R (R Z7831 u64 64) u111 111),(R u79 Z640 79)⟩,⟨Z1479,(R (R (R Z4879 u14 14) u78 78) u120 120),Z1479,Z1479⟩,⟨Z2256,Z5742,Z2256,Z2256⟩,⟨(R Z3073 u64 64),Z6610,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7108,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4470,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1768,Z5186,Z1768,Z1768⟩,⟨Z2560,Z5856,Z2560,Z2560⟩⟩,⟨⟨(R Z249 u14 14),Z3647,Z7466,(R Z249 u14 14)⟩,⟨Z1135,Z4686,Z1135,Z1135⟩,⟨(R u46 Z1939 46),Z5357,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2729 53),(R Z6166 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3854,(R Z7696 u64 64),(R Z487 u78 78)⟩,⟨Z1310,(R (R Z4819 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u57 Z2086 57),(R Z5667 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6454,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z4033 u14 14) u78 78) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u32 Z1513 32),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2299 46),(R Z5763 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3197,Z6682,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,(R Z7166 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4515 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1816,Z5233,Z1816,Z1816⟩,⟨Z2613,Z5954,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z315 79),Z3719,(R Z7511 u64 64),(R u79 Z315 79)⟩,⟨Z1166,Z4730,Z1166,Z1166⟩,⟨Z1977,Z5401,Z1977,Z1977⟩,⟨(R u117 Z2752 117),Z6246,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3880,(R Z7740 u64 64),(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),(R (R Z4847 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u46 Z2153 46),(R Z5695 u124 124),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u121 Z2943 121),Z6502,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4126,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R Z5069 u120 120),Z1568,Z1568⟩,⟨(R u46 Z2360 46),(R (R Z5784 u106 106) u120 120),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3244,(R Z6792 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,(R Z7282 u64 64),(R u68 Z160 68)⟩,⟨Z1077,(R (R Z4574 u106 106) u120 120),Z1077,Z1077⟩,⟨(R u68 Z1853 68),(R (R Z5273 u106 106) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6022,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R Z7640 u111 111),(R u4 Z353 4)⟩,⟨Z1198,(R (R Z4768 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2016,Z5535,Z2016,Z2016⟩,⟨(R u117 Z2788 117),Z6326,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3986 u14 14) u78 78),(R Z7790 u64 64),(R u68 Z581 68)⟩,⟨(R u32 Z1412 32),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2224,Z5717,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6549,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z899,Z4198,Z899,Z899⟩,⟨(R u32 Z1614 32),Z5127,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2423 u15 15),Z5806,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3325,(R Z6871 u111 111),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,(R Z7021 u64 64),(R u1 Z16 1)⟩,⟨Z956,(R Z4274 u106 106),Z956,Z956⟩,⟨Z1729,Z5167,Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u111 111),Z5838,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u1 Z193 1),Z3617,Z7438,(R u1 Z193 1)⟩,⟨Z1117,(R Z4634 u120 120),Z1117,Z1117⟩,⟨(R u117 Z1909 117),Z5306,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6114,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3823,(R Z7675 u111 111),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4792 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2058,(R Z5582 u120 120),Z2058,Z2058⟩,⟨Z2878,Z6402,Z2878,Z2878⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4017 u14 14) u78 78),(R (R Z7841 u64 64) u111 111),(R Z650 u78 78)⟩,⟨Z1496,(R (R Z4883 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2267,(R Z5748 u120 120),Z2267,Z2267⟩,⟨(R Z3078 u64 64),Z6630,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3443,(R Z7117 u64 64),Z35⟩,⟨(R u68 Z1002 68),Z4482,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,(R Z5191 u124 124),Z1787,Z1787⟩,⟨Z2582,(R Z5861 u124 124),Z2582,Z2582⟩⟩,⟨⟨Z264,Z3671,(R Z7476 u111 111),Z264⟩,⟨Z1151,(R Z4696 u120 120),Z1151,Z1151⟩,⟨Z1954,(R Z5376 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6182,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3861,(R Z7704 u64 64),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z5675,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z6462,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4037 u14 14) u78 78) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1533,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1533,Z1533⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5768 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3206,(R Z6702 u111 111),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,Z7190,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z4534,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),Z5253,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2636,Z5970,Z2636,Z2636⟩⟩,⟨⟨(R u79 Z327 79),Z3727,Z7533,(R u79 Z327 79)⟩,⟨Z1176,(R (R Z4756 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1984,(R Z5405 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6266,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,(R Z7758 u64 64),(R u4 Z551 4)⟩,⟨(R u91 Z1377 91),(R (R Z4851 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2194,Z5700,Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z6514,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z871,(R Z4151 u106 106),Z871,Z871⟩,⟨(R u79 Z1593 79),(R Z5078 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z5788 u106 106),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R Z3260 u111 111),(R Z6826 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3570,Z7334,(R u68 Z164 68)⟩,⟨Z1093,(R Z4584 u106 106),Z1093,Z1093⟩,⟨(R u68 Z1860 68),Z5280,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,Z6038,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z367 68),Z3775,Z7644,(R u68 Z367 68)⟩,⟨Z1209,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1209,Z1209⟩,⟨Z2026,(R (R Z5548 u106 106) u124 124),Z2026,Z2026⟩,⟨(R u53 Z2808 53),Z6342,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3996 u14 14) u78 78),(R Z7800 u111 111),(R u68 Z589 68)⟩,⟨(R u91 Z1423 91),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2236 u111 111),(R Z5721 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),(R Z6565 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z908,(R Z4214 u106 106),Z908,Z908⟩,⟨(R u32 Z1623 32),Z5137,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2456 46),Z5810,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3339,(R Z6883 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7048,(R u65 Z22 65)⟩,⟨Z970,(R Z4298 u120 120),Z970,Z970⟩,⟨Z1744,Z5173,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5843 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3632,Z7447,(R u65 Z208 65)⟩,⟨Z1123,Z4648,Z1123,Z1123⟩,⟨(R u117 Z1917 117),Z5312,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6129,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3829,Z7680,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z5658,Z2071,Z2071⟩,⟨(R Z2884 u64 64),Z6418,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4021 u14 14) u78 78),(R Z7848 u64 64),(R u79 Z736 79)⟩,⟨Z1500,(R (R Z4887 u14 14) u78 78),Z1500,Z1500⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5753 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6653,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3470,(R Z7136 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4496,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1796,Z5206,Z1796,Z1796⟩,⟨Z2601,(R Z5866 u124 124),Z2601,Z2601⟩⟩,⟨⟨Z277,Z3689,(R Z7482 u64 64),Z277⟩,⟨Z1156,Z4702,Z1156,Z1156⟩,⟨Z1966,Z5383,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z6206,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3866,(R Z7722 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨Z1335,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1335,Z1335⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),(R Z6481 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4042 u14 14) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1548 u96 96),(R (R Z4903 u14 14) u78 78),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2347 u111 111),(R (R Z5776 u106 106) u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3211,Z6716,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3528,(R Z7224 u111 111),(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),Z4550,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z5259,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,Z5989,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z339 4),Z3735,Z7576,(R u4 Z339 4)⟩,⟨Z1180,(R (R Z4760 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1995,(R Z5413 u120 120),Z1995,Z1995⟩,⟨(R u53 Z2760 53),Z6298,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3977 u14 14) u78 78),(R Z7768 u64 64),(R u4 Z560 4)⟩,⟨(R u91 Z1388 91),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,(R Z5704 u120 120),Z2207,Z2207⟩,⟨(R u57 Z2951 57),(R Z6530 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z887,Z4166,Z887,Z887⟩,⟨(R u91 Z1597 91),Z5103,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z5794,Z2404,Z2404⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6846,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3585,(R Z7367 u111 111),(R u68 Z168 68)⟩,⟨Z1100,Z4598,Z1100,Z1100⟩,⟨Z1871,Z5287,Z1871,Z1871⟩,⟨Z2675,Z6054,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z377 68),Z3783,(R Z7649 u111 111),(R u68 Z377 68)⟩,⟨(R Z1231 u120 120),(R (R Z4778 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨(R u53 Z2818 53),Z6361,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z599,(R (R Z4004 u14 14) u78 78),(R Z7807 u64 64),Z599⟩,⟨Z1450,(R (R Z4871 u14 14) u78 78),Z1450,Z1450⟩,⟨(R Z2240 u111 111),Z5725,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3013 57),Z6578,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z915,Z4222,Z915,Z915⟩,⟨(R (R u32 Z1631 32) u64 64),Z5146,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2463,Z5818,Z2463,Z2463⟩,⟨Z3353,Z6953,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z6991 u64 64),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),(R Z4238 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5153 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z5827,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3593,Z7423,(R u68 Z173 68)⟩,⟨Z1107,(R Z4609 u124 124),Z1107,Z1107⟩,⟨(R u53 Z1887 53),(R Z5294 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2683,Z6078,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z3794,Z7658,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z4783 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2040,Z5564,Z2040,Z2040⟩,⟨(R u117 Z2843 117),Z6377,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7818,(R u79 Z637 79)⟩,⟨Z1472,(R (R Z4876 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2248,(R Z5734 u120 120),Z2248,Z2248⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6600 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,Z7080,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4406 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1763 u106 106),Z5182,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5852,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3641,(R Z7460 u64 64),(R u65 Z219 65)⟩,⟨Z1128,(R Z4680 u120 120),Z1128,Z1128⟩,⟨(R u46 Z1933 46),Z5338,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2725 53),Z6150,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3837,Z7691,(R Z462 u14 14)⟩,⟨Z1300,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1300,Z1300⟩,⟨(R Z2081 u120 120),(R Z5664 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2920 57),Z6442,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4029 u14 14) u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1507,(R (R Z4892 u14 14) u78 78),Z1507,Z1507⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5759 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3158,(R Z6670 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z7156,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4510,Z1023,Z1023⟩,⟨Z1813,Z5229,Z1813,Z1813⟩,⟨Z2609,(R Z5872 u124 124),Z2609,Z2609⟩⟩,⟨⟨(R Z303 u15 15),Z3710,Z7503,(R Z303 u15 15)⟩,⟨Z1162,(R Z4718 u120 120),Z1162,Z1162⟩,⟨(R Z1974 u110 110),Z5397,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2748 117),Z6234,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3876,Z7735,(R u91 Z529 91)⟩,⟨Z1340,(R (R Z4844 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u46 Z2147 46),Z5692,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2940 121),(R Z6492 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4047 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1555 32),Z5065,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2354 46),(R Z5781 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3234 u64 64),Z6781,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3539,(R Z7264 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4562 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1839,Z5266,Z1839,Z1839⟩,⟨Z2661,Z6006,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z347 4),Z3749,Z7634,(R u4 Z347 4)⟩,⟨(R u32 Z1190 32),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2009,Z5526,Z2009,Z2009⟩,⟨(R u117 Z2785 117),Z6314,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3983 u14 14) u78 78),Z7785,(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2217,(R (R Z5713 u106 106) u120 120),Z2217,Z2217⟩,⟨(R u57 Z2956 57),Z6542,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z894,Z4184,Z894,Z894⟩,⟨(R u32 Z1609 32),Z5109,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2413,Z5801,Z2413,Z2413⟩,⟨Z3317,(R Z6862 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3382,Z7009,(R u1 Z13 1)⟩,⟨Z950,Z4250,Z950,Z950⟩,⟨(R u65 Z1703 65),Z5160,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R Z5833 u120 120),Z2500,Z2500⟩⟩,⟨⟨(R u1 Z180 1),Z3614,(R Z7431 u111 111),(R u1 Z180 1)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z5301,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2692,(R Z6098 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R Z7666 u64 64),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z5571,Z2052,Z2052⟩,⟨(R u117 Z2847 117),(R Z6390 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4014 u14 14) u78 78),(R Z7834 u111 111),(R u79 Z641 79)⟩,⟨Z1481,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1481,Z1481⟩,⟨Z2258,(R Z5743 u120 120),Z2258,Z2258⟩,⟨(R Z3074 u64 64),(R Z6618 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7109,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4474 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1771,(R Z5188 u120 120),Z1771,Z1771⟩,⟨Z2576,(R Z5858 u120 120),Z2576,Z2576⟩⟩,⟨⟨(R Z250 u14 14),Z3649,(R Z7467 u64 64),(R Z250 u14 14)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨(R u46 Z1942 46),Z5366,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2732 53),Z6170,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3858,Z7699,(R (R Z488 u78 78) u106 106)⟩,⟨Z1311,(R (R Z4820 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u57 Z2089 57),(R (R Z5668 u106 106) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6457,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R (R Z4034 u14 14) u78 78) u120 120),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1515 32),(R (R Z4896 u14 14) u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2302 46),(R (R Z5764 u106 106) u120 120),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3199,(R Z6685 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,(R Z7170 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),Z4518,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1817,Z5247,Z1817,Z1817⟩,⟨Z2623,Z5958,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z316 79),Z3722,Z7513,(R u79 Z316 79)⟩,⟨Z1169,(R (R Z4751 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1978,Z5402,Z1978,Z1978⟩,⟨Z2753,Z6253,Z2753,Z2753⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3881,(R Z7747 u64 64),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1374 91),(R (R Z4848 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u46 Z2154 46),Z5697,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2944 121),Z6506,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4134,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1590 91),Z5071,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2362 46),(R (R Z5785 u106 106) u120 120),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3246,Z6794,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3564,(R Z7290 u111 111),(R u68 Z161 68)⟩,⟨Z1081,(R (R Z4576 u106 106) u120 120),Z1081,Z1081⟩,⟨(R u68 Z1854 68),(R (R Z5274 u106 106) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R Z6026 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z361 68),Z3757,Z7641,(R u68 Z361 68)⟩,⟨(R u32 Z1200 32),(R (R Z4770 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2022,Z5540,Z2022,Z2022⟩,⟨(R u117 Z2789 117),Z6329,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3987 u14 14) u78 78),(R Z7794 u111 111),(R u68 Z583 68)⟩,⟨(R u32 Z1413 32),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2225,Z5718,Z2225,Z2225⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6557 u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z901,Z4200,Z901,Z901⟩,⟨(R u32 Z1617 32),(R Z5128 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2425 u15 15),(R Z5807 u120 120),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3327,(R Z6873 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R Z7026 u64 64),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4290,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1734,(R Z5168 u120 120),Z1734,Z1734⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z5839 u120 120),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3619,Z7439,(R u65 Z202 65)⟩,⟨Z1118,(R Z4638 u124 124),Z1118,Z1118⟩,⟨(R u117 Z1911 117),(R Z5308 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2715 u120 120),Z6118,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3826,Z7676,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4793 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2061,(R Z5584 u124 124),Z2061,Z2061⟩,⟨(R Z2880 u64 64),Z6409,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4018 u14 14) u78 78),(R Z7842 u64 64),(R u79 Z732 79)⟩,⟨Z1497,(R (R Z4884 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2268,(R Z5749 u120 120),Z2268,Z2268⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6634,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3445,Z7120,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4486,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z5199,Z1788,Z1788⟩,⟨Z2585,Z5862,Z2585,Z2585⟩⟩,⟨⟨Z270,Z3675,Z7477,Z270⟩,⟨Z1153,(R Z4698 u124 124),Z1153,Z1153⟩,⟨Z1957,(R (R Z5378 u106 106) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2738 117),Z6186,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,Z3862,Z7707,Z493⟩,⟨Z1327,(R (R Z4824 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u121 Z2123 121),(R Z5676 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6466,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,(R (R (R Z4038 u14 14) u78 78) u124 124),Z758,Z758⟩,⟨Z1535,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1535,Z1535⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5769 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3207 u110 110),(R (R Z6706 u64 64) u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3505,Z7196,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4538 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R Z5254 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z5974,Z2639,Z2639⟩⟩,⟨⟨Z330,Z3729,(R Z7536 u111 111),Z330⟩,⟨Z1177,(R (R Z4757 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1986,Z5407,Z1986,Z1986⟩,⟨(R u53 Z2757 53),(R Z6282 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,(R Z7760 u111 111),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),(R (R Z4852 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2196,Z5701,Z2196,Z2196⟩,⟨(R u57 Z2948 57),(R Z6522 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z879,Z4154,Z879,Z879⟩,⟨Z1594,Z5081,Z1594,Z1594⟩,⟨(R u46 (R Z2374 u14 14) 46),Z5789,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨(R Z3261 u111 111),Z6827,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3581,Z7338,(R u68 Z165 68)⟩,⟨Z1097,(R Z4586 u106 106),Z1097,Z1097⟩,⟨(R u68 Z1862 68),Z5283,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2672,Z6042,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z371 68),Z3776,Z7645,(R u68 Z371 68)⟩,⟨Z1211,(R (R Z4775 u14 14) u78 78),Z1211,Z1211⟩,⟨(R Z2027 u111 111),(R Z5549 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2809 53),(R Z6346 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4001 u14 14) u78 78),Z7801,(R u68 Z590 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4868 u14 14) u78 78),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2237 u111 111),(R Z5722 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),(R Z6566 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z911,(R Z4216 u106 106),Z911,Z911⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5138 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u46 Z2458 46),(R Z5812 u120 120),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7070,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4302 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1750,(R Z5174 u120 120),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5845,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3633,Z7451,(R u65 Z212 65)⟩,⟨Z1124,(R Z4662 u124 124),Z1124,Z1124⟩,⟨Z1919,(R Z5330 u106 106),Z1919,Z1919⟩,⟨(R u53 Z2721 53),Z6130,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3830,(R Z7681 u64 64),Z436⟩,⟨Z1288,(R (R Z4797 u14 14) u78 78),Z1288,Z1288⟩,⟨(R Z2077 u120 120),(R Z5659 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2885 u64 64),Z6422,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4022 u14 14) u78 78),(R (R Z7852 u64 64) u111 111),(R u79 Z737 79)⟩,⟨(R u32 Z1501 32),(R (R Z4888 u14 14) u78 78),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2290 u106 106),(R Z5755 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6654,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3471,(R Z7142 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4498 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1802,(R Z5225 u106 106),Z1802,Z1802⟩,⟨Z2602,(R Z5867 u124 124),Z2602,Z2602⟩⟩,⟨⟨(R Z279 u78 78),Z3690,(R Z7486 u111 111),(R Z279 u78 78)⟩,⟨Z1157,Z4703,Z1157,Z1157⟩,⟨Z1969,Z5388,Z1969,Z1969⟩,⟨(R u117 Z2742 117),Z6210,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3868,(R Z7724 u111 111),(R (R Z519 u15 15) u27 27)⟩,⟨Z1336,(R (R Z4840 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2131 u106 106),Z5681,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2936 121),(R Z6482 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4043 u14 14) u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5057,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2349 46),(R Z5777 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3230,Z6719,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3530,Z7233,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4552,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),Z5260,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,Z5990,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R Z7577 u64 64),(R u4 Z340 4)⟩,⟨Z1181,(R (R Z4761 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1998,(R Z5414 u120 120),Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z6302,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3978 u14 14) u78 78),(R Z7779 u111 111),(R u4 Z561 4)⟩,⟨(R u91 Z1389 91),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2210,(R Z5708 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2952 57),Z6533,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z888,Z4170,Z888,Z888⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5104,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2406,Z5796,Z2406,Z2406⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6847 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3586,(R Z7374 u111 111),(R u68 Z169 68)⟩,⟨Z1102,Z4600,Z1102,Z1102⟩,⟨(R u53 Z1874 53),(R Z5288 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2677,Z6058,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z378 68),Z3784,Z7650,(R u68 Z378 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4779 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨(R u53 Z2819 53),Z6362,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z619,(R (R Z4006 u14 14) u78 78),(R Z7809 u111 111),Z619⟩,⟨Z1459,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1459,Z1459⟩,⟨(R Z2241 u111 111),Z5727,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3036 121),(R Z6590 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z916,Z4226,Z916,Z916⟩,⟨(R (R u32 Z1632 32) u64 64),Z5147,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u46 Z2465 46),(R Z5819 u120 120),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3355,(R Z6970 u64 64),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7000 u64 64),(R u1 Z9 1)⟩,⟨(R Z943 u27 27),(R Z4242 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1694 65),(R Z5155 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,(R Z5828 u120 120),Z2497,Z2497⟩⟩,⟨⟨(R u68 Z174 68),Z3594,Z7424,(R u68 Z174 68)⟩,⟨Z1108,(R Z4610 u124 124),Z1108,Z1108⟩,⟨(R u53 Z1888 53),Z5296,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2684,Z6082,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z398 1),Z3797,(R Z7659 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R (R Z4785 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2042,Z5567,Z2042,Z2042⟩,⟨(R u117 Z2844 117),Z6378,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4011 u14 14) u78 78) u106 106),(R Z7822 u64 64),(R u79 Z638 79)⟩,⟨Z1475,(R (R Z4877 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2250,Z5737,Z2250,Z2250⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6602,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,Z7083,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4410 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u106 106),(R Z5183 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5854 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z225,Z3642,Z7462,Z225⟩,⟨Z1129,(R Z4682 u124 124),Z1129,Z1129⟩,⟨(R u46 Z1935 46),Z5355,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2726 53),(R Z6158 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z464,Z3839,Z7692,Z464⟩,⟨Z1302,(R (R Z4817 u14 14) u78 78),Z1302,Z1302⟩,⟨(R Z2082 u120 120),(R Z5665 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2921 57),Z6450,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4031 u14 14) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1509,(R (R Z4893 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2295,(R Z5761 u106 106),Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R Z6672 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,(R Z7162 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4513 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,Z5230,Z1814,Z1814⟩,⟨Z2610,Z5914,Z2610,Z2610⟩⟩,⟨⟨Z304,Z3713,Z7504,Z304⟩,⟨Z1163,(R Z4722 u124 124),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z5398,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2749 117),Z6238,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3877,Z7736,(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1370 91),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u46 Z2149 46),Z5693,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2941 121),Z6493,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4048 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),Z5066,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2356 46),(R Z5782 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3235 u64 64),Z6787,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R Z7271 u64 64),(R u4 Z157 4)⟩,⟨Z1070,(R Z4566 u106 106),Z1070,Z1070⟩,⟨(R u68 Z1848 68),(R Z5269 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,Z6010,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),Z3753,Z7637,(R u4 Z351 4)⟩,⟨(R u32 Z1191 32),(R (R Z4766 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,Z5530,Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z6318,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3984 u14 14) u78 78),(R Z7786 u64 64),(R u68 Z577 68)⟩,⟨Z1394,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1394,Z1394⟩,⟨Z2219,(R Z5715 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z6545,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z895,Z4186,Z895,Z895⟩,⟨(R u32 Z1611 32),Z5110,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,Z5802,Z2415,Z2415⟩,⟨Z3319,Z6863,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3384,Z7010,(R u1 Z14 1)⟩,⟨(R u91 Z952 91),Z4258,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1712,Z5163,Z1712,Z1712⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5834 u120 120),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3615,Z7432,(R u1 Z186 1)⟩,⟨Z1115,Z4626,Z1115,Z1115⟩,⟨(R u117 Z1905 117),Z5302,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2696,Z6102,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z421 65),Z3803,(R Z7672 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z4790 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,Z5572,Z2055,Z2055⟩,⟨(R u117 Z2848 117),Z6394,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z644,(R (R Z4015 u14 14) u78 78),(R Z7836 u64 64),Z644⟩,⟨Z1487,(R (R Z4881 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2259,Z5745,Z2259,Z2259⟩,⟨(R Z3075 u64 64),Z6622,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,Z7112,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4478,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1773,(R Z5189 u120 120),Z1773,Z1773⟩,⟨Z2580,(R Z5859 u120 120),Z2580,Z2580⟩⟩,⟨⟨Z251,Z3651,(R Z7471 u111 111),Z251⟩,⟨Z1143,Z4692,Z1143,Z1143⟩,⟨Z1947,Z5371,Z1947,Z1947⟩,⟨(R u53 Z2735 53),Z6174,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3859,(R Z7702 u111 111),(R Z490 u106 106)⟩,⟨Z1322,(R (R Z4821 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R (R Z5669 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z6458,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R (R Z4035 u14 14) u78 78) u120 120),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1518,(R (R Z4897 u14 14) u78 78),Z1518,Z1518⟩,⟨(R u46 Z2304 46),(R Z5766 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3202,(R Z6686 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,(R (R Z7171 u64 64) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z4526,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,(R Z5248 u106 106),Z1818,Z1818⟩,⟨Z2634,Z5962,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z321 79),Z3725,(R Z7521 u64 64),(R u79 Z321 79)⟩,⟨Z1174,(R (R Z4752 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1981,Z5403,Z1981,Z1981⟩,⟨(R u53 Z2754 53),Z6258,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z546,Z3882,(R Z7753 u64 64),Z546⟩,⟨(R u91 Z1375 91),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2160,(R Z5698 u120 120),Z2160,Z2160⟩,⟨(R u121 Z2945 121),Z6510,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z859,Z4146,Z859,Z859⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5072,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u46 Z2365 46),(R (R Z5786 u106 106) u124 124),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3258 u111 111),Z6821,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,(R Z7292 u64 64),(R u68 Z162 68)⟩,⟨Z1088,(R (R Z4578 u106 106) u124 124),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R Z5275 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6030,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z365 68),Z3762,(R Z7642 u64 64),(R u68 Z365 68)⟩,⟨(R u32 Z1202 32),(R (R Z4772 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2024 u111 111),(R Z5543 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2806,Z6330,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3988 u14 14) u78 78),(R (R Z7795 u64 64) u111 111),(R u68 Z586 68)⟩,⟨(R Z1418 u27 27),(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2230,Z5719,Z2230,Z2230⟩,⟨Z2999,Z6561,Z2999,Z2999⟩⟩,⟨⟨Z903,Z4206,Z903,Z903⟩,⟨(R u32 Z1618 32),Z5131,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2454,(R Z5808 u124 124),Z2454,Z2454⟩,⟨Z3331,(R Z6875 u111 111),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R (R Z7035 u64 64) u111 111),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z4294,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1735,Z5170,Z1735,Z1735⟩,⟨(R Z2505 u111 111),Z5841,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3620,(R Z7441 u111 111),(R u65 Z206 65)⟩,⟨Z1119,Z4642,Z1119,Z1119⟩,⟨(R u117 Z1913 117),(R Z5309 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2716 u124 124),Z6122,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3827,(R Z7677 u64 64),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4794 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2065,(R Z5653 u106 106),Z2065,Z2065⟩,⟨(R Z2881 u64 64),Z6410,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4019 u14 14) u78 78),(R Z7846 u111 111),(R u79 Z733 79)⟩,⟨Z1498,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1498,Z1498⟩,⟨Z2273,(R Z5750 u124 124),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6642 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3446,Z7123,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4490,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z5200,Z1789,Z1789⟩,⟨Z2599,(R Z5864 u120 120),Z2599,Z2599⟩⟩,⟨⟨(R Z275 u78 78),Z3683,(R Z7478 u64 64),(R Z275 u78 78)⟩,⟨Z1154,(R Z4700 u124 124),Z1154,Z1154⟩,⟨Z1962,(R (R Z5379 u106 106) u124 124),Z1962,Z1962⟩,⟨(R u117 Z2739 117),Z6193,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3863,(R Z7711 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨Z1328,(R (R Z4825 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z6470,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1544,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1544,Z1544⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5772 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3208 u110 110),(R (R Z6708 u64 64) u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3506,Z7197,(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R Z4542 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),Z5256,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z5978,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3732,(R (R Z7565 u64 64) u111 111),Z334⟩,⟨Z1178,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1178,Z1178⟩,⟨Z1988,Z5410,Z1988,Z1988⟩,⟨(R u53 Z2758 53),Z6286,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R Z7762 u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1384 91),(R (R Z4853 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,(R (R Z5702 u120 120) u124 124),Z2198,Z2198⟩,⟨(R u57 Z2949 57),Z6526,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z882,Z4158,Z882,Z882⟩,⟨(R u79 Z1595 79),Z5083,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2402,Z5791,Z2402,Z2402⟩,⟨(R Z3263 u111 111),(R Z6828 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3582,(R Z7342 u64 64),(R u68 Z166 68)⟩,⟨Z1098,Z4590,Z1098,Z1098⟩,⟨(R u68 Z1863 68),Z5284,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2673,Z6046,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z372 68),Z3778,Z7646,(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),(R (R Z4776 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2028 u111 111),Z5551,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2810 53),Z6350,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4002 u14 14) u78 78),(R Z7805 u111 111),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z4869 u14 14) u78 78),Z1447,Z1447⟩,⟨(R Z2238 u111 111),Z5723,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3010 57),(R Z6568 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z913,Z4218,Z913,Z913⟩,⟨(R (R u32 Z1629 32) u64 64),Z5141,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2459,(R Z5813 u120 120),Z2459,Z2459⟩,⟨Z3351,Z6940,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7076,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4382 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),Z5176,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5846,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3635,(R Z7452 u64 64),(R u65 Z213 65)⟩,⟨Z1125,Z4674,Z1125,Z1125⟩,⟨Z1924,Z5332,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z6138,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3832,(R Z7685 u111 111),Z440⟩,⟨Z1290,(R (R Z4798 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2078,(R Z5660 u124 124),Z2078,Z2078⟩,⟨(R u57 Z2914 57),Z6426,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4024 u14 14) u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1502 32),(R (R Z4889 u14 14) u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5756 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6662 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3472,(R Z7144 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4502 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1803,Z5226,Z1803,Z1803⟩,⟨Z2606,(R (R Z5869 u120 120) u124 124),Z2606,Z2606⟩⟩,⟨⟨(R Z280 u78 78),Z3691,(R (R Z7487 u64 64) u111 111),(R Z280 u78 78)⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨(R Z1971 u110 110),Z5389,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2744 117),Z6214,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z523,Z3873,(R Z7726 u64 64),Z523⟩,⟨Z1337,(R (R Z4841 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2138,Z5682,Z2138,Z2138⟩,⟨(R u121 Z2937 121),Z6486,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4044 u14 14) u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5059,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2350 46),(R Z5778 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3231,Z6725,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3531,(R Z7237 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R Z4554 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),Z5261,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z5994,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3743,(R Z7596 u64 64),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z4762 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2001,(R Z5415 u124 124),Z2001,Z2001⟩,⟨(R u53 Z2762 53),Z6306,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3980 u14 14) u78 78),(R Z7781 u64 64),(R u4 Z563 4)⟩,⟨(R u91 Z1390 91),(R (R Z4857 u14 14) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2212,(R Z5709 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2953 57),Z6537,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z890,(R Z4174 u120 120),Z890,Z890⟩,⟨(R u79 Z1599 79),Z5106,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2407,Z5797,Z2407,Z2407⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6853 u111 111),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3587,(R Z7387 u64 64),(R u68 Z170 68)⟩,⟨Z1103,Z4602,Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z5290,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2678,Z6061,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z379 68),Z3786,(R Z7651 u64 64),(R u68 Z379 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4780 u14 14) u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2033,Z5559,Z2033,Z2033⟩,⟨(R u53 Z2820 53),Z6366,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4007 u14 14) u78 78),Z7810,(R (R Z621 u14 14) u15 15)⟩,⟨Z1469,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1469,Z1469⟩,⟨Z2242,(R Z5728 u120 120),Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R Z6592 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z917,Z4228,Z917,Z917⟩,⟨(R u1 Z1663 1),(R Z5149 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),Z5821,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40969 ok40969)
