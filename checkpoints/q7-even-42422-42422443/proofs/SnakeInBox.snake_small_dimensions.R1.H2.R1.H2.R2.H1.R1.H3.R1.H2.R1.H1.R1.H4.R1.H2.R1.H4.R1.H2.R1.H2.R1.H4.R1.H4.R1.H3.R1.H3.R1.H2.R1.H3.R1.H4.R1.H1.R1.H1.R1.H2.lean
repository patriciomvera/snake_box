import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31871 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7969822184643240591382) (lf 155653)) (node (lf 6715398561535624495238) (lf 1080990363332509798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101553901283135817486237712) (lf 963882478765523020) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 11812167728) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646761) (lf 1035923580867362862) (lf 7231871362397781671968) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 11677581358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 1117010363654537302) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 6125039685380314759180) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 14630821978) (lf 7969885243834116915238) (lf 10403094675)) (node (lf 1116994424628641944) (lf 123153624596532) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139653010940122) (lf 1022413881966198798) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293449) (lf 6493974567954688507918) (lf 3293449) (lf 3293449))) (node (node (lf 1319053) (lf 139647037456462) (lf 120959567364166) (lf 1319053)) (node (lf 14027399365) (lf 1015886) (lf 14027399365) (lf 14027399365)) (node (lf 16711999657) (lf 1022407286104293408) (lf 16711999657) (lf 16711999657)) (node (lf 3408207) (lf 7674566191972782178324) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1204359) (lf 3383707) (lf 999907978994302998) (lf 1204359)) (node (lf 12416524453) (lf 12214255660) (lf 12416524453) (lf 12416524453)) (node (lf 8855446076609772716176) (lf 126450682986574) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507191877809) (lf 16845881406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7453250302387237781643) (lf 5637570567) (lf 7231979448788838760480) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 1008901980485746734) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930377) (lf 8855464099248444571744) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577650871) (lf 96766418878476) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1015815) (lf 8117504237917893689392) (lf 5838675991)) (node (lf 1515697) (lf 131953610063926) (lf 1515697) (lf 1515697)) (node (lf 123710025179297) (lf 1022421578950361108) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522847) (lf 7010555459613533536270) (lf 3522847) (lf 3522847))) (node (node (lf 4228046863) (lf 9060712532) (lf 4228046863) (lf 4228046863)) (node (lf 1679437) (lf 136353804124246) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 1022438072430329888) (lf 893003) (lf 893003)) (node (lf 3473751) (lf 101165002326036) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1351813) (lf 5234851845) (lf 7969714100451206758426) (lf 1351813)) (node (lf 1433647) (lf 1144026463994478636) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 126452159529038) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 1022438076188426328) (lf 2056437) (lf 2056437))) (node (node (lf 79174434898054) (lf 12214919222) (lf 999913477223612448) (lf 79174434898054)) (node (lf 101717107957911) (lf 1116988373421981742) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 138001460781118) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 5682263785514463297550) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 1026932874287022156) (lf 118759604551736) (lf 2214797333)) (node (lf 97926681079912863791333380) (lf 981884780365381686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 828744801452490774) (lf 811043) (lf 811043)) (node (lf 3408175) (lf 7969885230639977381902) (lf 3408175) (lf 3408175))) (node (node (lf 3422871587) (lf 1144031961552699397) (lf 3422871587) (lf 3422871587)) (node (lf 121509793849541) (lf 126459138850916) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958091) (lf 972867686110003236) (lf 1958091) (lf 1958091)) (node (lf 3440993) (lf 14899380244) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598057) (lf 819750793317302277) (lf 999913476820959258) (lf 598057)) (node (lf 96218744414351) (lf 1117019159478976556) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881991) (lf 1026943867054456916) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 6493893502061884063756) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456911) (lf 1116992772072472630) (lf 8117396144929766834212) (lf 11879456911)) (node (lf 9076653868811560468630) (lf 112158508154932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 972854491970469900) (lf 68725987057749) (lf 68725987057749)) (node (lf 140203773386943) (lf 7305586271203111387150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7969822190145161576596) (lf 119855827861582) (lf 7674737355146901635140) (lf 7969822190145161576596)) (node (lf 963880284776317062) (lf 119860458373196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029808136231) (lf 792718203456716826) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277113) (lf 7969669061156398088212) (lf 3277113) (lf 3277113))) (node (node (lf 125355399856260) (lf 1080987064797626464) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523106831) (lf 1008918473160114252) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 16845684774) (lf 8389501005) (lf 8389501005)) (node (lf 3441003) (lf 7305631311597431685142) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 7674701301061115166742) (lf 286727)) (node (lf 1384489) (lf 126452897906790) (lf 1384489) (lf 1384489)) (node (lf 123709085556937) (lf 8412724216084984234060) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194287) (lf 1022431476971077688) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 95665833492485) (lf 7010555469509138186272) (lf 2885787659)) (node (lf 11879702673) (lf 123156980039726) (lf 11879702673) (lf 11879702673)) (node (lf 53332287332425) (lf 8855446081551400173658) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 7231844329804901122060) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 15033491552) (lf 118758396592166) (lf 12013723795)) (node (lf 8523341879) (lf 126452159529012) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800657) (lf 1022425976594284558) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260685) (lf 7674566188674247294990) (lf 3260685) (lf 3260685))) (node (node (lf 1810581) (lf 119855827861588) (lf 118761215164496) (lf 1810581)) (node (lf 1712329) (lf 15033172052) (lf 1712329) (lf 1712329)) (node (lf 16711983305) (lf 1022413883174158368) (lf 16711983305) (lf 16711983305)) (node (lf 3178833) (lf 87970862596116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 3506559) (lf 114359276273686) (lf 1335435)) (node (lf 1515689) (lf 688172) (lf 1515689) (lf 1515689)) (node (lf 6107619411) (lf 1117010363385823310) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 1022431477910601798) (lf 16174948529) (lf 16174948529))) (node (node (lf 9887797105876965343236) (lf 119855693643828) (lf 8117423164328507850784) (lf 9887797105876965343236)) (node (lf 93091568007182266614972436) (lf 8265105211006091182126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867454570648) (lf 1080987064193646688) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466033208) (lf 7674701295563557027852) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 118209782161559) (lf 17046683655) (lf 120958090969136) (lf 118209782161559)) (node (lf 104465954111648) (lf 918834384776822838) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 124809469132820) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277089) (lf 7674674275065304383502) (lf 3277089) (lf 3277089))) (node (node (lf 6509830169) (lf 981902375437156438) (lf 6509830169) (lf 6509830169)) (node (lf 51132727140421) (lf 125358956118106) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 15235022880) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 7305793440084505690132) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 9060384812) (lf 7305649328194964455450) (lf 188423)) (node (lf 34637904994319) (lf 123151745450028) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632852) (lf 139646433460302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056439) (lf 16846094424) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 100064484245558) (lf 118757993938976) (lf 1140973581)) (node (lf 135802102669463) (lf 639028) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 720652912837263372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711436586065756268) (lf 7674512145478718750734) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972959257) (lf 1117004866700378188) (lf 999906882167013438) (lf 5972959257)) (node (lf 8412634141899923931268) (lf 8855401025763917086774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1022431474689376278) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 8117504219226196017166) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 1026940570734198874) (lf 11476983971) (lf 11476983971)) (node (lf 130306960662733) (lf 139653278580836) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056395) (lf 15235055652) (lf 2056395) (lf 2056395)) (node (lf 3391845) (lf 7010456384819777716246) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253511) (lf 918829990421299246) (lf 999920073890824218) (lf 1253511)) (node (lf 131404458745999) (lf 1144050653250650156) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804250415255) (lf 1117018059967332436) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 78074720927756) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940557) (lf 1144014369366392837) (lf 8117459195324550135844) (lf 14026940557)) (node (lf 66524279119897) (lf 8322138164) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890977997) (lf 9396051980) (lf 123709890977997) (lf 123709890977997)) (node (lf 1148555359906676926) (lf 5903651735997144842254) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 119857170497674) (lf 125353251864654) (lf 8117504248913009967172) (lf 119857170497674)) (node (lf 1035945575395639430) (lf 131955086458956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1022421579353014298) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 6493947549655459119124) (lf 3195205) (lf 3195205))) (node (node (lf 56628540203047) (lf 1035953267681312868) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758551566) (lf 112158508171340) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175177933) (lf 891809489886953520) (lf 16175177933) (lf 16175177933)) (node (lf 3285391) (lf 999887088273063958) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 104463671476246) (lf 286739)) (node (lf 3288670245) (lf 136348502556792) (lf 3288670245) (lf 3288670245)) (node (lf 132505178579089) (lf 9371972922318135263308) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788341934) (lf 138003608961080) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10403029131) (lf 1144009971924451374) (lf 96767761055776) (lf 10403029131)) (node (lf 16174686353) (lf 136351119769646) (lf 16174686353) (lf 16174686353)) (node (lf 103971162662587912732344344) (lf 8855464095949909688410) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130791) (lf 87970325725196) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 15436128358) (lf 101166881374256) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 112162400469046) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401323098192) (lf 124809469083662) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195157) (lf 87970459942926) (lf 3195157) (lf 3195157))) (node (node (lf 2214813711) (lf 125353386082388) (lf 999920078051573848) (lf 2214813711)) (node (lf 6107537483) (lf 16643981396) (lf 6107537483) (lf 6107537483)) (node (lf 1117024664420122824) (lf 1130504672277626912) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3342673) (lf 90169885884436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 136348502523909) (lf 999920073622388758) (lf 1597603)) (node (lf 11745452171) (lf 15301640236) (lf 11745452171) (lf 11745452171)) (node (lf 14698569923) (lf 1144034160575987790) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 13288366150) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 131948911951877) (lf 8117450185926272122912) (lf 13758505101)) (node (lf 34638441930791) (lf 8265123225404600696878) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 9372063007504822370404) (lf 1794139) (lf 1794139)) (node (lf 16712114393) (lf 999907978323214348) (lf 16712114393) (lf 16712114393))) (node (node (lf 7896026202252887867526) (lf 112155823800327) (lf 7674728341350577111096) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 9371864823832450269238) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764448) (lf 693636812631130134) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 7674701296663068655630) (lf 3309861) (lf 3309861))) (node (node (lf 15100813465) (lf 1035945571099918422) (lf 15100813465) (lf 15100813465)) (node (lf 59928551661581) (lf 14630748250) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133264657432618) (lf 792723701014855716) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473755) (lf 108861583835156) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 125353251864620) (lf 101165404979226) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 1117010363385823276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 1144031961552699476) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056419) (lf 14764761180) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 963870381587218437) (lf 6789149506826970382372) (lf 2214731789)) (node (lf 105015642742935) (lf 15033172020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 747674510601535500) (lf 1810525) (lf 1810525)) (node (lf 1711436585663037532) (lf 5682272792713718054926) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12416393367) (lf 1144026464464650316) (lf 999913479236878398) (lf 12416393367)) (node (lf 1630279) (lf 9150566945342316298294) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 122055857823766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 999917874062229518) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 1080983764853276677) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 139653412798566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 828753597545512998) (lf 1941613) (lf 1941613)) (node (lf 3539301) (lf 8117261029244364079126) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1253509) (lf 95666437783598) (lf 6789140497428692369440) (lf 1253509)) (node (lf 8781505959783715651726) (lf 95663149187118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653068439) (lf 136347764326484) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 7674512144379207122956) (lf 7852564533) (lf 7852564533))) (node (node (lf 7674638256168252850316) (lf 638981) (lf 114360215797796) (lf 7674638256168252850316)) (node (lf 11511308765289616048152) (lf 125351037141044) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135155916) (lf 1022399588314824718) (lf 123160135155916) (lf 123160135155916)) (node (lf 3416479) (lf 7231817309306648477710) (lf 3416479) (lf 3416479))) (node (node (lf 14832378011) (lf 131948912164869) (lf 118760409858116) (lf 14832378011)) (node (lf 5973286983) (lf 688206) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 972862188551864346) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 84672327663636) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952419553286) (lf 1117018060839911524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843434573) (lf 1008918473160163404) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 972874283179769904) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 90170020102166) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 999906879482658838) (lf 1204357)) (node (lf 11879653543) (lf 11677319212) (lf 11879653543) (lf 11879653543)) (node (lf 1008921229187940496) (lf 1144026463994871884) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312605488510795824) (lf 1022435875420307518) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476787339) (lf 8926117940) (lf 7969822190140798730272) (lf 11476787339)) (node (lf 12282388643) (lf 1035923578652573742) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 1035947769384976474) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 91268860657676) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 16644087928) (lf 8117450194722365145136) (lf 83418980840614172431630340)) (node (lf 1564849) (lf 119858981978166) (lf 1564849) (lf 1564849)) (node (lf 123710025212121) (lf 1022405086275698708) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326229) (lf 8117306060842591354894) (lf 3326229) (lf 3326229))) (node (node (lf 4228128783) (lf 136348502523988) (lf 4228128783) (lf 4228128783)) (node (lf 13758980235) (lf 123159664394326) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664419893416) (lf 1022425977802244128) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3490133) (lf 8117360107336654782484) (lf 3490133) (lf 3490133)))) (node (node (node (lf 303109) (lf 1105964) (lf 6789122479731647971354) (lf 303109)) (node (lf 26941055082509) (lf 1015852) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 123153624596558) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 1022438075651555408) (lf 811091) (lf 811091))) (node (node (lf 5301985295) (lf 139646432870405) (lf 8117459193125526880288) (lf 5301985295)) (node (lf 34638307581975) (lf 9371972905825460846638) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 137998105337868) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531563521802424) (lf 118756651761676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1677910037) (lf 981896878013235276) (lf 8117504242315940200504) (lf 1677910037)) (node (lf 1613893) (lf 1080963973643878454) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 738672808904917014) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 104463134605326) (lf 3440941) (lf 3440941))) (node (node (lf 15100813465) (lf 1117010364392734806) (lf 15100813465) (lf 15100813465)) (node (lf 100344827939107644646129676) (lf 131956428636256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 855774095798157348) (lf 1941707) (lf 1941707)) (node (lf 3277149) (lf 999917874464882708) (lf 3277149) (lf 3277149)))) (node (node (node (lf 204807) (lf 8926494764) (lf 999903581216161818) (lf 204807)) (node (lf 97318524477583) (lf 1080987063388209196) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 1080983764853276756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 2056414) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 7231916400593078714404) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1015860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 1022418279878557708) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720444884832141374) (lf 6493929531958414721038) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14563877013) (lf 117656670355534) (lf 118760007204926) (lf 14563877013)) (node (lf 98530627489893313900199942) (lf 1144014369366966326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547813) (lf 720660609418657818) (lf 16443547813) (lf 16443547813)) (node (lf 3473719) (lf 14899331086) (lf 3473719) (lf 3473719))) (node (node (lf 125905424130211) (lf 1144034160575987717) (lf 125905424130211) (lf 125905424130211)) (node (lf 8707800064226900869260) (lf 16644014200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 1022435873809694758) (lf 7584194605) (lf 7584194605)) (node (lf 3457383) (lf 6493974572352735019030) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384593) (lf 981880382318559237) (lf 8117306070738196004896) (lf 1384593)) (node (lf 62125695688749) (lf 100067235512366) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 1026938371106963542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 999881590043754508) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1106004) (lf 96768163708966) (lf 3422724115)) (node (lf 136901614297257) (lf 139646433132596) (lf 136901614297257) (lf 136901614297257)) (node (lf 140202699612375) (lf 1022405085873045518) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 999883789201260558) (lf 3178761) (lf 3178761))) (node (node (lf 1269901) (lf 8322138117) (lf 114362497499206) (lf 1269901)) (node (lf 13490512069) (lf 15301640270) (lf 13490512069) (lf 13490512069)) (node (lf 16712081639) (lf 138003608715290) (lf 16712081639) (lf 16712081639)) (node (lf 3375437) (lf 6789122476433113088020) (lf 3375437) (lf 3375437))) (node (node (lf 100617059360931) (lf 125353386279012) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192781) (lf 1117004865827668044) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735143) (lf 124809469362224) (lf 8523735143) (lf 8523735143)) (node (lf 3391859) (lf 91269531746326) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 999900282412793878) (lf 548869)) (node (lf 8486285992611741450374) (lf 1117019160351539302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901350691461298487312) (lf 8265123241897275113548) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449731119) (lf 16845766704) (lf 7449731119) (lf 7449731119))) (node (node (lf 7379454317793767374980) (lf 1080959575597105157) (lf 7674593220167616217120) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 11677630510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 1144031961553010774) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 6493974566855176880140) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 14630838362) (lf 108862791794726) (lf 12013707411)) (node (lf 1564735) (lf 1035953265466703924) (lf 1564735) (lf 1564735)) (node (lf 139653010940118) (lf 828740403405979662) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326217) (lf 6789122473134578204686) (lf 3326217) (lf 3326217))) (node (node (lf 14832377997) (lf 117653516222469) (lf 14899789894) (lf 14832377997)) (node (lf 14564270277) (lf 17046683726) (lf 14564270277) (lf 14564270277)) (node (lf 16712081637) (lf 1022408385615937568) (lf 16712081637) (lf 16712081637)) (node (lf 3440975) (lf 7969714097152671875092) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335431) (lf 3408255) (lf 108861718052886) (lf 1335431)) (node (lf 1384613) (lf 100061195714604) (lf 1384613) (lf 1384613)) (node (lf 1728595) (lf 136347495596110) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 13154148420) (lf 16175177937) (lf 16175177937))) (node (node (lf 1155085) (lf 117653515960325) (lf 7305766425083811184672) (lf 1155085)) (node (lf 64324987297813) (lf 1116988373153251374) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930329) (lf 1026943868665102432) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 7231952416195958210572) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1106044) (lf 114361021104176) (lf 5838921751)) (node (lf 1515681) (lf 136351656640566) (lf 1515681) (lf 1515681)) (node (lf 123710025113761) (lf 1022425976996937748) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 7674638246268285353998) (lf 3178785) (lf 3178785))) (node (node (lf 1288063580436119574) (lf 139646433132549) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 51132458688581) (lf 14362312790) (lf 51132458688581) (lf 51132458688581)) (node (lf 892971) (lf 124809469231136) (lf 892971) (lf 892971)) (node (lf 3490135) (lf 7969849205141493235732) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1613957) (lf 8926117932) (lf 8117288053041151606810) (lf 1613957)) (node (lf 26941189349391) (lf 139646433083436) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972254741) (lf 1144040757645852750) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 124809469689944) (lf 2007267) (lf 2007267))) (node (node (lf 95667176464518) (lf 918834388467810358) (lf 114359947362336) (lf 95667176464518)) (node (lf 105015777091751) (lf 1144009971320455214) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 639588119544446988) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 5903624714399380570126) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 1035940073407561804) (lf 120958627840056) (lf 3825410069)) (node (lf 125907840311491) (lf 1144014369366638646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1022418280549646358) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 8117459183229922230286) (lf 3457327) (lf 3457327))) (node (node (lf 11208532131) (lf 1008926172224684122) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 131956697071716) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 1022435873675477028) (lf 1958059) (lf 1958059)) (node (lf 3490145) (lf 5903651740395191353366) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014184452) (lf 819750798753185838) (lf 114359544709146) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 1144040757645852716) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804653084887) (lf 1035951066443415636) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 7010402336126691033100) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 100063880069125) (lf 101166076067876) (lf 14026940559)) (node (lf 1515577) (lf 1144026463994478644) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 990868890479984652) (lf 68725987057741) (lf 68725987057741)) (node (lf 1148555360443678942) (lf 8117243010447808053262) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269787) (lf 123154228576334) (lf 8117459212916736180292) (lf 1269787)) (node (lf 1035937878814244998) (lf 123158993305676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400242012121219142) (lf 1022413882771505178) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309881) (lf 999881590580625428) (lf 3309881) (lf 3309881))) (node (node (lf 125355601207428) (lf 1080987064931844192) (lf 125355601207428) (lf 125355601207428)) (node (lf 43435743043599) (lf 1035940071326990412) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 828759095103651888) (lf 8389500973) (lf 8389500973)) (node (lf 3457387) (lf 7674566193072293806102) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 7969849206241004863510) (lf 548871)) (node (lf 2751782949) (lf 131950321827952) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579145) (lf 8855446073854818779212) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 972878681226281016) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033271307) (lf 95666438111278) (lf 7674638256163890004000) (lf 5033271307)) (node (lf 16174686383) (lf 125356003328046) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 1008926171620704346) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 15301640197) (lf 120957419880486) (lf 14161207443)) (node (lf 8523341871) (lf 1144046255204073524) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800609) (lf 1022431474152505358) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293453) (lf 7969714093854136991758) (lf 3293453) (lf 3293453))) (node (node (lf 1810573) (lf 123154228576340) (lf 999920077514702928) (lf 1810573)) (node (lf 1777865) (lf 15301640276) (lf 1777865) (lf 1777865)) (node (lf 16711983273) (lf 1130500274231050272) (lf 16711983273) (lf 16711983273)) (node (lf 3211601) (lf 7231862348601457147924) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 9060384773) (lf 8117540252421261557782) (lf 1597579)) (node (lf 1400875) (lf 14362001452) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1026940568519524430) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919390896) (lf 1022435875957178438) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9887797121270128132100) (lf 119855827861556) (lf 999903581618815008) (lf 9887797121270128132100)) (node (lf 11363716796102272647188) (lf 8855401021365870575662) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117012018962432152) (lf 1144037459111149664) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 999903580276637708) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 118209782145171) (lf 17046757502) (lf 14899609648) (lf 118209782145171)) (node (lf 4765294659) (lf 918834385179476022) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 9932922900) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 999900281875922958) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 981902375571374166) (lf 6509830161) (lf 6509830161)) (node (lf 44535388872717) (lf 126458467762266) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 16845635616) (lf 909355) (lf 909355)) (node (lf 3359067) (lf 107762072190996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 119855693643820) (lf 91269800181786) (lf 319495)) (node (lf 34637770743847) (lf 136347495596076) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974708232082422267924) (lf 1080981565829988436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023651) (lf 122060555444316) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 100064618463286) (lf 999920074293477408) (lf 2214731791)) (node (lf 105015642841255) (lf 688180) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029609626) (lf 1022405085738827788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436586065756252) (lf 8117234003248553295886) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5973155865) (lf 1117004866834595916) (lf 107764890763326) (lf 5973155865)) (node (lf 1026930679425286276) (lf 963870384137617462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 972859989528608790) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 999913476015652878) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 1026940570868416602) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 131956831289446) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 16845668388) (lf 2056363) (lf 2056363)) (node (lf 3424613) (lf 7231817313704694988822) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384583) (lf 918829990555516974) (lf 120956614574106) (lf 1384583)) (node (lf 7010555477762724118670) (lf 139646433460268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976631447) (lf 126452159529044) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 5903624713299868942348) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879587985) (lf 1144014369970962486) (lf 999907979933827108) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 139646433083444) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305051) (lf 15234859020) (lf 15101305051) (lf 15101305051)) (node (lf 9408965512754617893054) (lf 6493947546356924235790) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805797013) (lf 125353386082382) (lf 999913479639531588) (lf 10805797013)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 882790196004290586) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 6789095454835348815892) (lf 3227973) (lf 3227973))) (node (node (lf 88858040197222780681601030) (lf 1080989262411497477) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920480632667160590) (lf 1144026463994495052) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 1022425978875985968) (lf 15906676941) (lf 15906676941)) (node (lf 3375473) (lf 87970996813846) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 7305793441184017317910) (lf 548883)) (node (lf 3825541157) (lf 139646433460229) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353737) (lf 1035940072803582028) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 15235219512) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 100064484048948) (lf 7231952427191074488352) (lf 11476770955)) (node (lf 1080961229026295952) (lf 11677958190) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103972048137830297584074776) (lf 1026940570130219098) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 7231862344203410636812) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 16107217008) (lf 999903582692556848) (lf 1220629)) (node (lf 140200551833775) (lf 12214452278) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401323098144) (lf 138003608616974) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227925) (lf 7010501416418004992014) (lf 3227925) (lf 3227925))) (node (node (lf 4228128795) (lf 126452763508820) (lf 120960775323736) (lf 4228128795)) (node (lf 6107553867) (lf 1015892) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664420122792) (lf 882793494539173920) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3391829) (lf 8117315071340380995604) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 9060712453) (lf 120956346138646) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 15435874348) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 1026943867054456910) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 15235334214) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 131950321729588) (lf 999906880153747488) (lf 918813498284261508)) (node (lf 34638441930775) (lf 981880384600621102) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388745191374922) (lf 1144039658134405220) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712114361) (lf 108861046964236) (lf 16712114361) (lf 16712114361))) (node (node (lf 963870386017198214) (lf 112159246417996) (lf 8117459206319666413624) (lf 963870386017198214)) (node (lf 13624729795) (lf 981884780365332534) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 1022401787874983958) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162407) (lf 7969849201842958352398) (lf 3162407) (lf 3162407))) (node (node (lf 1319057) (lf 1080981565829988357) (lf 1319057) (lf 1319057)) (node (lf 59929625468941) (lf 139652607492186) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958125) (lf 1022413883442593828) (lf 1958125) (lf 1958125)) (node (lf 3490139) (lf 8117504222524730900500) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 126452763508780) (lf 7231979445490303877146) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 1008926169741606956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 1008926169741606996) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 15235514460) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 963870384875814966) (lf 7231871364596804927524) (lf 3288473613)) (node (lf 135802505322647) (lf 15435874356) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332555817045) (lf 792710506875322380) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089087) (lf 5903633721598635327502) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 1144026464598868044) (lf 114361960628286) (lf 14563877015)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676933) (lf 124809469149206) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 118756785979406) (lf 3424565) (lf 3424565))) (node (node (lf 88253503491431971867082756) (lf 1080983766262743130) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 136355548954736) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 1022418281623388198) (lf 7584194661) (lf 7584194661)) (node (lf 3359079) (lf 999883789738131478) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384581) (lf 95666572001326) (lf 7010501426313609642016) (lf 1384581)) (node (lf 8781505959783715618958) (lf 1035923578652360750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 1144050653250650196) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852433461) (lf 5682272791614206427148) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1089614) (lf 999917875538624548) (lf 1204243)) (node (lf 12416639145) (lf 126450682986548) (lf 12416639145) (lf 12416639145)) (node (lf 123710025195735) (lf 693632414584619022) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 7674539167076483022862) (lf 3514795) (lf 3514795))) (node (node (lf 10403094669) (lf 131950321729614) (lf 999920076709396548) (lf 10403094669)) (node (lf 5436416069) (lf 14362001486) (lf 5436416069) (lf 5436416069)) (node (lf 16175128805) (lf 990876587061379098) (lf 16175128805) (lf 16175128805)) (node (lf 3211591) (lf 6051252713483388846100) (lf 3211591) (lf 3211591))) (node (node (lf 96218610196643) (lf 1117018060974129252) (lf 96218610196643) (lf 96218610196643)) (node (lf 53331750412361) (lf 1026932871938080844) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523751535) (lf 1022435874480783408) (lf 8523751535) (lf 8523751535)) (node (lf 3482023) (lf 6789149499130388987926) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 107762206408726) (lf 1335429)) (node (lf 12416524455) (lf 426028) (lf 12416524455) (lf 12416524455)) (node (lf 1080978823225868432) (lf 117653516222542) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510795824) (lf 138003609010238) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 9060335668) (lf 8117396142730743578656) (lf 13624270987)) (node (lf 12282388627) (lf 95665833754670) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509721) (lf 9371981937213971415130) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783927) (lf 7231916387398939181068) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981059645284720644) (lf 16644104312) (lf 107763951239216) (lf 10182981059645284720644)) (node (lf 1564833) (lf 123157516910646) (lf 1564833) (lf 1564833)) (node (lf 123710025212113) (lf 1130491477332590612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 90169483231246) (lf 3211543) (lf 3211543))) (node (node (lf 1812127759) (lf 8322187269) (lf 1812127759) (lf 1812127759)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 1117024664285675688) (lf 1130512368859136032) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3359063) (lf 96766955749396) (lf 3359063) (lf 3359063)))) (node (node (node (lf 565253) (lf 112159112134700) (lf 7010483408616565243930) (lf 565253)) (node (lf 11068532859376786292772) (lf 17046683692) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972369429) (lf 1144037459110920270) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 124809469624400) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 139646903238708) (lf 999907979665391648) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855654) (lf 9150620984139798331438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610379350227) (lf 137998776426518) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056315) (lf 120955675049996) (lf 2056315) (lf 2056315))) (node (node (lf 2214797335) (lf 1008918475643289676) (lf 999913478834225208) (lf 2214797335)) (node (lf 55531042054213) (lf 1116992771199713334) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 747680008159674390) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 7674728318260832927758) (lf 3457325) (lf 3457325))) (node (node (lf 15100813457) (lf 117656066375685) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082885) (lf 136354475212896) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 1022424878559035428) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 118757188632596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 335879) (lf 139646903238700) (lf 104463939911706) (lf 335879)) (node (lf 105015240155279) (lf 123153624596524) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110882003) (lf 1117012562409111636) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 5534662810227242549260) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 7674638258362913259556) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 17046683700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 855760901658624012) (lf 68725718605909) (lf 68725718605909)) (node (lf 1720444884832075838) (lf 6789077437138304417806) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12416458905) (lf 117656804573262) (lf 999920076306743358) (lf 12416458905)) (node (lf 98531217785703672605851654) (lf 13690847308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1022405086678351898) (lf 15369543845) (lf 15369543845)) (node (lf 3178809) (lf 5682272796012252938260) (lf 3178809) (lf 3178809))) (node (node (lf 92370051022980) (lf 1144034161180262490) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132620) (lf 139654620758136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 990883184131145766) (lf 8389501029) (lf 8389501029)) (node (lf 3506535) (lf 6789122477532624715798) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1646737) (lf 981880385338818606) (lf 999889287967440928) (lf 1646737)) (node (lf 62125695688745) (lf 7527091332868290822190) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 8855473100950141190230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 82472767504396) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 14362001413) (lf 101166210285606) (lf 5570207763)) (node (lf 136901614297241) (lf 1144031961552699444) (lf 136901614297241) (lf 136901614297241)) (node (lf 1144037465621479638) (lf 1130491476929937422) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529))) (node (node (lf 1810587) (lf 8926494798) (lf 999917877820325958) (lf 1810587)) (node (lf 14027399367) (lf 15435874382) (lf 14027399367) (lf 14027399367)) (node (lf 16175128777) (lf 15234973722) (lf 16175128777) (lf 16175128777)) (node (lf 3457357) (lf 7010483405318030360596) (lf 3457357) (lf 3457357))) (node (node (lf 127005338427555) (lf 1144039658134208517) (lf 127005338427555) (lf 127005338427555)) (node (lf 62128917192777) (lf 112158508220492) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927759) (lf 138003608895536) (lf 7449927759) (lf 7449927759)) (node (lf 3424627) (lf 7010555464011580047382) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 101165136543766) (lf 90119)) (node (lf 8486322021408760414342) (lf 1117019160485757030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901350691461298454544) (lf 8855419052257054507084) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 1022424879901212728) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 1080959577006932014) (lf 91270202834976) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 117659421818926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426882133) (lf 8412724223781565628506) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 6789122472035066576908) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 15033475168) (lf 999913477626265638) (lf 14161191059)) (node (lf 4228309039) (lf 125352647884852) (lf 4228309039) (lf 4228309039)) (node (lf 139652943790294) (lf 882783598934523918) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 7010483402019495477262) (lf 3195149) (lf 3195149))) (node (node (lf 1810593) (lf 117656804573268) (lf 8117540284307098763344) (lf 1810593)) (node (lf 1646789) (lf 14362001492) (lf 1646789) (lf 1646789)) (node (lf 16175112393) (lf 1130494776672829472) (lf 16175112393) (lf 16175112393)) (node (lf 3457359) (lf 8117288049742616723476) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597575) (lf 3441023) (lf 8117504223624242528278) (lf 1597575)) (node (lf 12416589993) (lf 13690830892) (lf 12416589993) (lf 12416589993)) (node (lf 5839167571) (lf 8322187342) (lf 5839167571) (lf 5839167571)) (node (lf 16175177905) (lf 15235317828) (lf 16175177905) (lf 16175177905))) (node (node (lf 42334217707533) (lf 117656670355508) (lf 7674701306558673305632) (lf 42334217707533)) (node (lf 11363716797751741530148) (lf 95665833803822) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454570696) (lf 9371972933313251541088) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264583256) (lf 7674674273965792755724) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546404981246148614) (lf 17046683653) (lf 999917876343930928) (lf 84023517546404981246148614)) (node (lf 1450145) (lf 12214829110) (lf 1450145) (lf 1450145)) (node (lf 123709890961617) (lf 1022435872601735188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 999895883829346318) (lf 3211553) (lf 3211553))) (node (node (lf 1288063580033433614) (lf 139646903238740) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 42336231399437) (lf 139652339056726) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 138003608764448) (lf 909411) (lf 909411)) (node (lf 3211609) (lf 999903580813508628) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1105927) (lf 9060335660) (lf 999887088541499418) (lf 1105927)) (node (lf 34637904994343) (lf 117653516222508) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132995510293) (lf 1144046255204073550) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 14496325720) (lf 2007251) (lf 2007251))) (node (node (lf 95667109314694) (lf 918834388602028086) (lf 8117540257918819696672) (lf 95667109314694)) (node (lf 105015777091735) (lf 12214255668) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 675616916563476492) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 6493920524759159963662) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 1035940073541779532) (lf 14899675192) (lf 5972893717)) (node (lf 125907840344261) (lf 8043744286519220420662) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 891795196235792406) (lf 1892579) (lf 1892579)) (node (lf 3522863) (lf 999907978457432078) (lf 3522863) (lf 3522863))) (node (node (lf 11476967587) (lf 1008926172358901850) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 136354743648356) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 1022438072698765348) (lf 1859787) (lf 1859787)) (node (lf 3514795) (lf 6493947550754970746902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 11678031918) (lf 999917874867535898) (lf 1106053)) (node (lf 105015105872015) (lf 1144046255204073516) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 1080987063388209236) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131093) (lf 7674485122781442850828) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715085) (lf 100064484622390) (lf 999903581887250468) (lf 10805715085)) (node (lf 66524279136309) (lf 5637783604) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556749) (lf 1022438071088152588) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443678910) (lf 999881590177972238) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698111123) (lf 123154362794062) (lf 999907982081310788) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 125358016593996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400242012121219110) (lf 828747000475746330) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 82473304375316) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 123154363023456) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551622) (lf 1080976068271784012) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315497005) (lf 1022418282294476848) (lf 7315497005) (lf 7315497005)) (node (lf 3506539) (lf 7969714098252183502870) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 8117423158830949711894) (lf 155659)) (node (lf 3288670247) (lf 131950456045680) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353741) (lf 1008918475039309900) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911023) (lf 1022435875017654328) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812062219) (lf 95665833492487) (lf 8117360113933724549152) (lf 1812062219)) (node (lf 132503030849681) (lf 126455514972206) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332287332377) (lf 9371954915616207143002) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 8117288045344570212364) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 15301910628) (lf 14899527718) (lf 12013756563)) (node (lf 12819292335) (lf 1144050653250650164) (lf 12819292335) (lf 12819292335)) (node (lf 53332555735073) (lf 972855591482097678) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 8117288046444081840142) (lf 3326221) (lf 3326221))) (node (node (lf 990879889287708812) (lf 123154362794068) (lf 120960238452816) (lf 990879889287708812)) (node (lf 1663051) (lf 15435874388) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 828750299010629664) (lf 16712081609) (lf 16712081609)) (node (lf 3244369) (lf 7305649324896429572116) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 117656804573189) (lf 999917874599100438) (lf 1335443)) (node (lf 3154485291) (lf 14630469676) (lf 3154485291) (lf 3154485291)) (node (lf 14430134467) (lf 1035947767908483150) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 990900776317190214) (lf 974965) (lf 974965))) (node (node (lf 9887797121270329483268) (lf 123154228576308) (lf 104464342564896) (lf 9887797121270329483268)) (node (lf 1499191) (lf 9150548926545760272430) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843141784) (lf 1035953266943115364) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130777) (lf 104463000387596) (lf 16712130777) (lf 16712130777))) (node (node (lf 819738705199775878) (lf 112159112151116) (lf 999903583229427768) (lf 819738705199775878)) (node (lf 13356277955) (lf 8486421108292781178934) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 15234924564) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 101164599672846) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455625232) (lf 1026938369496236037) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 51132727140365) (lf 131956025983066) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 747687704741068836) (lf 811083) (lf 811083)) (node (lf 3391835) (lf 8117459186528457113620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 119855827861548) (lf 96767358402586) (lf 581639)) (node (lf 25841409253391) (lf 8322187308) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726246480931749908) (lf 1117010363385823316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 124809469722716) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 100064484294710) (lf 120957017227296) (lf 3288473615)) (node (lf 105015642841239) (lf 14362001460) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 738667311346778124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711436586065690716) (lf 999880490666328078) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10268893333) (lf 112159112527948) (lf 7969885257028256448574) (lf 10268893333)) (node (lf 1026932878448541828) (lf 9371909859828724056118) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604257418382426180) (lf 990874388038123542) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309873) (lf 114358739402766) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1035947769988956250) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 136354877866086) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 792724800526483494) (lf 1663147) (lf 1663147)) (node (lf 3457381) (lf 7674539171474529533974) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646727) (lf 95662746484741) (lf 14899429402) (lf 1646727)) (node (lf 8781505959783715651750) (lf 11677368366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 1144040757645852756) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 6051198665889813790732) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027071633) (lf 13691297868) (lf 8117504231320823922724) (lf 14027071633)) (node (lf 11511308765289750364184) (lf 117653516222516) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14832853197) (lf 16845471756) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 6789095451536813932558) (lf 3162371) (lf 3162371))) (node (node (lf 10805797005) (lf 126452763508814) (lf 114362363281476) (lf 10805797005)) (node (lf 4899528773) (lf 13691224140) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 1022425977399590938) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 7674539170375017906196) (lf 3260741) (lf 3260741))) (node (node (lf 88859811084653856798556166) (lf 1080989263820882020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 963882476215369804) (lf 1712209) (lf 1712209)) (node (lf 131957302001868) (lf 936845486160740400) (lf 131957302001868) (lf 131957302001868)) (node (lf 3408241) (lf 7010501420816051503126) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7674728322658879438870) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 139646903238780) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 9371981929517390020684) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662171728) (lf 16845832248) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624254603) (lf 1089588) (lf 7305739403486046912544) (lf 13624254603)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297449857048) (lf 9371972930014716657754) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130743) (lf 7674584201973245181964) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 16107233392) (lf 104465416306736) (lf 10182836929063844724740)) (node (lf 139650796011694) (lf 12214501430) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401323032608) (lf 15234875406) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277077) (lf 7305649321597894688782) (lf 3277077) (lf 3277077))) (node (node (lf 2214780943) (lf 126452897726548) (lf 14899937368) (lf 2214780943)) (node (lf 13758980291) (lf 17046683732) (lf 13758980291) (lf 13758980291)) (node (lf 1080990369708572840) (lf 1022424878290599968) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3424597) (lf 91269397528596) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106501) (lf 95666437472300) (lf 14899396630) (lf 106501)) (node (lf 26941055131685) (lf 16107044908) (lf 26941055131685) (lf 26941055131685)) (node (lf 981902380672499858) (lf 1035951066443415630) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 16845946950) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 136348368306228) (lf 107762877497376) (lf 1171471)) (node (lf 31339772698647) (lf 1008901982364893230) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374874) (lf 1144040757646032998) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905641107641) (lf 114358605185036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870385950048390) (lf 963882479369502796) (lf 999907981276004408) (lf 963870385950048390)) (node (lf 14161600707) (lf 1008906378532208694) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 720658410395402262) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260711) (lf 8117423154432903200782) (lf 3260711) (lf 3260711))) (node (node (lf 15100813457) (lf 1080981567239487574) (lf 15100813457) (lf 15100813457)) (node (lf 100344827939109294114947140) (lf 125359358771296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 828752498033885220) (lf 1941731) (lf 1941731)) (node (lf 3539291) (lf 999913476418306068) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 131950321729580) (lf 7674701303260138422298) (lf 1630343)) (node (lf 97318524510351) (lf 119855089664044) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788998) (lf 1026940568519524436) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056371) (lf 16846127196) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 981884780365135877) (lf 8117315080136474017828) (lf 5435957261)) (node (lf 135801968320663) (lf 16107044916) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555817037) (lf 1022413881831981068) (lf 53332555817037) (lf 53332555817037)) (node (lf 1720444884832141422) (lf 6051207674188580175886) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780629) (lf 5637783557) (lf 8117540274411494113342) (lf 10805780629)) (node (lf 56630151012419) (lf 9371981917422762115126) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676901) (lf 138003608682518) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 999920073085517838) (lf 3473717) (lf 3473717))) (node (node (lf 88255274378863047984037892) (lf 119855089664007) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132676) (lf 16107143280) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 1022425978204897318) (lf 8389533805) (lf 8389533805)) (node (lf 3408231) (lf 84672461881366) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646725) (lf 963865983540641797) (lf 7305649331493499338784) (lf 1646725)) (node (lf 8781505959233624260750) (lf 95665833541678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 139646433460308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 5903633720499123699724) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 1105998) (lf 120957285662756) (lf 1543675923)) (node (lf 12416639129) (lf 136347495596084) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862875) (lf 1022401787338113038) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 7969687072256372719630) (lf 3547567) (lf 3547567))) (node (node (lf 1269909) (lf 136348368306254) (lf 120959433146436) (lf 1269909)) (node (lf 5973286981) (lf 14630469710) (lf 5973286981) (lf 5973286981)) (node (lf 16711999717) (lf 1022438072027676698) (lf 16711999717) (lf 16711999717)) (node (lf 3260743) (lf 6125039689778361270292) (lf 3260743) (lf 3260743))) (node (node (lf 100616656707747) (lf 125352647884805) (lf 100616656707747) (lf 100616656707747)) (node (lf 62127843434569) (lf 1035940071327039564) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 1022438073504071728) (lf 7584211023) (lf 7584211023)) (node (lf 3539313) (lf 7305658333195195957270) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 7969885235038023893014) (lf 1597573)) (node (lf 1384615) (lf 112155286732844) (lf 1384615) (lf 1384615)) (node (lf 1080987069898653840) (lf 119852807913550) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194321) (lf 12751495230) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476885643) (lf 5637570565) (lf 999900283083882528) (lf 11476885643)) (node (lf 100067571941522) (lf 963865983540953134) (lf 100067571941522) (lf 100067571941522)) (node (lf 136903762043081) (lf 9372026973210245202010) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 7674638245168773726220) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 1015813) (lf 999907980739133488) (lf 83572884127876)) (node (lf 12819308705) (lf 125356540198966) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212065) (lf 1022413882368851988) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 7305658328797149446158) (lf 3326231) (lf 3326231))) (node (node (lf 4228079639) (lf 8926494804) (lf 4228079639) (lf 4228079639)) (node (lf 14698504331) (lf 126458199326806) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 1022431475360464928) (lf 909421) (lf 909421)) (node (lf 3408215) (lf 7969822183543728963604) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155205) (lf 112155286667271) (lf 7231844337501482516506) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 981896874993221676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132995624981) (lf 125352647884878) (lf 51132995624981) (lf 51132995624981)) (node (lf 111830139851395718072385586) (lf 15235416144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96216999387275) (lf 139646432870407) (lf 108862389141536) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 1035923580129165358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350219) (lf 137999715950628) (lf 122610379350219) (lf 122610379350219)) (node (lf 1024123) (lf 14899314700) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 1008918475777507404) (lf 114361557975096) (lf 3825410071)) (node (lf 55531042086981) (lf 100063880265782) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 792716004433461270) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 999906878945787918) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 117656670666838) (lf 1335331) (lf 1335331)) (node (lf 121510062301387) (lf 15033401440) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958115) (lf 891802892817186852) (lf 1958115) (lf 1958115)) (node (lf 3375457) (lf 999920073488171028) (lf 3375457) (lf 3375457)))) (node (node (node (lf 598023) (lf 95661001654277) (lf 107762474844186) (lf 598023)) (node (lf 131403519221903) (lf 1144037459110920236) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441748167) (lf 119855089664084) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 5682236762817187397644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731956877) (lf 1035927978913873974) (lf 8117360116132747804708) (lf 9731956877)) (node (lf 9076626847213796245654) (lf 112155421147188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 891789698677653516) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902529086) (lf 7010438366023221690382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563942553) (lf 119852807864325) (lf 120959030493246) (lf 14563942553)) (node (lf 98531217821732469624815622) (lf 13690896460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 738675007928172570) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211577) (lf 5903633724897170210836) (lf 3211577) (lf 3211577))) (node (node (lf 1026913085091496068) (lf 1026943869403299936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854107422429315212) (lf 17046683772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 138003608813606) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 7010483406417541988374) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384601) (lf 1008901983103090734) (lf 90170691190816) (lf 1384601)) (node (lf 62125695672337) (lf 8043600166933097791534) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061472918) (lf 1035945570361720918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 5903651734897633214476) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 14362386518) (lf 104464745218086) (lf 1812127763)) (node (lf 16711622825) (lf 1008926169741606964) (lf 16711622825) (lf 16711622825)) (node (lf 123160269373654) (lf 738668410858405902) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227913) (lf 6051252710184853962766) (lf 3227913) (lf 3227913))) (node (node (lf 1319061) (lf 9060712526) (lf 118760544075846) (lf 1319061)) (node (lf 14564270279) (lf 16107044942) (lf 14564270279) (lf 14564270279)) (node (lf 16175128745) (lf 16845586458) (lf 16175128745) (lf 16175128745)) (node (lf 3490125) (lf 7231844334202947633172) (lf 3490125) (lf 3490125))) (node (node (lf 127005875298467) (lf 1144039658604183652) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461298487368) (lf 1144026463994544204) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7449927727) (lf 11811971120) (lf 7449927727) (lf 7449927727)) (node (lf 3473779) (lf 999895884366217238) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 7231979443291280621590) (lf 155655)) (node (lf 8486322024707362447494) (lf 126452763689062) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 101553901350691461164236816) (lf 981896877275037772) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734831) (lf 891813887933464632) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812045835) (lf 1116988374160179246) (lf 6789194540624220913696) (lf 1812045835)) (node (lf 11879702697) (lf 119858445107246) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 8486511200076538052698) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 7010483400919983849484) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 15033171975) (lf 114360350015526) (lf 10403111059)) (node (lf 69823216672815) (lf 1144039658134208564) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 891790798189281294) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7231844330904412749838) (lf 3244301) (lf 3244301))) (node (node (lf 1220749) (lf 119852807913477) (lf 999917878491414608) (lf 1220749)) (node (lf 14564335817) (lf 14630469716) (lf 14564335817) (lf 14564335817)) (node (lf 16175112361) (lf 792721501991600160) (lf 16175112361) (lf 16175112361)) (node (lf 3490127) (lf 999887088138846228) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1204363) (lf 3473791) (lf 999913476552523798) (lf 1204363)) (node (lf 1450153) (lf 639020) (lf 1450153) (lf 1450153)) (node (lf 6107603027) (lf 139646433132622) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 16845930564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652990688889487364) (lf 119852807651333) (lf 7969849211738563002400) (lf 9887652990688889487364)) (node (lf 11363716797751741530132) (lf 1144009971320127534) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008925627905540248) (lf 1035951067919859808) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693419988264583224) (lf 101164465455116) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 100615582834835) (lf 17046741118) (lf 118759067680816) (lf 100615582834835)) (node (lf 12416589985) (lf 139650191573046) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 1022438071625023508) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244321) (lf 96766553096206) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 139647037456468) (lf 1318945) (lf 1318945)) (node (lf 51132458688525) (lf 123159932829786) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007727) (lf 10738229280) (lf 1007727) (lf 1007727)) (node (lf 3227993) (lf 104463537258516) (lf 3227993) (lf 3227993)))) (node (node (node (lf 122887) (lf 8926167084) (lf 87971265249306) (lf 122887)) (node (lf 26941189316623) (lf 119852807913516) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 136347764326478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 15235481688) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 100060793061381) (lf 999917875270189088) (lf 1187857)) (node (lf 101717107859607) (lf 13690830900) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 693631315072991244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675347548) (lf 6789068429939049660430) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825475609) (lf 1080976069681348684) (lf 7969876249829001691198) (lf 3825475609)) (node (lf 918844288368394372) (lf 8486466144289054965814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1022425977131155478) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 108861181181966) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 1026940568519524357) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 15301836900) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 124809469263908) (lf 1859755) (lf 1859755)) (node (lf 3375461) (lf 6789095455934860443670) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187975) (lf 11678048302) (lf 118757591285786) (lf 1187975)) (node (lf 131403384938639) (lf 136347764326444) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 123153624596564) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 999877191997177868) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456909) (lf 100064618840118) (lf 104464611000356) (lf 11879456909)) (node (lf 66524279119913) (lf 123151745400884) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839366271999406669900) (lf 124809469067276) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1148555360443547838) (lf 82472901722126) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14698111115) (lf 125351037091845) (lf 108864805060676) (lf 14698111115)) (node (lf 1035945575462789254) (lf 126457528238156) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563297027211302) (lf 855768598240018458) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 5903651739295679725588) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 1144037459715145824) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364581849158054887438) (lf 1117004865827618892) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177957) (lf 1022424879364341808) (lf 16175177957) (lf 16175177957)) (node (lf 3539307) (lf 8117288050842128351254) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 999903580947726358) (lf 548875)) (node (lf 3825541159) (lf 1144046255204073477) (lf 3825541159) (lf 3825541159)) (node (lf 123709085556881) (lf 9371954907919625748556) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718383) (lf 1022438074040942648) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 95666572329006) (lf 999895885037305888) (lf 9597722763)) (node (lf 16174686377) (lf 131953073193006) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769417) (lf 8486529214475047567450) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114800375) (lf 999887087601975308) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 15301927012) (lf 8117396151526836600880) (lf 14161240211)) (node (lf 17114325175) (lf 139646433460276) (lf 17114325175) (lf 17114325175)) (node (lf 53332287299617) (lf 990869989991612430) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 999887087736193038) (lf 3162383) (lf 3162383))) (node (node (lf 2214813719) (lf 125353251864660) (lf 14899871824) (lf 2214813719)) (node (lf 5302231115) (lf 16107044948) (lf 5302231115) (lf 5302231115)) (node (lf 16712081577) (lf 1022418281220735008) (lf 16712081577) (lf 16712081577)) (node (lf 3260753) (lf 8117306064141126238228) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597587) (lf 119855827861509) (lf 118757322850326) (lf 1597587)) (node (lf 11745452195) (lf 15033172012) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 119855089664078) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 124809469542470) (lf 958563) (lf 958563))) (node (node (lf 13758472331) (lf 126452763508788) (lf 7674728328156437577760) (lf 13758472331)) (node (lf 31339772796967) (lf 963865986091106350) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454455960) (lf 9371981942711529554020) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130745) (lf 107761535320076) (lf 16712130745) (lf 16712130745))) (node (node (lf 963853893275631750) (lf 112159246368844) (lf 104465953177656) (lf 963853893275631750)) (node (lf 13624713411) (lf 918834387863830582) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 16845537300) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227941) (lf 7231979438893234110478) (lf 3227941) (lf 3227941))) (node (node (lf 1319065) (lf 1026938371845161046) (lf 1319065) (lf 1319065)) (node (lf 51132458639373) (lf 136354072559706) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 999907978860085268) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1171591) (lf 123154362794028) (lf 7674674281662374150170) (lf 1171591)) (node (lf 34637770711055) (lf 139646433132588) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 117656066375764) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 138003609256028) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 100064618512438) (lf 14899478560) (lf 5435957263)) (node (lf 100617327796375) (lf 14630469684) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1022407284762116108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 81373390077966) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780631) (lf 112159246745676) (lf 108864402407486) (lf 10805780631)) (node (lf 1026932878649892996) (lf 8486484158687564480566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134604257418382426148) (lf 1022438071759241238) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375413) (lf 8117540248023215046670) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 1035947770123173978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960629957) (lf 15436054630) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023323630321834) (lf 1022413883576811558) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506533) (lf 7969687076654419230742) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1187973) (lf 95666571952174) (lf 6493992592248802672672) (lf 1187973)) (node (lf 8781442908838841073806) (lf 918829986595897390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 1144046255204073556) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 7231790286609372577804) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027202705) (lf 13691314252) (lf 999913477492047908) (lf 14027202705)) (node (lf 11511308765289750265880) (lf 119852807913524) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101305037) (lf 675618016075104270) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 7010456380421731205134) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 126452897726542) (lf 8117540277710028996676) (lf 1319067)) (node (lf 5436416071) (lf 139651667968076) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 1022431474957811738) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342661) (lf 999883789603913748) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 1080989263955099748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412365) (lf 981896874993287244) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 936845487771353136) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 999889287296352278) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 7969876227838769135638) (lf 1138821)) (node (lf 11342766245) (lf 139647037456508) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069898653896) (lf 1117004866096398412) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662171696) (lf 891817186468347966) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403045515) (lf 5234917381) (lf 7674674284960909033504) (lf 10403045515)) (node (lf 3691421747) (lf 918829989817319470) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 9150621008329054142554) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 7674593209172499939340) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981044251920580612) (lf 16643981317) (lf 7674728336952530599984) (lf 10182981044251920580612)) (node (lf 1564857) (lf 117659958689846) (lf 1564857) (lf 1564857)) (node (lf 1585320401054597152) (lf 16845488142) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 7674584203072756809742) (lf 3293461) (lf 3293461))) (node (node (lf 4228128791) (lf 136348368306260) (lf 14899970140) (lf 4228128791)) (node (lf 14698520779) (lf 119861129461846) (lf 14698520779) (lf 14698520779)) (node (lf 1117019166727536808) (lf 1130511269347491872) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3473749) (lf 7674638249566820237332) (lf 3473749) (lf 3473749)))) (node (node (node (lf 172037) (lf 1089580) (lf 6493974574551758274586) (lf 172037)) (node (lf 26941055131661) (lf 16643981356) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076883) (lf 1080987063388209230) (lf 51133264076883) (lf 51133264076883)) (node (lf 974931) (lf 1022435876628267088) (lf 974931) (lf 974931))) (node (node (lf 5301739535) (lf 8321925125) (lf 7969885240535582031904) (lf 5301739535)) (node (lf 34638307680279) (lf 9371954891426951331886) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696388745191309338) (lf 1144050653250683000) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16711884985) (lf 999917873928011788) (lf 16711884985) (lf 16711884985))) (node (node (lf 1253401) (lf 981896877879017548) (lf 108863999754296) (lf 1253401)) (node (lf 8338874188302428700867) (lf 1035927976699084854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 1022405086409916438) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 999903580410855438) (lf 3309863) (lf 3309863))) (node (node (lf 1843361) (lf 1117010364258517078) (lf 1843361) (lf 1843361)) (node (lf 100344827939109294114947084) (lf 126458870415456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 1022418281489170468) (lf 2056429) (lf 2056429)) (node (lf 3244381) (lf 114359142055956) (lf 3244381) (lf 3244381)))) (node (node (node (lf 139271) (lf 136348368306220) (lf 7969849208440028119066) (lf 139271)) (node (lf 105015240155303) (lf 1144034160575987756) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788950) (lf 1035947767908483156) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 1859806) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 981884783251111990) (lf 91270471270436) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 16643981364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 828739303894351884) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 9060384846) (lf 999917877283455038) (lf 12416393365)) (node (lf 56630687948871) (lf 1116992771468492854) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 16845553686) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 120955809267726) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414891845003001860) (lf 119855828140122) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8117504253868195217548) (lf 139654083887216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 1022431475763118118) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 6051252714582900473878) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253521) (lf 963865986829303854) (lf 7674584212968361459744) (lf 1253521)) (node (lf 1450033) (lf 1144009971319865390) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 981902374833176662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16645005540) (lf 7010438364923710062604) (lf 16645005540) (lf 16645005540))) (node (node (lf 1812111379) (lf 1089620) (lf 14899511332) (lf 1812111379)) (node (lf 16711622839) (lf 8322187316) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862871) (lf 720654012348891150) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 8117261024846317568014) (lf 3383707) (lf 3383707))) (node (node (lf 14832328853) (lf 136348502523982) (lf 14899773508) (lf 14832328853)) (node (lf 5973352521) (lf 15033172046) (lf 5973352521) (lf 5973352521)) (node (lf 15504023721) (lf 124809469181978) (lf 15504023721) (lf 15504023721)) (node (lf 3342663) (lf 6493974571253223391252) (lf 3342663) (lf 3342663))) (node (node (lf 100617059377319) (lf 125353252061284) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 1080976068271833164) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 122057602654256) (lf 7584210991) (lf 7584210991)) (node (lf 3359091) (lf 999890386807996438) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 8117459187627968741398) (lf 1138823)) (node (lf 11879653541) (lf 8321925164) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898621072) (lf 123151745450062) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194289) (lf 15235268670) (lf 16175194289) (lf 16175194289))) (node (node (lf 13624369291) (lf 8926167092) (lf 101165807632416) (lf 13624369291)) (node (lf 31339638579221) (lf 981880382318870574) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043033) (lf 1144034160576266330) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781943) (lf 8117360102938608271372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1089660) (lf 108863462883376) (lf 1237015)) (node (lf 12819243169) (lf 126456051843126) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179345) (lf 1022418280415428628) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490079) (lf 91268994875406) (lf 3490079) (lf 3490079))) (node (node (lf 4228079631) (lf 8322187271) (lf 4228079631) (lf 4228079631)) (node (lf 981896882577490058) (lf 131955757547606) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893027) (lf 1022435873407041568) (lf 893027) (lf 893027)) (node (lf 3424599) (lf 8117396136133673811988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 112159246352428) (lf 7674566195271317061658) (lf 1220741)) (node (lf 11068532857727317475340) (lf 1080976068271767596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076869) (lf 1144039658134208590) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 16846028880) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 12214902838) (lf 8117504229121800667168) (lf 783705509597364358)) (node (lf 93696104730988573316399126) (lf 1080959576402952238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350171) (lf 138001058127928) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040507) (lf 5534689832924518449166) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 1026932874152804428) (lf 999917876880801848) (lf 5972893719)) (node (lf 97926090784102505085681668) (lf 1144014369366589494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 1022413882503069718) (lf 811075) (lf 811075)) (node (lf 3359023) (lf 107761669537806) (lf 3359023) (lf 3359023))) (node (node (lf 2617548835) (lf 117656804884566) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 139653010145376) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 1022431475628900388) (lf 2056431) (lf 2056431)) (node (lf 3408225) (lf 120956211920916) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598033) (lf 95666437521454) (lf 108861986488346) (lf 598033)) (node (lf 105015105904807) (lf 1080989262411497516) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441748119) (lf 1144034160575987796) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 5903597691702104670220) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 1080963973643681797) (lf 96768029491236) (lf 10805715087)) (node (lf 9076653869361651826838) (lf 1035940071326974004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767885) (lf 1022431474018287628) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204310257855) (lf 7231799294908138962958) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14564139161) (lf 119855693643854) (lf 14899724350) (lf 14564139161)) (node (lf 127008023044291) (lf 117661435084876) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 747682207182929946) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 6789077440436839301140) (lf 3227961) (lf 3227961))) (node (node (lf 1026913085091496068) (lf 1035951068658057312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898083468) (lf 112155823816780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 15235072038) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 7231844335302459260950) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646745) (lf 1026916381478387758) (lf 6789149504627947126816) (lf 1646745)) (node (lf 11215841098488869093392) (lf 112161863598126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 9371981935014948159574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7010456379322219577356) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 14362402902) (lf 7305793449980110340134) (lf 10134659219)) (node (lf 16711622809) (lf 1144034160575987764) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 792711606386950158) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 6125039686479826386958) (lf 3260681) (lf 3260681))) (node (node (lf 14832378005) (lf 139646433083397) (lf 999920076843614278) (lf 14832378005)) (node (lf 1646791) (lf 16643981390) (lf 1646791) (lf 1646791)) (node (lf 16711999689) (lf 738678306463055904) (lf 16711999689) (lf 16711999689)) (node (lf 3359055) (lf 7305631310497920057364) (lf 3359055) (lf 3359055))) (node (node (lf 127005875364007) (lf 1144039658738401380) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553310987325458780586000) (lf 9150548943038434689100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 15235153968) (lf 8523735119) (lf 8523735119)) (node (lf 3506547) (lf 96767089967126) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p31871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35540278d1318a60144324865500a60b742df85cb009e09bc7088c8b1bf5218e15a886298a7014c6ee4c0398a6139460151dd89ba136c5f84c6798ce16fc02785cb00a609bc02886490caa0b7470a8e031aae345c6f08c8b856a091c4314c678d8a1b0c8ee8082980f301c6458c0d09b2319a645c4d309aa2fea603cc8b180e137c62e529385060bbc948c75f0e9147de8fb8704a51f128c946c41501054a2e0768328a513163c43f854b03c628e456c81d11b952d66341868b16b14a1e15e88250eaf20243ab52858ce21fee40487fb0c791d4640b87508f4f20043d3470f901e1c3a93dc7a710021c9a710c6830bf211ec1a886dd2456158a697c68908aa48442b14c618f163156408870493930574075c0eb010521fe324864110fe1ae462a89c902ba36aa4e4cc550b1a163c2c18bc71b5631844e481851ca931862df862b1c7e49ec075808323c2013c71a8d1707c225aa62ac6410c9221fc35c8583178e16fc6308c550c563884697528386ae25aa697c6490c821ae42c68d2e9c4338fc32086490b1a1ae4283850d1caa3964253817b08ca32966be818f1aad31562c6858f0d8a1b0c4e48e550a4a140472c49c98d8a315436284db09c232944e44c618c82192443f86b90946127c7104c5598c2135c62a4e218d8a1b0c71052818946477624f8e2189f639624e4c9cb1392020a697cd2f09462ed2697c90f121a49ca43fc6b71c9215e42c68583178e172c2df831706460c8417f82f71c4236ac3158e031a5e39542858ca523ba4a046f0826d048a21fa940c90f2395329636286c3082210546198ca5181248d46424d2f8b7e18ac0c48e491a5e2e2c2218e2700860f0c1a746ff8dfe045c3f4871498c3315463084dd081a2fca93ed27d0df949fe3d3927d90021e3293dce3f0b92010c01e83d91c4e33b41d5893e8e5f200439749fd93fa27fc041527981c6020a93bc3190c5549d61458328a4e70a441478082a39f469c33591cea4e31b0c34b860b0dc946fe8df87aa857f1a3415f479f90121e7a937c7c50f0d49b60778082a4d71d643ecc7f30fb149a6409881f9042207c36a52678f7e144a932c61704ee09b2931c4290965498640b87bea4bf204c3bfc8210efd484e29e9212a4bb1a0c2fc86d4a4b7171432b84cc857f048c15f525986ae158a92bc0e1018149561c28082a4a707a412951fda3fa018a3afc8010ebd1d8e3dd8762a4a310a422b46f78be61bda927c5f30da94936304862a8fc71f8c2d8524b8c0e1b8a924c60904d9491e0919034a47f1a643714af58cd62bd2378c6f1102948a61f8861aa4371b041c885e124351eb691785ce8def1b043d686f72451474e91f879e8def1eac36a86f70c5a474a922c8210f5548a636084b7096a16a491446db8d7e1b6a921c5ff0db5474630386e88f871a1c36c47ad8d7a207c41186f70de2204c3d691d08de71bcc3e15241820e04d2254c5f323911296241845688fb129403f84a888ef11f43268476a47f202441246c78d7e1b1c91ec7450daf1afc34185f90dad159e29e85668da319ac368523b86261b9291cc5450a92080a3eec6f70fba16c291bc5b1102620843ee47b38de61eca91ac5e109ba48ce35f92330d8e204c37b87ab103e46da919c3930bfe1afc31686310daa10742595231902e1eb2917c399072a00ca916c6d5083b10743d6522ba42a2092914c6370da9489e2a385490065489634286d48ef71fcc3bd52238c2e488640a88170fd9487e8d187eaa43b109c26c84b2a437208c37887ad103e1bdc40984dd0d8e18c425952198be6485e35f86d6a40b17ac2e74745a40a207a37ac6f50e89485640487d68fbf1f7c2d8521386ae159a908c7d90fe61e82907c5b10f621fcc3f142438b4616bc30d824307d148360a9812ca417109422a46d58d7e1b52904c7ab10421de2903c7ab240b208440947438fe61d0a901c0c50186009c03b812ea40303fc08e51ff85de018c3b091fd8fd21bfa8fdc29b0cba042c16d51f9865a0d8a0eec041042e07728fbc8110e4947d621584c882070414081865ca3e704b4350812ea33b1a7c8ce51f186f6106a8f7c45b08c619728f6c03f02ae020a8f1c56d06fe478a2b7c5450ade173a0eec1c303b947ae2f585e90b29097e12f81c90465466e8cd836706f20dec1ea51e380a6478a8f4c4c50b9d479e1cb85cea3cb20443a351e3840a00c41b251e180aa0dfc04151df8a8a1b0c34b865c8e5b204439651db80a6476a8eec0530436476e102801b010547660298219040d1dc64078770a3af1b0c34791cca3ab102404151d390261b3a8e8c4b5096e18c48e7c5a10d9d473630783110dc9472e17e82ff0105472635f868706121b728e3c3890105471603b84a6a3871df42d886f30fc9470614c82f303ea0b628dfc8210f7910763788822882f105c03d841c876f0fbc1c783b6a33f467c26751b18a7619c42ef91b0a37b120c28851bb8d4219728dcc6c5072e13328dbc6bf0bfe0e4c36a8637096546d68d187bca36719b42f186c8a36307442a851af87de14428d6c3850b3146ae35f87ab0f5a1bdc378881310461b1c2ce86d4a35316c441187df902e1f7a8d3c6c1084e136c25951a5865a0de433a834aa347208440f51a18de620a28cfc431086600ca8cec5450c1a07fc2b8519b86660da28ccc69b0dd5164e1c7835707c916462c880810b25) (ReplayFast.packedGroup 6 0x7b20f7c04b03dd07ae02581ea823700dc08d41f1809607c208bc037022d0d6e026835a86bb01341ae4359809a0d6236cc6bf0db1159629e85648f27205c3c947c9902e1f223e2c8210fc11e6e41087d28f1f20843cd476d8fd21db239ac7e90e691c263f487088e971fa43a547758fd21e3a3b5c7e90ee91d9e400876a8e272004389473d8ece1cf2390c7670e411e8e3e287a28f331f143cc477d8f8a1df238fc7c50e3d1f8e3f987e28f971fcc3f847bb9012201a3a9c8090ea51e5640487948edf20243e547658eca1dba3c8c7650f211dde3b287768e9b1eec3a647378f761cda398c7bb0e611da640887688ddb203c3764733901e1cca31ec7ff0c791f963fe863c8fc31fdc31e45b18fce16c2381c7e50b611c063f085b080c71c0c03146fb8e02018a37cc6fb00c51bbe37c8062802b1bbc00a52438d7e490a367c6bd0d9d1b3635e86cc896f1b0425b44b98d8212e2259c6c1096512d636084b48a9f14ec2a745518a761542199c05506654b2602792c8a41b0144906529b8d864a6a6e5c6c31b95495e0279256a52b17a494a51d18d864742925c6c3249548fe361923ea3e701448f95201807e48028fcc05523f149060289240a5b317fc91251f58d8a47d212fc09d04bd478e10e91e2a39b1b0c8e6420180a60802101c05304050816029820486cb01541b2436980aa0da21b1c05506c50d8602a836086cf01541b346e78d861b9a372c6c30dc91ba636186e88dc71b0c37146eb8d861baa8ccc6c32331081e029820689971b1426544c98d8a1322267c6c5099d131e36284c6899b1b1426641cf8a92073a19bc547066d031602780c48ae315142b8412f80a204ba098c051026104d602881348267014409940c3809e030a05fc04f017d030602780c0816700f4059411d807e0472096c0510259076e02081da83c701040f141df8082077a0f0c04103c10d260218348868f010c1a3434d80860d321a5c04306950d3e021834ea3671af48d9455d8a861572965c04f25954b1635e92c4a5871af496152a980824aa292dc6c524b548e60299238a34b010c8d252bf86164afa96bc0b906ae3d1a376c6ed00294b5606d8e4986de3922969c0bf01324b4604d85cea59f412c84281911e3d468632e811123414b36216842f006546862e391a0a3bb051401d91dca343171405092268f0f17e42b246dd8d7e17fc1f486dd23421e1a965c0e325910cce1998362a593026c06052c7809e014c13752c58d822ec211dc5df03a208ea961c6c10d7e327a960c05508ed4afe2fe86830db94af629d853d19594aee1c783ef07d131f6341868518f90bee79c824721f90be617d82f8a55f04a495752b98d2611e432286b8a56f18042fc8abca56b1acc3588160a56714dc6f0c4a11bc14ac60a981510d714abe24f847685f30be404152ada0f63e1c150909ca5573e0476183e11efd4aa6035802303bd4a9e7da8ecd07c23eba851d0a31e0a0f8485252a580a2014c1704f079e0e3f7c0cd903ca087410c7f3819b1e19019641b80650af2475c48f8583121a19a429d85e3112a244449381d10a9e4974951d1a30f8d498629e85fd0d164a8a032c8950b062434032883710ca1aec94d92610616249a930c04103a2439a40ad26110294a8e0f4856480cb20dc44a8583121a019443250d791da139447b406583a2005c0378065017e006c03990d70af2080a86bc0411e360c6486b824721bd4a86322845f0d714a7e33485db0a761af43e3874f1026154415584450d9d4a7633485db0d931af4364529b8d1e372a94cc51b03191cee3f9873aa52f07448715295807a010c20683dea5130e4c8d346cb8d7a1b2a3c2c7f30f094a0625f8168a3bb110c8ee47cd853a19723aac7cd0fe61d5239cc7cb10121ce293dc5c30c551cfe410873e9c2338440314dcb8c0e1b92475c4df23791eae3d588210f7a14423ebc7d710121e0a43fd23310851aee475803d008621fc36185c924f618a435d83dd09a2247c9408dcb10b54a062ed86c51b96210c919884a9b9700f40208dcaa4fb1fcc3e64dcb9c06372c11c8ceca4f723ac01e804310fe17241ec86bb923e23dc47686690bb614ec35d833d09ca15343e5880910321b3a8f2c5f90ac51bf640086fd00c539262028e3fa4fa018a71ac7cb10122062629c151010523ae43f928918a623ac2df862b0b1a1b1436186490c820a4493991cb25021ae212bc2570405385693d849281d7272407586b89bc3128c04140eb82b603aa475c5db0af214ec027805511d61adc6f08e351c291fe640b87f90c7938d671f8e3507c2345a70ac65300a20154324847b12b639242298e349bc301446ab48eb80a6014436286c30caa192432086b905ba23ac6ab8de1056a38526f0c0531bc123ae24088eb11b2237446585f923ca1264469842906ae34ba8f2c8eb11b6322e26b923298a7163464586490c82314c35c862923ca472a37fc6ff00c547967248e030ca619242e585bf00a2013c02980551aae345c6f0826f1c6a11ec123845310ed477624a81170f4b1e94388c8110e21322e2c6887f18a603a407684150822322a382c70523ca0a1224ac3750929322e2a58e491b56322c6764e1198aa1bea6eec7270359322e362834f09e2389c72a843f075e142c5f84c5398a6105472c86c50d861402633c4d723b9314e35b86290b1e319c28f928f00a2)) (q (ReplayFast.packedGroup 6 0x1c2e398870aa8ab156c0ef545388de0d82a28c00d0151513e3988716a89b0ad40df81eea897021405d54498aae0d2aa23c08f01ba0302a22c6590c960b7210fc21f03bd510e91186cea88308840ef543f8d2a0b6292ac04324a950f604780b2990f321c63184d718ad321e27084db190d50ee2158478a87310a42128c5ca86f167490b54358d0219fc5a554339c6a1532201c0cd0196422a1fec0d9019e3c0202fc3fd00be100aa18c441022d50be27684fea85b0b14099542b8bc619ac36453178d064c5c36b54298c9e196c23c519b86f2466aa13c7bb104950960df81d2a8471b6c8da8514a8430d4422c541f8e8a1b32a0ec14f0265506e06f80c28e370454388871aa833180490b541783363c12a0ac753054d504e14b93bea807120ca0184a48d9719843655411884a4f32a07c66b265950360918456a817120c28953e78bba4f9aa04c67b0db1501e0ff82e0a80b041c09754038a261e3c3de54018c6e16a425953bb845a4eea9ffc829103a4ff636d86d90b3a18b436753fb96fa0fbc5b453e18cf64f829fcd3f516414fde0e886710a9d4fd618487c2a7e70c2c36c53f18616180436d47f18d36183c3f853ef8cfa1fea9f6c29904054fae06880ac947f178451f4a5f8bb6178c52f53e9884e12d29f3c33d0aa14f961c9860307d54f8e05c838f04a61bd42d853e18d9e1d1436c53df824604cc81a53dd8d3a19729edc5ad09654f66336932ca7af1a3c37353d5811e00ca9d1c60f27454f4e3488570a7a31a742b853cf8bfe47229e6c1232797121422b53c98bc24c0a9e3c12306ae11629e2c68b0d1a31ea9e1c14d025949ae34387af0f661fec41485a5239128fe2f18a3e85771a2c0f4926124d60aea9e0c68727054efe29e868b0ff5467e301919e879f0f3c2e753bd8f761aa29ddc0b90c060942805c18f0326402a2cfc59f0d9d4ee6040807d095d4aee05c860325754ede091868d094b109425253b58cc24c329d9c12324a1312e214842718954ec6091868d24a14ebe1c980b90c060fa29d6c15302654eae2d286d4a5234a4414253a980ee10829d3c66b0d9540b681681951ea14e960a7812ca7470c4437553998bfe490c1f7939925754e8638886f8a73f01dc257539d8bd60d2a9cdc66b261a481c3e9539983321452224c39709da133214fc7950f761fec224829f0d5138fe71f84008b4319ec33085a0a72f4c7441153958bb619a43675393813203129c1c42727054bce1cb92f2a72313ac298538f8cd61a14241938da712144a8d5c6970c161b8a2d0d1ab096616842d49269a4d21b3a9c5c6730ff54e0e33584db100e46ac25988232705474e8e98456a7131efc3de86f123464e1e367859d0da94e168d184b3270716a436a5381867a17743378425088e1e5c93e854ca6ff4dec36a537d8de21b229bdc7450d914de60e381daa6ef1e6440e5375865a0d829b9c4e3261a0fbc9b8d2f910394dbe2ee84830cde109426f833d088e0ed43bd8796a6db02e4796536b836a14da9b4c18f20214d9e86190bd07c23c429b2c21d04014d8e0e58200a6c3110c7e0535f836e14d29aec33f0eca018a9adc7ff0d4a4d663cd8802a6af06dc29b463d8f6618f2999c33d26654d5604b80bea6a71bc44025351820e4d3e0a8812ca69b02e403b80c31eb14d2e0dd91caa69308a42ca53478cc61a9a9a2c4d70906499e4039266a68719b436547db872610a43ea87db246249bc3d184b907d6066c22c5341a462469a99fc27104e608bc102533d885212148d3845588aa4cee3cf87aea6731d3437d5337812e031299ac6fb0e9a0a0a90ec5dd24394cce26c92e30fa54cc6411932fa4621f4a996c5e30d9d4cae2778536a653083c3c34807a4621bc4403523b8d2601f424f923b0d714c9e04b9256a64b025c0605323836e0ca2990c60f263f1a3c371531d8de21b3a98dc689262f4c5c413531985120a1c04153178fb21fa298ac60f247d4c4e26a92f4a6230c44987c60f0dd14c36271930b8bc21b3a931c66b24c54c2634c91cc8b270fbc2c953078cc24c162f084dd25ee4c0e90386cea603038c06152f187264bc48d352ff8f0a1ec297ec48b09a6144297dc1910a294be63798510a37b13848de52f78852137497ac39109654bce27484c6a5e31ec43c283e8a5df13ac26352eda0da063c81a52eb9e22065c77352e9844e1652973c42725cb0e4c25952e3888e1e543d752e1a48a469a96fc02f02594b76083812ca5b7198436452d58cca122c35252d38df61d3414252bf8bc2138c36352a188ee11d4217812ca51f13cc21584c6a4c713843655259844e48ee33a8594a43b0cf42a65203844e16628f2c7830f3e11528e7c0e10185467e11687e2a3370cb41b24e498f6612ca710c4850d491f4e1c887d29a5f1afc7104821809a4b5240bc04d1c91090e30182429023013c969480f8a7a34ba404c413251d201e35e91ce90031b148cf47ff8d1249623fec0552335164e2fd85928fef1afc95f47878a7a1e1a3f9c64d25411fc6361923a8fd314f48f2425780a6095a3f3c6c124c51f8602892028f871afc3e147d38d8248722a6c53b0a99045601b81148ac714f42b141d5807207520ebc03903ad074e01c81d2868300ec1a0433f80760cfa055c0350155029e01a80a6815300d405440ad806a02b2092c0490249046601b81188177011c05d41ed8096) (ReplayFast.packedGroup 6 0x105aac0c02f2b01561e04380d51c2255aaac2c0270181560e07180c08ee70e2c3b9558188ce0d8238ec1250e3a0d723b9c15d0ee55296016820104060a6ca5254f38ad6080c3048598892353cc248557f82be1adc180557d8ada0812abdc56d06fe0d8aabcc385069555de0af86b72aeb0e2c255557386fe0d8270ace15035955c61968379068d55be1c184a6aadb1fc4307927128ae09b2ab5c0d5075602a2ab4c0870151559e1148082aacb037c0605563a92204ba169c2cd05a61972ab0c37d06c1557e07f812eaabb088c8f0555b8d361b9aaacc0190042020aaabc1c70539555600b801f01051c5e38b811aaaa75244aa355518ff21f542b3554f809a0cac9ae40958452165a049c093012a173aa77c465180d50f601b81ad0e4a1c9c38886fd000e045a633c55b0691085e10b94ee8dff00dc37f4c0782a650123b9c03d01ca020a1e6c3cd28791da63b487729807319c6038c0309c2138c5f74c6798ce301a12ac25504ba173aa12c4450e310efe07483bf012a02ca055c0ab0e165092aa6c0f705420452aa5c07d00fe15b42cc554986fe15b41995461870a5182aa3c15308ca04baaa2c6fb0ec60baaa2fc07d0102517c1a5554381ee051422087a5822e1e94248554188d6042c097553f820e48328e2c36706d201ec01580be8ed701ec8e240038ed647f40018358aa7b107c20c953b8bd20f72a9cc09904aa02fa9bac37926e9471e07791c6aa6f080c01480beaa6b0e041e18346aa671f243ea553180a2014ca2254d5884e5352a97cd19028a367aa96c7cb0f6154ae0a481411a49548e06e9522aa53034404380a6843f150c2a4821eaa4f0564257552581a2036466f545d8dfa1be4383871128b9548e04780be9c1303dc8ee4e058a861524a204cd99c1238141d58cd8aa4301340248d46aa3f035c969551d8c96195c2a2854706c611eaa8dc38b0b2d5446a8d8da12a22367aa8dd51b0a1e1434720551b9c72142c71b55198a8615240f055179c4a110c7234d959b2a110c6cf44b5885212d2a8ac5430a8e0d2aa89ce471c7a143c6d455118a123672a87c381069554362a1854500da01ac2ca550b840a09b2a84c0e90831541e6c78d8105423462721ce2f1c86114c6a9482187c22082a82c5430a8a540e03f807d0b2954061c4862929ff03bc20f54fd82ce059401954fb8be619ec90b54f9821a05a216ac04905aa3b9aa7ac5b30b7609c2239c15308ce04c216ac2d5009a3d1c2398f5302a6119c1be86b1095511ce9008ecf00963c7c23982c71e5a0b540268f4729f2110c79f837929e953e60258f1f11420a8478d94f78ab20772a7ac2d5009a3d1c2ab94f1865a0d2a239c04d1e8e53c423954f38eda1ea2239c04d1e8e012c8f18f1e88db11b4239865c85ab0b540268f4729e311bc7ac42d580963c7c0268f470ada0b5219ad49102690b560258f1f009a3d1c68b8d1523c60b54167865d066a0da2a2bc21b040947ce8f99457025948060a69200a9df070c0ed54eda6ca15c2a75c2230ab953a606f9354a9cf189c31085cea9cb0e5c27484caa77b4ef441254e38b1a163c04154e1825a11daa6fc687242d207e40f8802a9bb0e5c263526789ae122c93354db90061aa2a6cc69505b51ffe29e87fea9af1b3c90392e4a9ab1eac97251bfa37e4bf2a69c6cf29a34d4c35254cf852e1a343e254cd87ee0e4c2fa85d509ae1b3c40d8813103a1e1492286f307d24bec25b54cb8ac61a941a8848108e91bae27c86eaa6b717d429e935aa993054409954c78f36204aa62c81b0f961852a61c42b08e9377637e8ddca6c345dc9b09194a98320943dd86a4a97f468c92e54bd89e647d2a5dc20305b14bce27992f2a973034c13f80a718aa1d1a21dc6a526b2158a153c7530f761fec153843b0d5152de303923ea96b126435c54b38efa1f3aa58c4f50dc552be11181e2a95b0e141a74757852e1f12319c4d725ca1ecc40e86cc857b18cc31686310cbe1d5c3cf82bd08ae0b8c24086b8a9570d5c40754a98be6175c1fc8614a94f09dc30b54a58d3e1972a51c5eb07aa0f74074858b0b12020aa50c66d0d91527e2158448a937487c30a536389c21b4252ac58126c615c2526d49902a604bc906845f059a525a523d49b14aa291c26b8a4c94ab134c2708a54a93b163c0328082a937292452984db14b55266084810b292f1ac4356865ca92b0a840e954938262524608581090cb9523e306826ca91b16cc2e083d8a7a716549e9859a87bf0f7c2dc83d6a9170454a44c2eb0e2f1d8c38b471986da0cac08b8719067d4f4623e84af00fa4f442cc54878aa60f141a445698ad20d8aa42c5bb0b9a0f6aa41c6230c3a173aa35c3850bd251aaa40c6b728e651fe2f38596a8fb1494315471d8eee1c72810c04d009240823a6c60b0dd50a0637d874d05011d9628791948e1b0cfc3b2870ca8f7166403e84aca8f303a420f547786fe0d9a528c5b30b820f6a525ca4b0916121c5224a4b9496120c52847198eca1c62a3ac08100f2107aa39c6b70b31510e2ea9442a8e30ab4091941d205d0b7e1df83cd0b9d0b5e16f864f05ad51be1e380e9005602caa36c7d90fc951ae2a98348a8d30374a1e5467821a1972a32c0f5022d518e2ac81dea8c3156c2cd545f805e0472a2ec115001a029aa2dc2ad03dd516622784a685930b24160865ca8af0b3c32e473183aa))) (q (q (ReplayFast.packedGroup 6 0x45d2b67c6a3089e121423e9140a7b748c49ed5671a4b659c426656cda19240bc0c79066ad9717cc2ea937aad93107497256c78be65652b62c17b02f20f6ab61cba7177a2efcb60c67b27055afe322847ead7b11e423b842d06c55aee1cb84ed2b3d5ae634c84f90dcd5ade8648f53032a40ba153c2a710315ad6205834aad6713e491f56b18d361b92b57cba72d5b4a245bb56ab81723d42b38c431086659c42e756a99e6a40340ca90a898131784604563587ee17d4b1a51bf87ee46fcb535655abb20e2cb2a47578d021d5ab53c4d325cd5a961c1834ea387470c1da56a3808601042ae56a18d3211d2999c427266555461ab9550ad3f0cf45d4569d88661122b4dc42527955a661cb83daad2f1a9421f854cad2b14f42fd83930fc54fbe095842f02214b3629e93ee88db0154966846d0221590e1ed964307b95a4e2e2865cad230fb4297568f89321a4ca1d56078532581c0fc81c50b8209d2932c1fb24c95a3626d93e8ad1719d4a755689871e1f8ab43c19b1ea95a1630187e2ad0707b439a8728ad03014c02a8570acff0204101567d98c20ffab3dc5f10cfa1592b3cc0f70229113601b803b089959de33e86a6aceb17d430b56158d1214f41c983572c2a1c0ab27c53d2c9d59ce39b80148f9b00bc01887ccace308c41178032acdf0fc41da566d8fb21ffab35c5df0a991c063dd8700acd314f42fd87e2accf10ac32e566589e6530ab31c12909360582b30c031068653aab2fc29b006538863328e20ac5b1994b1656198cca5862b2ec5f52ca5596e1a583deacb307fc16c4e218cfe3882751cea507523a8ab2bc07f2cab01f42cd565387e21852b28d46903190f9e1a883e6ac9f1a243fd564d83ca0b8c16c56198a7a19f4b0c564b82020472153c665054d5926992818cac8f0e0c1a3564586ae1f6e3ed87feac37586c0b443138c1e0c4c8cc5641866259029e5c67f2795590e204834aac830e141a3563f805e05a2b1ed46702d1479e2f491e687730e3c1dc563b81ce02cab1cc5e50fc558de8658441218d400e08395909e5742747959002a45317d4914535983d24d627d1c4451f4558d63e5861a869b16cc2e083d4865f0cbc1a6563387060d2ab18c5f70c2d587ea75961f068d58be27594bcac5b19fc24286a8ac57056408e562980aa0d7c01956278436080ab12c153025d523e0ff948ea80f1a7ca03427584da495c13a562380560302b10c1f904d5587e1c294eaa6b319f42f8856526b21a9ab0ec5fb06ae1f6c2b3561b805610d2b0cc6c1084e1fe2b0bc21d235a15729adc66526b558563d18458a9d71574a7581daac271f642b356118fba1faab07c7430eb158360ff95f905c20b640178151025d582e0ff869f05b20b8c35352658c1a4992b04c4f72629581e11781f9039d153e2ed86690a9d581627595ff29fa132426584332c070e74019560183fa073aaffc4310736131a8eac40f23a957f634786e4abf718340ff9264abf355cc8ce55f78d921d149fa55f5a3661d149f852f388564bca9bdd37b242d4a36209928cabe70b9434086a6a7c7180c9f155518a7a5542a1ec14128794f461c593d0a93b1634a4e4d2f8a7a34baaf2c6bf2bc9578e2e495e2a72f17549cb55e18baa5782248c3750921553e1b6954e8157082c0554003809a000aa45c143291529563278a54a67b19fc99e53cd8d1a4f32935c6bf24d5529691c94a4ab2b19ecaca547b871651eaa08c68d28214cce3379332a47701fc91d55e78c16579aae5c1432b9555360a1954ca9e70874a7955f18282045aa4ac213292952061c59480a8e708a4a39480789b6201aaf7c383095551561119454a90f0e24a4354638446518a1e6c0dd0799557e0a6955ea8c3088ca30557f845255fa633c38518cd55f610e957cabdb055c08e456986fe15a23ffc5fb0ffd514e1bd9452a8930e14a24544b8192512a201c0cf08050ff606d83fca85b0544a1653298d064ca251fc5d5147d297e2ea8a5e8f0f1a0c3c347e98d061fa212bc21904ad54e6070953885ab011c16a54f186f253c2af5c3832a291d3634b874cabd30dec19946bb8b6e1aea8fcc37923f1579e34b94ecabcb14f48d486d6abc7519c04f81689e5706547955397a72e537aaf0d37b29bd1e960a287a4abbf1a3c92555dd872e13b426555db8d3e15c2aecc38b095d575e32684ccabab0e1c25555d386f60d9aae8c23104ce4b42ae7c0e3264950c607b814528611d9e0a586fc801700ec3b386fd00160cfaae6c0e126a9572e150811aa3ef47dc0d655c98c26106aae3c025069557162ad94aeab871d2c39455c18d2611fa8e3c227238d56fe04f809d0b9d56f607782270c520a4aaddc03103bd54d61969534ab73038c20c55b78bd2173a248c491067d56d634c8dcaab670954ad8c0e110210ed61c783b4ab5f191432686b88fe711dc34987f308e956b62a385450cae192c23a95ab86f60d8a139c6c30c1e1b8c32585ce84d709cc2e1826aab5317dc12855a7899613342158502ab4b4e741ed43d787ae0f6c2f594f0ab47037c99255a1aa825014266559f885613e4263559d87ee5662acdc64705b5566605c8f4ca6b71a24242935aab2f1754a5055958cc24dfa8bdcf51230e0f848bd546582725192ac9c46f025d56460a882c50259563e62a9568a8cf043ca33558d810a0324054558b80760dcc8fe55898c26) (ReplayFast.packedGroup 6 0x4222a4dc5ff26fd4ffe2f9949b249d4c4e26a921b27fe1b643d9863726255ec640a8514af5f56fcb1e57ad832e048c8ae830f163d5eae013812eaf53041cbd3c09702d15e969968a32af470f8481457a18bc628cabcfc40d07bd5e76187955aa7bf2e749ef8b1eaacf0e24ab3579b9eb2065481a48eb87de23aabcccbcb07ee2deabcbc3f70baa144440a86ceaf2b0bdc34a86b8af27109cbc485a0af2319ec36a578f839a0a72bc6c2970ce61fe2af2c4ed1755534636d880710454c565c68499179a4c54a5b8bd10cf653445b392f317564e0c5e754d1a62a12645e68481171a52dca68531589322f345c685250a3212042778b67179613442eb8665179e1b3c40992452f162eac98a94d1a9a22f4298ac6990dc64c545bd85c1151a02e41f895e5266e3d32bc5d28916f5534633d8665179e5344b70578989ca136c5b392f317555e1e2ea8bceae8f1264ba357858bd22db2b8dc6650baa136cb8d8e20af071e141f55781826604b43499490aeff449c7cd844322355df685a90c908863e2208cc14501ee0462bbdc02b0052587abbcc427088d5dde2439372854b4f640e882a510315dd621492e48a9f153c71a9394aebb17a4bae577381ea1bfabb8c3910fc51d562a18754acc317acb3051e78d8a479abb7c6852e5d4f2e36293caa7cf19bc9f345678d06159ab70c66b2dc15a3e279968ea43b19bc90e5601853258029fbc5df27ed51ce1c59472853f199c14f576d80f2166a54dcaaf157a0d5c54d5719a62213d4b8c576b8bba5d4abb4c4f50b6616e4bb3d4b10c9a131ab93c4f509d606dcb939765ad66170494757198c0e4734188828b249a1a5cb8c83892b715d8e2e084c6aec30e1c20c575f881a0f6c1ef83952af15d76206862aaeb713d4b7f57278a665c9cba5c07f2e955d6605c8f56a6af10342779356aeaf17d46245353a6a64e52baad6b30b8213acacf5753867a0ed2ba8c81b0ef60ed27d5c43f1f555d3e03b8418a73f01ec9cf51c3871e470a1dac3ef07695d363e59748ae9701dc20d57498bea0fdc30a5353a6a64b52a5bc4f7296d48a62eb9228ae8f14d434c847706f65af2ba2c32d06915d0e2438c4eae830fdc30d573f87f2175c30d573d8be61852b9dc5ff2c715ce61c78c2eae6f4e242885437900a200c37891a3286d51560e19454ad131784b4457358b820f72af9c6672be54cc69989216ad935b24b97548184525202b99c4870a215cc62688536ae5302d413753a1881a5ca208cd3a102315cbe2ff9216ae5b05640c657258c025c92b95c07900ee0c02b94c5e924995c9e29895d50a655c962ff8a9aae4714f4a369260ae4313bcb8ac40d0a651f0e18487c2ad231a9430a84812d214eee13c93baadef02bc1cc83daa44717ac917922300655b960a68130a4470d0c1ea42b7a4460adc58d56dbadb65aca997d3b3265e1e7211ec22d04f208f29e5c54527955b7e99b8f57097e3d629d9c681090a4eca9b6c2e526d95b3e1cb84ed2b4d50560109414ad5f4bdc99d93b2856f0adc5de8665174e136cb5787b3103a4cb451742b7856e2ef23e1d4110f3e5b7a15bc7c3056e0c0c3328319062e5b3c5df8311177228bc5448ad104f20b9488856cf977257862f995e0ad3b04d4920969c8f870adc18b86810cca1f0c5cc8ad105ca5b3a152c75305491f0e3e18b632dc2204c8d196f12db22efa3e1c4ed072e0c0cacf8bbf0f86208c3788a2f23662b42b14d6290ae15ab62d996acad87175436756ad94a20f741c0841ea82b01a408e53e3860a14f49f14225844a47b29eec07705254f36a0a8818a6b30b949ac53cb88564f7299ec3f116ed1e3e1c9933c856f5b0c9118bbd16361af4b7b878f174e109c9e697152b6a0adc5cc93cb0f3a48c4b5653cdadee5b943c7d22316365ae45cc8425279a1e3c401962d05ca2b42b09d6130f415c7e1848b1aadef2efc9118b1b06125b0a932c22f24c95b0eb6196f6ae3b1824b8cc26b043a4cfab61d6c32d725c62b8dd31d10095c665df8bbd145e178c9118b1b0d0219945bb85ff26f55c5e1c48418a7c707a49f15715884e2ef43329271176e4b343d796acad875b94b7b95b52d855bde351847d2dee2e62b72c665177a2e9c5dc84db0baa5b943675639871e58e2b89c21d040d5c4633d924ea44b17cc91247558a8a164239cc5d304f24fdc39c823a855707449fb875505554936145924cae1f1804916570d8ff61ebc259570b8f0a18ac1f693aeae130b8cb83c1a706515c1617a81af06515a161c99684ae0713f43735701851609aa911d22317795bfe27694dcadfb1804aca56fb83f20b62b7cc65b2cbe0e6c2675437a86e1b3ab7bc48522b15bd61a18336ac0757fcb0184c6ade7059c1ce84ceade32ddcb77c5ff0da9488e911867b15a22ddc2ff86d510461bc48d98a2ea447488c5df45678bf2159a911c30f24455bb61cb959ea4472ef434d8dcb0fe22ee42ea8a2f15a22ddc54491b30bea09e491156eb8f96185a99ec35726795ba69229288adcf481cb4656e590264914b5756e38d360c3c6e54c0d981a30e41f88ca8adc31394985565f8532597ab6fc8250f855b76acf85c12d655b6e2e095e4adb313e4a5b56d78d321972b6ac48523295b4e263817b099d579621584f9099d422630786eb8d321baa7fdc5f92bc93c868448ffb032a3c82916d22d0fa55b467df91930886)) (q (ReplayFast.packedGroup 6 0x9342bc84570d2219a4752890909024dcc47785e9204a1f543ff88ff09f2240cbe088f8a04b176c33487c90de215349ca833909a2135c1ea839712051a462ed8ea5121224ac92e88230de24d8c47c424d921e248c2ed86bd0a763a94484805500a6013c48a85f507ee4094495958108ae1a442b8860d2e923d348bc910710ce1fb41f1824d0fbd56062ed955da4ba5d34413502580d601b485c85949d4b23d4752890309ea13cc49585ff11fe1a1449188390bc623e4335937e9d4b409475250b98c161a5cb40502591f2136c4914ea591ea147c28c90250a4201540298021003e013c24090b91e865eec0c78ef702d213cc47f812306ae230422b8ea52bb542e60ca90b907c242fa812c055009e014480f90251d530f847714ea5809e1834bac88669d2f178cbb2447380825572161c37d2b0211ca10dce971d523a94161821b04015fbe028805508fd52d634994b4afdb498422b57eb8d420a6432e57e988a640d2bf3c2b503dd4f0e07f93c2aed7137cbb5560f857e583c1295293842a4a4abf2c151280918ce36086330c725a12bf1d2450c724b92bf0c4dd26155f7e342937eac031564b0052ff89ea58123b4c76906b90fae1c9977525fe0faabeec1911e6d5f6ea0e8328ac9b593441357d986f60d92bebc31124e95f563429216a4271a2490956938d8a5a4c26757d383fa576a9c5c427271548a613c9228afa302bc1ee57cf8a8a150c2cb53e7adc238d49f357cd90365f2e93e93f6af9349c410157c78baa1b22be2c5dd0cd2137436747038a7617741c78702af8708a418052138bf6484a11ac2350fc559b61c984b6accf1b14b3347b58a7659b23a4cf2d200a065484f4009842209fc3a4872f0dfa00240e9433b86761532390cb712eea2e1225cc721097110ee33f83570bf610ea390c7b50e4206925e6c0b9179a4b9abc9c53b2f255d4e2ee921d09be5d4a9a9c67d09c24d4abded7bd07a95f062ed93dea99719f4a6557bf872e13a41ea551f8472547abdec18b07b11df62ee921d067a137c62487cf0efa0ed2bdad7b524395eee78685211e9d4a3e275928eaf730c3c93857b789b64e52bdace352dc15ece8c7852b219d4e169229384af5b5a9cbd2c41d2ddd5e869998c2eaf33122c15b57938bbe467ab4bc5db0cf649744138825104649f43dd86f12d2e4e52bc5cb6925e62e7abc4c5ff0c022a02bc3c7450db55d4ea599752aecb08b43ef51c3867a470ab73c36f080d59b619e85dd09be59b2995c40d26555a3e212968ead43209c9f8471b81ea04e438d568f8906111ab36c3ef238559663e987b12c9b49f490e5613ac261162b22c4eb2bcb06dc2994c8189063202ad4c685270555c634396c8a98f17cc36d540b845a09e4ad453df884e136ca6b538d89da13f29b7c3f726c620548de53618d1259125b3cb670fa54d16b3687b0a64720643dd881b0fb219f432f86470c7e1594b2686a6a62b0c446e54bd18baa4d8a5e7c6470c7e59625e6c7b10f0a4f925e0c04d0096159a5dbd6e726c52eae0f4830521f92e7630394b0971b19f42ea94d296f71754b3d94c70d9d2d9e97f93ae963f0e1ca7f4ad386122c8a546cbc726662db2519c68f05ee0c3c35c851927ad23ae1f7838f26dd115e5e78433971a10cc5db84e10cd64c8c22b8a8d060623ac5e88bab262a2e72475ca8d08ae2e342198bb709c24e3c4758309173a2f3458f82f724c61a4c40d881d24fa1bcc28984810d722b4c33a8bc127ee28ca546c457264610cc5db8b8d151a2d9c5d58bd124c6204c8d1924316f52d9e5c68433176e13848ae83e716ce2e749a295e4975756d4bcc4a8da64610cc5db8a8d17a22dec1fb8bcb0c0e4e345ce96b326c22eaa9c6c457171a10cc5db84e10cd64c56a0587bf0de25e92546cb8d08662edc931881323462a3222bd323171a10cc5db84e107ce2d9c98a850f0f3a208c9c6839709da464c8cb93df22ba2a345e8959f061e2e7458f84252f5a1a3422b4a8da7ea4fc458f830d15194f7e0c9819720d653bc819538d97562dec9b0cb8d084e10cc5db84e10cd65e84a6b5323971a10cc5db9263102649149918bab2d4e2dea991cb8d08662edc99193150f7e46f45ce882309c20f9c5b3839709da10acacf918d08922dec5e895cf24864d360cc8f56a62b10cc5db931517194c8e5c68433176e138428a87bf262b1bc493148eb89c219ac245867b271910ce2198bd111d62e745c68b7b25b2208c378942b1465491e2ea937e886723ac5ce83e716ce4c545d5975b09ea10ccbce8135248e2c7a98acb8d11d62e74212866b09b6201c4028b7b29ae17542ed8bcb1782160c7108bcc91d70f9c5b38b8d0cd64bccbc48bab084e23ac5e894b716f62f2cbc394d691d70f9c5b392f317562e34bc4866b27065e4c4038687179a208c58f93f1151a0bdc9d0830d179617cca21827726450f9e5c696e1102649141f3978b17550f9e475934d171a5b8440d87851026468c5bd84f308560e845c683e717a25bbc33c867b179a1264b478475240255c49b043e7871e13cc21594b72d665824bb28bcb0bde2a3498a83f101720f9cb50534d91d62e34b70881323462e745bd92d917a213d4988979d151a4d349ef508986fa0d92475cb8d2dc220743798bb721122e744758b7aa1132edc5c696e1103a1bcc40991a310361e142728b7b25764e645468bd10622) (ReplayFast.packedGroup 6 0x3fdc8108d5503fa011c9c98ee483fb07f4101856f0137026c0625495808e3b940258ff720423554a4a80bf005600a404c809b0ade59fc1b15495808e3b940258ff71aaa354cae880c0a89f096410c943781c20a4a91cd495289e55328b5c24704fd459627097969c771a2cb914deb861e60026a4d16b07c2459269fce250672545a68ac67b0cd650dc35341d383a6061c0e98d1502f2060466a8cf11ab534560e998591a0300f42a485472471074e66a8ceb01a6340468a8d4903a638ec6f58d891a7e37cc22981851c4a0ce42e285b507ba54946fa4e3bb03234526a4c64b0cae547423d4d159a9233aa680cceb01aa38f468a8ceb01a6032406383871c760574c298d01009e107cc2e94e3002e0302c2ec15d095d614e1928e3b99aa36a268acceb19aa34546a4852b0a3e368a6a4c0d51c79345667580d50c96195c68a847b308a38f268acceb01a6335468a8d4930a638ecc0c8df2b0a7389419c85c50b6a0f742948da89c77034c66a8e3b3032362271dce250a4614a472195251ca5352668a8ceb01aa335471283390b8a16d41ec8d9d1a9238a471b845330a6147471d58539c6e389471c9525875e10fc5f6551d86f6547268ac5450a8e0da266acd1519aa6064a924d158196511c68a58458a8a151cad558198712614a19fc00f067d335666a9447303160a606b81ac9c4b60a4712558fab1e1be237fcdd5308a5482338c0f70dfd0bae02882ea855719c415555c3835a570c13f585b809a0dc46ee4cd581ae034466a4dd5809a012c6ea4e0d828e3832c2cc6570cb205e408851ed845247b26ddc5bd0a8616d42a285911b7618aabb9c1392ee5614e2a1854530a51d9e1b88766b0a718a49745845858e6112c14c5430a8e55e2becc6130b29572e71d83e11c5d4f561be9828994f014402a847a990f321c6538c6b09a6326291cc04f27a91cd61c384ac8677115c5d0835716fd0bae07f922683af04f415a985305de1cd43b041d38a8a151cbec40fb8432096491c40f9810e034c05340118e4e1d7c392872d0e22050c01b82130542572c08a82f105d6001c00880fb01f21a0433286fd03a6075c3e285df0f8e0ceac2bc085014d615605f80270259614e10782b503d5606606580d71a015276c0c949d0b6a4934c28c21d300552761459849308e0c34a4e8328b0930bdcc224cf1b092063c0c88cf0b09f08e4a5c584d8c2e4884be358118c96150c2a286433021612e2a2854904320812c24cd37033633e2c23c5450a920874102583f9bbe60fc70f58418b7a171c1909840b08b15142a49456b08715142a383629b2b365468c4de79bce37ca6b1ce091ac5610618b826cb07f09146ff583d8e7a08fac1dc38b1b7560e611498029b77089cbe74ccf9b7e333c1d58dbab06f1bc494e58358b7a16d43155517aa2e34b2c19cccb1b1208e46c04d33848e360a67acd3319ea06546ad5831843a080aa4ed5310c96196416d82d9029e16f42a185b50a8a18ac1c480ed043a52742cb582f9bea371411c8ce49b67084c10a8db2a4eb0c3493a582d8c96190c35c582b842a035c14258298a8a151c2338364b04f178427186cca88b12fc28042578c9619642a2854905b6095ca2258258542522ac11c03904263772be8c5c50b6a5f42239c22308e660861c593d2b02715242a39812b03f17c42fa8c42b03b192c32c82db288a0c34c0c4de79a3a110c6f3581b9b9237fc11c8ceab033087491c58178a861514c0ac07b00f21652c09d4fd24b558562149614b0231ae41c592e8b01f0864194580d8c96150c2a286430b220874c05c6b90ed30e2c2ca43418ed20d02c04c30d0651601e9cf9805870e107a39cc22d0e71600e1c497ceb00313dc37357ff870e4a342575279870e49e2bfed0f7225608e475e57fb8baa48ca2b3d25d2456159abfcd07d1d2208e484857f7856e2eeabfad0cd2326143c8c657f3a24643c411c8eb483fb00c40fe836293170adc4c557f18a1a142c8c454db8cf6134c3329799270a536a9e6d3cd0d9d46eeb2f91baaf77164c3eb87feaf671a3ca58579188521682bb2c5e10cc2531498557598ffe115a5c6d18b1eaa0f848bf47e78cc22e32126c7e7049a013c02a88f529bb463c8c183e11eb11f9e027824d0fce242402883ed2f365eca3f3c7e71245240e21594dc8fcf141c126806900aa014403687e712065d64215847f0d2612babacc5072e9b01a403684a6a5f31a6421597ee8fcf23d426b8507049a12043f3851107ee245497c892b2466176c487857308ae1a0c9c188f8a5f301a403695df095d1f9e1c9805500a21efc3de923123464b943f391b7084623fc495869908fd093612688f49d4b497422b424d9246093433588f8849b3a9412690259212203627088f8849b12047528909101a0934812881d0de614441fb8583122940969968838901b3a94034806d095d0936491890f0cd21204406892b049a246c348c67b29825602126c0671d4a01b4126841f121e15e43488456901b243c2ed866900ce3a94036824d083e0fb402a804f2172115c406868f204a23fc1ab8f4701724c54433502589f223e49ef8902901b42e422b86691d4a2424034806d0902246c256867d09f21a94481880d09ae4be2126c90f0902248c334824d1236409440c88130f76468cac0892b2172115c33e86a4ab0317fcbc85025a53a243a126c90f1246)))) (q (q (q (ReplayFast.packedGroup 6 0x17843e387d10ede1f7439e8819047e0e9c9ec483d907a178442182a70082010c42988a90b06179c2b9889f132e21c4423855d132646cc33d860126f60c0c1839323119922a64218853107a0f9c41b890d0a7618042f086bf045a1b2440d889524fa1cec3f181d123620e961d2823e90a719b444f483d9086211c4298843107921fe8d193f2907b0a9c44a91b31026468c4cb883d10e1214e48980650bd223b2421c913108601942f488ed1086160c428d7b51219212e33593de9087212c421867b1231212e41186f12dc223b441186f1274e498cbfb84d12529210e15393f310c920f633d93f287cf2194153c3e7123e23dc488885110862144488868310a623dc48f884b09b624441538575107a21fa425c3e71095214642883e7123e0a9c48885e31152230c33c86850d0e1a0c46489c311ae26a44af89cc9193244434186870d0a19e448f88f709b64f64409924525ce232447b891f09b64b9c4288963054e0bdc1868959282e25b2461c8c312d2244c48f85e311ee19ac48885f326fd22a61f3891f11ee244445484db24662262461c91f11ee244449693c1118524d614b914c918724b4428891f11ee0a9c48893832b5219e4341893f1276230c49a894312bf0c3417b9416927f136c33585e126061f4a49bd24f0e8a5b0a496c3e71201214648f88f709c2141c1f3806f00ea25cc278892d083221448c6492d92e6247c1f388f712be4e6c496485190a2247c1f388f70cd60fbc49b97c1127d25ce428891f07ce23dc33583a1127e176c4b489d327be25ca4b4ca03054d214642883f711e52146488891f11ee2f44409806f00ea184c283841f23460f9c2f986db103a1bcc27086d30032005c28a81930a0205a483043e780de00f4021807513da184c72883e709da21421f3c837248e247c47b866b122227b4a1d96c31026468c1538e51120a2074379881b0f0a497447683e727ce4e642ba89689ca350ec15389111f2223dc35f803f007a01040218507036e13ac87a96d11ca23aec86680d1028206b4008914305ee55faa1dc91f21ae010c268803d07be23dc7c88441088a27b4309806f00ea107c8b8851f22ed505e24c8bcf0d714e5e2f98309272d4e86145830d06f127b648982a700de005c00d80730c120a2c03285bb018253d4137830d0af208124a3c33d09ca238249fc2a7127e27b44a392858cea27c249fc2a70b0601942f4893e9f233e4441b92479222247c15388f70cd6178c3648813234622540e8925d121a15d422b51db9f0e3ed42878fb89f23010401f8f90940717a403249f18082010c4c5c5eb0ab925262f9861691c34f6471a91b090af0124bb9483b8cda4dfa21cc66926190a9e47b8911123e215c153867b1292204c8d186d9060620643dd881b24fa238433096970a7620ec35f966b0d4a10e421f87fb052a582c94242a7923e20ec4888857054e50ac40991a32b0223224bac39709da54ea153c85711c2247c48886bf0cf620ec29d889523660b9414b82a691c324444a488132346497442b89111292204c8d1958111c225d42b9896c92eb215c48889491026468c8ed4949923e20ec2f192db10ad238648888572e2256044b9483b9076211a421d383109520ee488891f10ae198433d8843107622d62f992469077247c48888570cf64e0c330803d008620ec4258855072e17a49d083d907ba262cbcc83ed09a25cda421c911123e215c2f095950bfe210a42bc857123e178c45a88e112221a1c48f89970cd6505a45ac91f0bc6265c33589110d7e00f4021830d0d92206c409927d0f96468c92e8a03116a4fdc4f8857317a617cc92795fb0c2a18d411585bb0b9a0fb43ee83d912ea0e3c4a45437888645caa0bd49b12e94dbeac0874527694a165038853115e482e0e8854ea36b46bc8da9580a3b756044b4514d8a764a12880c5d50d9940860cd8fe89fbb40eca0b8fdc922324448eb8926a03b17549ef50178baa4dba488c911124d3e760a38f9c9fdf1a64a1d491191ee244448c49b789ea4c42488c9110fe201c403a82b72c1212ac0388019026200fc02188bf11fa1a0424281231ec2405c222902b09de13ac476891f2d5e2402488c07100ea141c25789b71fde01d400e844f06c2122c479831124e224447fbc35722f93fbe98488fc936f1fc4470807100de006400e807300ea0c448e692710d32476c5018365026226dc241897506ae440480e82b9229935561ab920a90a3107c1ef483d8bb6178c42843cda9ea49321bcc2f706510d66ac683e12cf9098619580630eee51641ac41fd809640847fb81fd04c217a42f583d284c307f481083790bce09846aa902700963fdc0fe83790bce07747f783cd1cf20eac41e82390c4a3ff26aac1fd0c460de60238ee520420de4813856f81c647c21bcc56f079a39e41bc81fd008e3b940258ff7043a154c2aa90191fde0eac41e8239286e3ff22b7c04b1fee40841e9c21d06fe15b42ca437986f20f3473c437986f2011c772804b1fee09647fe8239042e3fba1e6c0471dca07f402b805d00b651a41e6818b0302061c1e9902720623fa47b190190a1a1114a1e4379808e3b940258ff704b23ff4120800500b652e4a238e7884c340641bc974483fb011c772804b1fee40846aa8d5303fa098413395490b9d07f6a4a807900963fdc81081fd0ada081a0fec0471dca525403c807b0096) (ReplayFast.packedGroup 6 0x4f943c287a091875f2c41348bfa4ba4fd446e48afa0663d5c0ca90cc915b064477148a98d3a5a02449c89309ae134c4d04893931213844eb480d9256242447a889300aa22b41fb88a9072e569c466880d115e142445f83e1217922fe027824d1e1522be02788be901b242447a88ad112620341fb88a9072e569c46688af004a01b428681972486208c37888c30bd20d2c1ea48c3941a4e544f748af915e143446148cd82da5a642f489149187015402780511da60f847f048af80aa013c0288ea9203d22a6457890911ea230c02788a91ead22fe4548f0c915b22fc47a88af121222b4461c93309c2253a45fc8bf11ea22b44068893004a014403683972b4e230c47c844506960f7c80a816d032a42ba464d8371045230e44983972b4e01448148fb7032a05ac86148bf809e3d3238cc44501ea04e438c48af921222bc47a48bb841a4ce48b548b38c7e191423d48ad809e22b244dc1950a29221674690bf075642c2406c923101a226c44288230de246cc422488580aa4fd49f8925d12de232c8ce886e901b248c484880d1166224c442850311de10ac2f5969902f246e2459c909115f248c02784e307de22b67a488a980aa46341f09180914b0154028842b0d2611ea44fc05500a210acae048998332065c77248958a124302449c50100aa013c44994dd232e258426b897c9127140402a804f29ba2592442c055009e2e32438c2cd0cb921a60df923890cb11949d642c982a25504164812d026611c4a4847ad802e47ec3d64859802e472a42ad2cb0186030420f841901321824adb4837802e559a2cdc0352b1d0256110865d28c615642cd80950c0a5f4a37cc373007603640a386f8906b00d406486ee8faf01ec03c85988fa319fc2fa835707cf158c3eb83e487630b5c9f682da874b19ec3418c9686c319843358c5a854f19843368af485470344ab4421b806e00d473540758bea1f2cb294073871e17d41f24071af325fdc2418ba080df47dca94406587f24cf2021cf0320fe091c8434041802e089c041403fa12e3c0c1f09094807b005c0288c52803b00ac1cc96f72a1e0f7200dc03b07560dcc9ae4019832a397200bc871002e49c4032801b008601cc03a85950b3257f42d9968a802f0f9c039807110e20c3c00c83010436005c03782a7017e0e94479936d123100661538865007e23b400c806f00ea01941d8841f10e2010401e8043291a5acc48f83a50cda23cc48294cd1201006603a887104360c3c0388019025a0104153801b003a0d84af382a28763086c438830f00e2006409680410fa220dc1518075007e0194153807310d24a142ca42a380ea00741b18457002e01bc15380bf054625ec4de80b906ae048c77042a383d21a2c2fb83a5052e1af433688f311ee23f42129550843721c418788be80830194489403f91e601bc03a80650742106c153803d008201cc01f888507e20a4cbf98834807f21542f2822d07620e3c43883a500ca00fc1f88a0b0d7a46cc40d96692356280201fc06f00ca0a9c039829300ea0e8420d8017017e0e9401e803f113208e410d8e64807f1794116806f00ca0a9c03982930c060e3c03a83a108360e9401f80411bde3e5c86d8ded05461f7cb1c87ed1036186c3648a0a8763225405c83b090ab019442a889310b1225643883a500ca0fc41f78a0b13c219b427b84f5136a4c144e9421b854e00fc01e801b008239c474a8e9d05420924123821a876301bc03282a700e60a4c301838f00ea0e8420d8017017e0e9401f803d0082010c79d8e651e2e3b2444a8f2307d20ec411c82a30f024c7442c489980ca01bc03a83a10836005c15380bf008202e478b48938bae0e9433688930d91225601e80431e760ebc732489387e2175c30194c4911719b4b61485f833206847ec4853854241ba1d2c3a5115a019445982a710be01bc00b8075017e107cace8898874b222c153885f074a22ec0378017003601cc42980bf11321f446f58203115e02e444981e91e3d222e03283a5117601cc03a869710b71a3c2cc4853914a0a9c42f83a5117601bc00b801d00ea02fc44c87d106c24b5c45748378d1e01d400e87d106c601c400c8deb09ee1264a7047d1854e006c00e80752f721f44af34065874a01c4037807300ea2254429858300ca17a441b96e3142a216c4fe8951128e269241bc853112a20dc47b8073054e006c100857900ca17a402185830082227c44588e513ee281c4a681d103d20cf4869489f80ca17a42c1890d128e23b2429c3a510a65b8c493485390a622540388073060222fc44f891905ca24341d2807100ea179cb51892711ee18fc5ce84af2f32450244fc8bf052e2464333889f133a19b414b88f7113f1a0496282a7121a2194480857308ae109cb91485390a621c4b7188be90e30e94493485380e601c41568301112a24641728041252e20da1d1c6bd045a17f41d148518d360c3c3724847aed64824b53484383d2484a41ecd491e791f468d584f706c11cf61c9920f2d4d10ce1d69116874b247c41b82a710ca10cc39e83a50baa17cc13c984c8e7b197c335866913e2263a219c2a710ca23b486b830b074a23dcb708813234619ac2ea86c729f610cc48c857510a116c627183f923190e9e37886cc874b20f448943a38bc214ec0e883a723620e8c9ec881b0e760e943f143a387460ebcc1e85b0874f)) (q (ReplayFast.packedGroup 6 0x173a25bc30b150506ee1c884d5096d06e60dd81b91bd9245e20a841310b218a4194490b818a030c0148079040123ee1f88b6691e308546ee48158a2a205436648e98cfe48543dd92cd0ac6114435248e385ca1a0435448d58d1e372c938980a91a301fc9d448c79d2242d41d590c2917319b4982469f8d421a7c8cd48b7847254a2198c38506620d2a453c0f730490f1e1e3834691470354ab445a58b521694b86470daad60eac38648978a8619d432e488990da1b6436d87b32801220e0ac956e8b5b1a1c43687b30d7e134c21384b30b5216b490b8879af1a208a436c8290db617fc41494c710f221b45be48799052207426b93fc90db20a4921886d10521b5c2bc8c4090db20a4a04886d0db617fc623486d9052502440e84d710d921d656a8a3527ee2f0a436d2430db21b6c316859d0d9e311a430cbc515ae4fdc51b485d83620582049c093016510861c48420908309e4b18482f8d825dc23f2c02d03b50f4601a8039007600dc7c78e6d07a23e2a3cbc1b3035e37b23c9c5d5283e48923a9c68f0d711d46ba5852e8aa310549b5444d8d1e2e72225c66b08990aeea9987e885531ffc91592d8847b115c2a88917047a27d433a82a91426475c34789791112112c35c88b705c60bdc47183050575112e2fd84810932266c4dd842529550aa648b84570aa208f44fa82a91376112c240899b084a25e43a7c5f929551a2e09191d32391112e22b823d122e15444fa82a9137619d422586b90d2a238c2fc91c9104e1f6474b444b8bf21a0c17182f7116e238c14b830902464a1c8e442a98cea126434986b9116e0b8c17b88e3055220949e7897885530a5c01c80370ea60aa4339899a847b245c2a8882f1106242c22b85f10cea08f44bf89a30cd600ec01b874f0faa1f643c987510d1623a417b86950d72120424c844b084a2702345c66b0d7a14f434587970fca210421294b513811d3e3ff89c109321a4c35c82f711d21a2c3cb856310820d443a78e9b248a4a244ec4841807200dc17188b90cda0aa23cbc297117108f62c486750baa115c2f8803b1c4a475c4b3836710ba13d4430886d12ba2554335844d0f2e1cec11e884090c313d434791d70cea21d435c82f705c6218443c87ff12b21f5446a8751114d21e64688305114521d627a848111f60d5c4ac880f084a261a430c87512b221e242ec68f0d8619d42ea885d0076389401c8037020623ec47883571f1a156c7d44103820658aa42ed3d7061e0c0c34791d70d720b8c18e85310a6a1344980885d12e2231c15d889690bb00dc430885d0cda0a5c9e649718172228c1ab8f449147234445182bb852e0aea4b3c68f0d8626ca441c457007638944c186c323ae1a3c4b386750b12160c4b88883017226b44d9c49912c613dcb5e92b12f0126b64b88457006a0d9c4d9835712b2274427a8eb1288e3d124b3c96713d652dc5ce89ad12b2271a4c1c9fb0b06283a46fc55b20f920be41788f0916313bc29948a7807200dc17188b1114d20be2a8882f121518f635e84270c7a4a22417c4570bf21a0c48b882f06ae4b6441387d90ac522c63368e94905f20bc4588583136522c641789830cd6497444ec8230de25f1a417c6830932227441588a5270620ba44ec4990d26160c33a86b905c60bdc45885890bf227c492e88df0cd619b444e48df8baa209c41187cb0de2185436783ed2e6122c601c803711be22c4336829705521d3c8d193ce9d371a4cb324e978ffe25e22a8c55112393a5614b82a89ce30bfc17e89f1141614da226c4db089938d6a5991b0889b109c22645518bb64a7471a85509cd74ed492f92ba877300d401d83b88aa300e401d86690aa108f601a803904793846069820d1c2203e2175c68906ae17ec1c9842923ca0f9200bc01705d5397600b92789ca3005cc094def802e5ffa6f6c01729c537ae00b92fe9bc3005c8dd4d49802e58a262dc0172445314e00b965e96f7005cb014af5802e5be250ac0172ce111b600b846c941b005cb024a0b802e4752503c0172519280e00b94fc9403005c8e349fd802e528a4fbc017263127c600b934a93df005c8d049ed802e4aca17cc01705f1278600b8de081d7005c0754809802e20224e9c01724e5273600b922e9393005c9134801802e20024e1c01723c100ce00b80328107005c0414433938610cc89083ab223110ce1d7843293873a7c74e83a91d3526f64eb89bf12fa2564504426186da098204fc09f073d1d5eaf98757100526d636196d6866b195c32686530c8a0cd24d4c43108560da24d2d7872f8d26763f897c8932f005c1c3926c93274bac0d081991fd5263e28394da92f717ecb0a49738d824e2a037c0d100dd1d9e026876683af083c0eb496d8d7a3a5a331c66f2f8110ee331843a92d313dcba342a58cda0a92155c5df055501ce1f8807292c71a646f5495f8a925faa4acc5fb26c125463308b7a803704e400d494d89f23fba4a1c699300124ee14d93ee83fb01240fe492d89f24be20fbc30d050e07dc13549278fe25c6248fc5e92ebd24662e096ac92271a7cb064911889e51c2486c6bd2d11241635f973a92031b04b4247578cce1d5a47ec5c52bc523de01d954e91e713849c748ed8bae59ba08ac0170716089c4e4401b81ea0452007c3ab00161c1c0548005001e006a472c2c7269d235e867915f03323d62466c42908b2) (ReplayFast.packedGroup 6 0x60141ec520982be0c027bcc2d104093d7e7af8f7886fb0df41b34caf8a7614f465752078be6607a8f0d55923c147ee06091f780520264a8551e58c1e4cfa84bc1c72aae225a83bc8db07ee232a7c0c69b05b13dde15091389e3b3c747c048539eee214c843505587225ce2829c5d5298a565a78ed097054241da386d4910e1a4832338c1410ce10bae22b8ba317020bac5d84e8b809a012c0238f1c9cdf00dc01d80351cdd3a0e7418e8a9dc301347705013831e414a804c36f06e6404a7bcd1e51eba04f47bc4fcda0aa3f340c99008a0ab065c0c79054a10713e40b44e8381ae3a0a745ce8301b6034c7454e6d806e00e401a8e6ca0ff00acb1f41cb83960b2c14e4bf7aa4621c65fb88708edb1db41194fdd8d360ec27e7c215041a41fa4e4c11113911f362a387cc9daf012476b4ef19de206547e54fc3807603648414ee980923f3a1fec0d707f907360e6865c90e33f744388ee903423f0a877d0ef07f945ae0c7819720b13ff606b95c29ebf05047af4f259e4a3ff2838c211042a41c2877c0db22d5424e0238085006a1bf441a870704f2029a0f0d5bf0065071e0e381e10a921972841c3731bb9420610982a10e2d3fd650781689f5303d41d78fa8906b20d4387944a9f9f01340258ff49daf012c0238ed68033063c00c4ed380923b4a7cec2a11fad3da67b4904c97cf184c5f38bba9ed342440c78ffe9d8b3ddc7b481911d893df696e8ec193263ce4856819520213afe75f8ec09da7011c7694f759f8a3e7277fcfcf032e415a740c0290edb00b40b4433fa39a473a08dce6504363bfc08d8f5d1f023de47be8f75027a0ad41b9820f2a89046e8f2811b0e2a1db419f90831fc6425c10790ee8edb3f7c849908101ea0ad4107948a867f1db438483732b160cfc74051e58286050409c8fdaa3c355540b4508b9c0637fc32e4b67809e2d9a19fc3ab067e55aa768d55501653afe7688191031e3afa768cf5d03363b0a5fbc87117ee06640cb8ed09d3b06cc20f4e839d06034406c8e9c9d073a0c06a908a9cc3398478080c91d05399673291e101aa033c72f51e19d1603247844e6581a203640658e64a3bb411c788819b1fd53c960ca8f24a3ab3d340ca90289ebf051c09d8f5ea007400c46b51d3809e03740415117a746548a791d15d0a1a454a201d1171f110ff620183fd1e45398606880cb1cc106c60d881b50105472e2869122a38f1754330984ca3773c9c84881951ffd46c626b8814a29b16dc2e483da9edb4a7433494329ecf21a48424ec99f023db40c88ec89eb7418c8a690c2828b05040a2471782861c5c1784ec19d823d9c0ca8f5aa34308c4968826ea2d7033478450ef856a43ba8a6c18f20513bce77981951f9902ae11c80aaa28308e40564ee1808e3b82890c0cd01a6397a092c0f50249446606b91189ec706547b14e79832a39e20a2c14502723f927b0c13b02923d8288cc0cd1e21445e7b281951d9d04c60838130a20b184c20f46f98e221be2877c1432912046a870d7bd09e1436e01d935ca1af0574ab750d386e6561a85fc6c30d8a13fa81dc70d02593f26168812c9f1f300c72a4eff8096011c77f4eef9dde443c10890e09ddf084c10a90dc9d0b43ec10691109d033a041078e849dcb0b7c0594edd828e608a602c4250d171a14345498f884e263a53dc30b061229ea5f3cbd307f20fdc5f347578a7a1d5a5fbcfc920760654777487190e2067c0c9819d1da521c67ee8191031e3b72386c45f10e1004e0098f8f031e3b92131c2632725004e8228f8f1e1d00368ee8443001a004c3864be597ca2fdc60596a718093fce10682151fe53aeeb20865c9d5f42fc8698ebb07523aba869c3ab075a45d285fd16d1d6a0ebc8c650bd9d9e0f847d850b18426085486f50afa066111480d400f86e6003a7b8cecf1ee2066c7b247ab890e1eacbba50378af2115a15fc1e906ae0afa3f1c5e3045a1af41c98603206e1f8c3d8881b25ca18c499650378c7218bca6b502783d22542810c5fb29553fbe2c4858b0105115621484552ee93f8633692be82b7056c07688368eb3136cb469207281d16be2e685c309ea5d9a15fc0b90c060afcb0787590b5e5e0a72ec04f1cb907160e281da9f8b05140a4814b1ef1319e01b945c8ab7156cadd8c669f5304e4a124f9781de18a41c4841a9f2305742534f8f832240827c6c07d27b93e2e3a193ba9dd73bac81b81951f893cee016802704653c5e0e685ce9def109434693c6941f00a45074ea98396081274bc11f2086063c0ca8ef69d2b42bc1d78e8a9cff143c8314e3ba0a641541d58e7e9c6b143c7db4b6781c2020a5a3d09f2282143c89e40df81be03841944a99ab7a4a2a509c05100a60b5a0e6c1cd0466283e013829c93f71ef428949f586065c1a4f8c393241d27ae029821d0105276614b8e3a930f25fcb0f8347130d071e0e381e093a35dac19e8e34938f17dc2fa85f1153127063378673160d1d963b2918e937701ec0408292936701949fd8bb880cb01945b183f716b50fae1ab83ea837f441489d90ef037e409a4d6c3f917ad0c1e5df8a89060e2c6a4d1c30506162c9a4cdca95061229e24c3c1c70ab9260e123933492ff00bc018829c92f3020403e84a692e317fc90b976f0dae1a1c5a3496796220a5c563495d959e0a5c58c4955964e0a5c56d41bf837e075a26ac2632596))) (q (q (ReplayFast.packedGroup 6 0x5ec9754e61a242398252ac68f0d86054c097802f0216042452a4e898b8216cc744876b21ae484a744c5270a5629424c3c11b27ae0c64744817b130d3a2608d8987180e4c8499b8ebb1d123ace80a90ca9d13261c08d932127ae4cdc75d91ab06fa301c18b92232c8e3cac7af8e6f0c263a2428384a10a66106c0638fa9035a1c9462a8ee12376406c10a8ddd1d660db41d7958d1e8d3ea67478f87216642ec7d48fe89d67406c1b68eb29f4305040a38fa0930f1ac44c3516d9d5e44f47db918d22f245b40a19424930f046c9eb83191d7606349c78525023646ac25184a1263e16f42d993d726421a3c3618613061e524c4c3935d27154e3e75d811b0ed64c841c584a702a64e2e06192ea9d7706dc75d4013802641b29aec0f1302a0314014968aa0a33d7c9ae8f0920a2417410a8fc29d13184c20b936a84330eb41d48e88823708640ba811aa41307142e74d0b87be17ac2ab96992f5d046e10c8d0b09ea3a0483f95610c26046ca77920927161b7c3708311061e53b4915538b8a423b02904d325266e01e43f883112412037a8eac3191d81342e23e811b843205e408d4a55912e58ca08dca550432148408d94ef062e57f43078d0a82372954290821929de046c30786e11a174cdc760411b823619d43218a550a32147c27a82190d86184c83f963307be027c8eb85ed2b7e1db42e7455584ca4cda08dc68f14aa148410c94ef1ebe128c25085190a3e13d428386c30c2641fcab081dd1cda15542a18e252bd654840e99817301a608499282091c52433468c8d0b088a046a714ce251bba3f0c1b68e288aab2954afe82190d1e13d4361946723aa525c1878ff483bb088c8f098172f5e15540ee982094ab2954309937b8ed660128f5c0cb01a239a289cc2b52045406e79f81952035295610c81790432295425f84fc94ab1b0c309838b094e541410c868f0d62519c7c8913923aa525c18786e123ae25e47fa84c526f65a641eb8a5523d54dee10c838b1f22475c3b5935529de4dae0328292a3ab130cb0d5139a3ae1adc7c68328a1db04347fa5081a272420487650159eae26760ca90328ee70db480a42bf860a0afa149d1d52185086614987730a42147c28c8219133a1b7c9b5955f02b212ac1c18ff307bd4dae361928b1f031ac40814edfa13e3fac15a9084933b1dcc10c81590a32147c2908293133a3b7ca2395ef07bd3b7eaaf8870933b146428f95fd030e294210cd36b0ee61484a238219061e3b7a10cd36b052602c43b985190a42511c28f937b0642267443882192a8e4eb40848f80a6f71dcc93885210c2651cc194499d933a21c28f2d2710fe247924ced54702a64eb4aac869b070626729b5c7730a3214840c647738c261dacc028772933b0d34372477388fa475c4bc936b2a461dcc4ce92ea8ee725e4ba68772a6db0e5c27e536b85264d8427e53698272050c802536189da46e41ef969908620e0c9ce535da16a3a4484890471f9e434a968d2d1031e408a67ac31b031927be32186590cae27ba678ccf119e934ce6998cf8a243035c890534b8276051c80250ef8b665cd21fec3fd21dd4cf615c82b5225d4ce68088ff905624012991c2f7061e3f724cec68f2a8e4eb4016810905ee0c3c4ce425b9e9a418c0cd902881cf096c8e7404181ce010284bd303208e3fac0ce90ac8527425c0ac82932ae94c6606292ea9fbb1fc47ee5303a606416c0cb8fd4a607064c9b45097a12e1464149847c933b267416c51df8d8649c434b91df0ae20994a5281caa12f184c149847d0a42425c34b922aa12f48bc309818d245649c48e6830f212e02ca97fd44703194b360c88f389dbf4eb4975429385264b342908edea5f32fbc5ef8bed12b22fd276fd55f02b21a3c08e80271dbd4b361498f0782b23bc61c584a69dbf4bac8e680c49d8b3c1c7788191031e3b7a6b7d1291f36111488d4d0b8d6e52bc84f8f89054241f2149c2930a321484685818d28d258ec0139625063221c2685c2930946146428f85210d1e1b0c0c694472472551c9d69541005e042444b95611d8a52646858d9d032235ba762c5210a0e1b0c96686e105a23a2c97c8ec5259e52641068e251a5a05047e14ec5a5f23a2c3098ec502825264c108e2504123f0a97ccda929314b3636195fd0b7a526291cc18d1fe7511c9754379a4720632149c76b12f21a3c309829325f206143b5868f239a030c97593ad061e0de2784ce6f031e3fcc73d90d320353bce78492cd1de50a4e8e68292a5f33aec30984170ed601940c680b3004e58947ad4ebb87163e424c3d4ad130e3aea84bc02b00525584af34f77a1da3ddc7d947e5a12e088c3f252eba3ba4b5e96692d19df606547ea52cd8322063c7734eeb9dd64b340c8818f1db14b36780819b1fb14ace0708040a08701947ad4f099fc63c240cd903e9fa30c6c3724e978ae26052456cfd11d2e22b482152978cd24dca2c0c58101053f9e834818f20613c367f381a11e194a568528fe3033a40fa946c0371bb9024604880b2879f57ac1e7528babd649ca943c3df00560e64ad25285897e13c293cc299039250fa80fc049203d49ce2da85c507a949b62da85c507b9272632c86571391491e07f96e4a473511c4384ee180923b82913c081244d48be03d8077095548ae1c58599244f01f42554fd19d2e3f42911d5ff20fd04c60a98130a427) (ReplayFast.packedGroup 6 0x4c0c7c082630a021b0c37083ce8e1b0c5419444698e1a1b9a198c46508d239641984261809a098255bd07123b92976b798af48cab09e451d40f58caa3c5a055c61301ea02aca868e25067249cc3e6cf651ca502ae07a80ab0f9925fe712833928f249b420b47cd8c261d5207ac0f5071661743e6817912fe03d4aec81531f0125fe3e6817908ca3fca3f2d32508b91f3630980f5300e0e2c9cf95d92caa01f40ac81530b32063434e87cd264a4daa3e6d14d14a2342a2afd37923dd06f60de8daa88bb5e6c86743f5a1ee0a847e043d78c26601a198cf6d11ad0cbe21591b881eb1274349849f015603d435886b706520cbc0288465030205f40b781b323ea020c10482230662300c72a9781055a1172198c9eb0d6e2944a42833104da0ab422e861522550cbe07a86b7065202ac24f849d030205f40b781b3156e0cbc8ae9033033a41aa197c49d0d26127c19886b7180610acb5c84c92b4e20347f78461065e019490c43318d6229441ef914d0dca2034041858b06621f34b1941bfa2ba40cc0d08f5681eb02ac349849d0d460c5c18d86b10abe1b1421596dd2cce29340818f8f02f205940e583d703960c6c05586b1062e1a4c9b5933704820c343f287cd2c8e1a8c07a846100ca06fa07ac06520523edc07a916c87af3a0c7af86c50606184c1cb8a5107be0f5c68595c50ae23ba4b1993d31cda60544bf8209264a0ab4186874923760a4c8ff83fb07ea0dbc52e931718693e3e8dc965125d5157e358831b01561a4c24e8f8f02f2157c6018e55149a519cbd388ae9f1f127434980ab06361ac47c7903b08ca3964526503b863648e27c7c1870206157c7c74ff5a88e03040c680272c553efe62982da8e1b1a64361870c9eeb41840c991509edb524481d4f659ca2300a007c0d5001d26962f989a4803b02bc00e435986de0d624bdc6c112f53d860a08f749e4b034c8a04f218d825a52780c5db1ed921062ec88409db31754ba44e9b8d125872727c20b2899049609c81249bf705047b0455b8446156a1e3c381078d35261ca96f4990f126474d47ad94261eb2236c02d08d922ee02588ba801300e40044119806e04621f3c5fb07cd166e068859a86b303541ac4c0f8be25d9250ac6c514292a9634e8d48953f30ec1f88c0e8abf453494381032c7a0632055c49d0c2602ac20b9479227111768a18fbf20d6229c87a41f19eae43340c8906a837b386c0c98d78815b1a0c9c140ab893a184c20b907128f2107ca3a8e9d08ba1b1421596ed12060e5c8dc817502ce0594358846508c247bc9bc80ab062e3b02055c6a30652072c7af80671cc20e8430991bb0e9208540eb80ab055a378417796f50eb61d74c0a873318aa157c0f88279048e02b473440ab862a0a7412081bd0155075e54f90848157075c73d8f651dce3fc404282a101552a7e7fc81951e3d217e790885f1db2065c78048fd8616266a22ec613082e3a7424e947920e21a4c24f845d0d86475c47e923f0dce43bc1878aa5210e040c54f88ae954b5e049068675005e58ca54fc18d0c2a54fc79247198e32063247ec465115e11948eb861523751c668f794671fe91176309841720e21274a3c8e9d0a02117432085bf0b96194c90987191bf6185413788fd062e09c247ec693093a0ca418688fd031a480423f9081226123f683f953f15491c662808e4e8c2b291c13c8a9e88bb140430990711d3a117418b88d688bb140430990711d3a11740ba9201002511763098e9d20e21274a3c83290d2606343588a4d28ce23f40b4809d115e184c74e8329149a0c0c2809071148e487c2ec830d141e525c22e8613082e0e841f68719078a0cc42e785750bde321c30a87ed0fd648c48d186d7177e2e0c5d996a71729487e2808a47153e09e47925219a0c63edc07b916c93fb27f401194ea9563127c028978108be3782552d57b08fd2a867e081412256460c8bb80d711ed2a7e5588aa1154a135c54f49039206105a887c61328f13d0e02680471e85437688782a121b9407e026901ea42716dc2e483dca27357ac9365131ac6653c4216847ea243224c4c689e509b6271274ec3871d39445e31f96bea0df3f0483791449aaf1984be34d179b56355c0ca8d16a10f1a4c32291a508fd42062ba966106c541c607198049f3b3e747ae4fd79cea08e47eb4ab19562134c2708ab295632ac426d8ab4a0df0a8487b4ab793d60b5a52eca5d04f22ada80dd07120de084c8434885a432487c4a4421984322212751cea3075a0ebc8984e958b6616ec136421984323a52772c5d52b2907360e68ee49f3f05047cf50158ba617645184fe7a1023eca7d4cfe721953e0697690ce930f038c9aa411b930e184c08d91ab245527361ee85cd039e27324c3c11b263e16f44c386c30d1e3e024c3c987275a046cbce49878236261c7d44719a19e406c8cb9183206a1c647e049878236261c3479117202a435e0bc92eaa02b046c8d590150c2606dca3d501582360c6c9eb4fa9a3563ea24c3c11b2356261c7d4c61324553d8e7b18ece9d1313544084a55a272440a4c3c11b0c264c7c4c38e892642295499b80c3202a063252ac11b130e184c98f8e891f5217042d98a5507864dec0c684a32446590c2c5824d14152956309811b263e261c7448fa914aa3cac528501589de1daa7d4c5c10b6643bc1ec852526f53c96792908e9e57)) (q (ReplayFast.packedGroup 6 0x37c8eb80f508b6181c2c196b30af21846308825d07472d745658a291716115c1d18a8284bb097438ccb61145a2ea44a38ace84bb24fc512825d16b518463088b9288b702ac130c261053b5b740bd96da84c3300c5ea8bad171e28fc33586cf102649143e98be481eb037c361849f0d26127407a860724965b8c2f4845b0c56163ca4b84111bda5564011829c81eb02ac5c780df2d7603d405581cd14b230dc12e8c88839b138451a8ad527b2204c5be96e9175903d606f80ab23ae1b0c24f8693093a1ac40818bd50c0e492c6e596e30bd20984b59845b23de0c6c2088a0f01ea07341de87188b93176c51841cb86162a3a06fc49f093a072c06f858304c2213c2e4877d0f6a2ef23bec6b706520c0c24e849f04c215e42c1877d11122d745658fe108ad22262c18579093a127c13086b706520c0c3be92631026468c36b84568efb2e4c5b68bc72ea62e022e4cb950b921df4655484f830a20343cb477d98321df465942618b0617a4315924d0b825ef42ae834b036602c4015826081bf02ac06f8bb90ca702ac5c780ab17aa1204931881d0de613845b491af16f9037e0e580df03bb02ac5dc40df81562e3c0ee80ab0ca6498c33584e11026207437991a3093a120406f891516fa216492189f50a25037e8d181b3016203c451a8b7d0bc617fc921937f06061a1c06f82f71641194e0558bd483bb02ac5eb41cb8396105c0ee83ed0b06194c3dacb8916c62b4451789471769194e240865316e22d7494b8b8a8ca7120493184e126e107760e5976103ba072c20b807901d2160c0f18a39177a2e4cb5286bf17022db456c8bc70bfe074419e87b521b208dc7494611951a2ec20eec1cb082e160c0ee85ed972a17265b78adb1476251c5e441dd961e32ac5358c751832160c62489d11965072e24f81cb082207722aec5832b8e37b222fc9dd12ca26344e2884f0bbe212a12ec5e3109507761268dec8397127c349849d0d62117c0e582232b8a52bc9bc81db0bd615d4b338023005a27f4041962b0b9217041df95e901da07740c641cb9d3a117c35b80ab06520c0c0e5825d0aea2f2c5eb86d710461bc45ea8b8f24c62ee212ec33917aa3c045e141cb8d62262c18186b10d261274055825d0856240c23086c50892599ca3c841f28ce072c8778e9684bb2f545dc825d09c2135c62c445f8d6e1ac41d0849f0d26127405584d107920ef41e1817b0312062c0c284ed1cde0ca4181825d0b1615d4b30855d29d639749bc8217038a00a473083631d1617b4308845f0b9e362c68d8cfb1b36365c6c88d851f9e050c1b689828bdb085c358826f0b7e2ac4280801288bf2f2c30885cf17ae194c7d09317211635f46768e2706da117c2cd425d97722f5c5ea8a5f0d9a204c8d18889175902ae055825d0c260c84c08875488e74b2412a4395872a0f6a1e7c04f25650f061e08a9f07ee2faa1cac3952cb509761e780ab06320c94190861308e6037ca9c944f24ae4c9c8e792c904ba257c362842b10d2173c232846308c217b416b8a0f112e4f424afc4f11fe921a621596d2879f02ac239886907160f3a46fc19322bd21a634c833e879f11cc055804f064a0f3c99391cf288e27dc0a993610a023e023d6d197231e1434867455f90e217042d996c488e711cc232855e8def175437b45958d321b9a2afc0ab08ff0c948ea447381560c6419288d6879f184c58f80aa817b192c32b86590c865a4c1e784f0815702ac0bd80bc879f192c2e286570b6a11fcc2297bc817b184c05580bd0a8a54141c5981713d6150c2de847328e606240c58e131bbe37246bd8d2d303621a205ec0ab030a02f21e0c3f9153d0bee17d824504923c7a10dc21b078206740cf8ee687833bec0d08fd484373ce4808819b20b502f6055817b0156062c05e838b2bb2054c9cf859504360d1c01580c125d5086e1c580ab017a549c30985952caa157caec815f0652054c9cf83a104364bac1e08ca504c6030c13483ce8b2b157c05e95d902be0ca430981532caa4e7c055859509e210ac97592c901865b4c132826908c24f422cac5eb07b24b24975455f817a0f5a22fc2151d0902f6055817b0d62157c055846508be02f424f84f100a21a4c362966714ba5e022afc0bd0c26105c05e904286631dc41ae40bd817a1ac424f855f1cba0cc405e855f015605ec24f8e5d0c264b5c55b455f817a11a6309947484c3031407840bd8d621adc05e84651cb2127c3498468817b02ac13084ed02f602f430992eb07163e04230845b0b2a1ac4280860b23bd098613084650d261ac435b849f1cb211a67b6832884c302ac0bd92eb043a088c055818b1d0605ec0c480bd0d6e127c7ad8f8108c209847c4909f208e41f4bfc8f6684c3134411183d1043a082403c838b04c2588cabc42619dd23da47af8f0920a2417c82e83f704c10e666d28d790322344a05ec58b0d62127c05e8e5d0662127c358858b015602f42f583c30aba397468b855f08b902f605584ed02f6062c0c485eb0aea162c35886b7093e1a4c1c586130732014422f846508ce020c6a480f108d2396422f849f0d263db4bc08ab112be02f404c86110f5911a6232846887330e8435b821b07324baa10dcf5f0436430c8488f89213e3a448238feb11460854024870721a61c4c85a954d11bd0e662f58af507b20e6406293031f020c442804af58782) (q (ReplayFast.packedGroup 6 0x349c6ba8e091c813a5e1b6837122dd051601b80391ee504fe0a28e97027e3d72673cce70ada1f5a7e2c23903a93d867b08fc51f99337e0a48cde9f9b42647c1c143028e3e0a2c0c37106ea458224fc37707fe49fc7e6449d893e1274041457f8afe16027e7c22303b53f361bb84929177033445d4fc7a95e088c2f59208847f07442ef823e9aab1a246aa49fba70a27ea7dfc3f72e65308e2418c229f670d5c81b48e38cce238a49bc67b0cc224da71fc36f1c7d31be6378aa7954e293a7d1c67b245920be29e85fd105d3e56018836496ab1a243468b549f1f1a3449a4f6d845a0e4c3608f6d0c6e18e48d4972e9edb0e4c36092e52d921ec431a919e9ecf179c3154f4f8bc6467a586c661161a19b465b4f178c023c5a421c68906ae5dd422a87b1090a1f64548884316453cde1c9839116b53cd629d91c29e2f1a149984f0d96b231f465a4f0b8cc21a92784c67b0d0a2e82774d19d1dd2501a780d5810e8a1b2a77fc67b283123a61ab931a855f59dc15788e89df34d6422b4c0f981e115a77ac64f0d713bb61c9920f2ee93ba608f942092e7209441193db12e50b86b1382e080eb175c03a4ee386ae0f9a3fdd29d0d92178c518445188a21fea74fc42528d9366e1cb953a9aef17340e74835808e20d2632cc651b3642aa6a9cd77031e354a614cc1b091630a274eca131f7d3a5e6fd81451f053a4e107821521f136ae8f580c91e21339e1bf954b13d5320684d8f85054241e2638cc7109163202638d74318e1308e611848718352ac65f684df09c6313c2438ab097db36ac5f6476d80fe339a04ec09d0ed93a365c8848717092ffe7e6929497db2fb42458bfe9b23364482090a7033a3f9273fce7f208d39e6748850f1d691d963b290ce9b17161c2c280828c4f362c31390a691bf237c86746279b1641040cf8f0a8c434b2c31386212b6531966cd8c649ccf15e4c184e2fa2a614248ae4e278d2a1ae432382dc870b0e144f54b1f963e455216fc01f004608cc16f48cf919e048c4c24dc79b8e064cbee4dc7a0b2066477c4d9b9b36371a6fcc28b2b99371e8b58fd28d5f1acc357865c9b57121c2418bf89b4b411c788819f2159366e0c9818f201d365ea7384169b23402c77f4d8b9b16415c0c88f329b17064c0cc8ef49b0b457c0cb90349afb3a3c73c8e669af33cdc8078195215534a612c82d68abf157c78696a89a3719b49cb4d178d7219d4a564a9986162a62604c5db18112a7e1718a9e9a2756bc17f811c9a175c7c5df4cfb9f46451a676c4451f75339e03b841e99bf04fc0a58fda994b051c09d900098cb41140ce8fe8982f305c5eb4c35872e105a619c07b2ed9305e1848b20981719b43358af887631a541d84be583fe0b5a0e5c1cb17ad2d9e8c291691fce110c7d94aa784f22a9a58fcf4f0332431257ac13d1fc92a8e551848b09062ab2551caa3090e2a72578c66b0cd219b457845c98bc6172255bc30916492ac660b84df18e12a8617a82f301052a7e333881e953319849f04a8d86162a4a40fc67b103e1a9a50ece531c8e142c6d4450d8a1a287252fc4df091646d2210d8150841297637896e0912b2254bfa49dd93ba465a50eca1d21952966208840b010528fe03f974e943b462c287919093fb140c26449f5a2b2142c8564895afe2432428490c28a1b143444a90c68a1b142c286918693c703a404949dda19e142c8ca49d18f6621b22aec58d0ab926365c083ef16d9262e78781a11fd1260e2dc85c10c5525fe18792711fba603c16b495f9d9e091c7ca493d8c0a546a481c2a10472287246ace25075e0ea466f485581c62152329d0312d0e41a20f0ce8120fe041c0f046119f8e3bb40ca90388abf157c0cb81951e69157e80681991dc5116e1b7837322c507ee0fd908d01a63a320fdc0d701a23a7a0f9c26b0c1207ec0f9933e867f0e1cadc42618cf6199c9fa82e52779071e333866515ed037e4c689dd067a24f205ec26101be1adc2c7949d0b7a171c2da849f093a02f40ee895f0c563974137869301be1274a8a85c50cb221a423282dd062a0ca454c8181030a54f205ec26101be190c35b858f0a86127c24e80bd11aa577c9848319063611942da85bd0c563974a8a85430a8a120430887b523c233c205ec50101be09844c186570d26150c3288643038e02f2130c26101be38942a180ab067e31944f18ca1067a302c2768e50867f098406f85c5093a21a427c833f12fe2034728433f84c213b4329426181be0984190981084c3127406f95150b8a16d4055833f04c25ef4c0b9804867f037c32b86930a86194432181c70a0202f624e80df2a2a389432b86932fde37e46e38211017a393460183a124da5f440c38179030227246948da327aa111455040bd81be1274a8a80ab031206140bd818b017a4f54712803b1bf2371c6948e2f1b46339c1088141009a0db4a8f41dd89f2577a06fc49d093e037c0ee824d13a507760ee89030d260cfc6e5831901bd0cfe48180df0d261274192831908b60cfc372859529fe11942af49039206037c4c1c49d093e257e192831913a601440278ec09207037c24f849d01560c9418c895f12062e3a4afc28713ee2d9c0288ec0920702ac5ea8bd724c6204c8d193f1151d22262f084e307de2052427cbe1067a30ca3dac5e9082202c4a46862a8efb134ca6a40f5884e4b8cb5340df8902) (ReplayFast.packedGroup 6 0xe1c00880bd2e9a129c0a9833f1c4a0ce493681792fa2272219fc00d017a0044074974d1eca03a472940db8022003405e85bd0b6a0e2c3159505094d0046006801102ea141c2a28547017a4224712803b0d6e54646c7818703a6480469b9521303a611c06d8d891b32356c66598331b060db470840dbaa42389401d8ddd06da351c0c78d6c802316f400680db0a3e4c7c07485c50cae131c96184a10a0e02f42e386b72a32004419f858f101254c4963870c867f54646c785070a8a151c8448e25067216f42e285c70a8616d42a4950d302e60346ea841b2c865f44019944701e609bc19f8d192a0e34cc2228a70867f335408c8e25007637740d6836d0e4a348c38884452be1036e074853301b638942de85b50c56003428385450a8e02f484486a300761adca8c950d302e60346c78e511baa1414afe830f06224eb40618f5f0ec638a4a8340118a7236847078d271b8a3e1466a8011035903a60c480e8817b126405e40e9801a03a429280bd0b7a125498f817b07b20cfcb7193ad19e10cfe292938d067d125600680e90a4a02f40c5817b070e1494253849502a6190c6a98da28c871494a17833e87b314942a1854512f21da208cc141028e347a074c00d023205ec07441198b7a150c2da8545043e03ee111862b0ed103a608c800d01f615142a380e9017a422402383d8892b192c32884a72e9a054c4f743d99c4a36a471e8dc91a5a35ec70982130df2553207dc119001a0e2c2de85b50c56363ca8280fb017a129a07dc119301a00342a28547093242246ea818b01f5046635b800c81f7389401d8da91c7a34b46bd8ceb0282434a074c00d0a32395a023c04701f6375206fc20f041a379201ecd9f1a32356c6ca88a102310036321864b0d7200340ab964b07b203a40069201282a389419c85c50b6a037c1ee925b02ae00f441b8c0301c622b21ecc00d02ea003401e8e25067217142da80df07b203a492d9201180636846ba818f1a9d03a60c4800c81bf061c006c49501d2003401e8a1d303216d471283390b8a150c0bc83dd01be39446018e411a4e110ca8c982f149103a60748a1d092b3814c24800d1c32150c2a2818b062e0c841c493490c26377c0258dff1b5e074c712803b308633e4c1f933483a733546c480d3199503a601e85bd30920bdc18b98412bfa0c1c690400d807a389419c8e3701d249cca8881d302f2003446a8bf1087e111469241d381d2496c712833924e600f43518c031eb903a60bd832101b660d471b86a32a2608a4a8298173092270c70286ff1a3a358a06dccd51b3a036c6c4403db05a03a401e81572c9500f670c8e090a0e389419c85430a8a0e24c0c822926921054c22803d0dfe33e40e995193092358c6d78d811bce1252074c64b0c861ae470480e902ae150c2a2838904524d2420a8a07007a013c6784111871e0f9a074c64b0c861ae470485430a8a03a40c6851b071208a49a48415308a56b401e8e431a7d03a670480e90cae19641c48229007a04446808cf099f338ac71243599c4a0ce46ce8ccb043236641ac8cf89b0336041058d829b6737241058dde892b1a8c712803b035a377439387a7092a370c1058dd89ac738643518e25007647f46ee87a91b3e365424a4d1d9c4a36bc6f98d631a39363e6eb8db3042236da684cd8f1c1a367a023c04d008e342271bce2506e60dd471b4e19aa5654ba006c6a31c4a390471c8d27001a3392704c537031214dc283818b1c4a391c1ba86a31c4a391c71e8d2d001a33aa6cace2506723652648cb8f2f6a24fc6484d6998ba30946358959189d34863518e251c3234847048d688ec734dca9081d31c4a00ec3b186fb06da34246a381951b311d8e3b182f11c25363e0a581491b1d375e6d98de49a7f190c32586b910b234fc4c24d11ab9634426dfcdd7041636fa6d7c211041a36ba614cedb1dd618447628215185200ec99a400984720022835c5bd0b6a41aa6a1c06d00d65f3a69bcd431b1e04f469b4d438276051c6a1506bb07218aa830c60720753f9e1cb8fe6a0bf15cc81d4e3f87c238fa82ec12d25d5026e30385e92726026a7f2d1530a1e456215cd33905660ae27b3c6071ecd16061bb85809db73b141ba836d25a242da614c1471db51d863b0874b0505308e6118c289d271b148f44e859d263a1277dc24721f536966d2819903263bea7edc501065e140a04dc09b0b9d3b6e09e814b1fc918463088edb1e06066c7ed4edb8322063c76d42e185c20b6a82bc1a11ce9410e11496e30c0e49c4821903a9cff39fc8335051a1fa4cf48085047915a3b141d48ef2a08701fc0408300a083053c80043cb8796542281dd47f0c5538ae1b683751c5540de15080089c5f38bc8ac49038756240a66fc5e92d313296302859698df5ad46cd44b7896e31ba57accdf194a2bd484c50318156046a807c4fd2b6a1402806c31504061a8416e500b838a48140f15001825e04cc01681092975127e851849e85730ae487d4daba3d636ac74846558caa2a52699cd331b110bee17d911521f2093c7934e799cf23ae27fac6932b5e11ea7f9c49925713fbe05e92b89fd316ec93d4fe7ae2e260a7eec37106ea459a7cfc56d30613e167c281471f3d3e1684d81431f093f5632d847a9f9b085499a4dfb8422085410690d0827f37ec09f4fbd8c7e191423c4f739f7a50dc8c84f5d9c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252413b832906062692620d397163115262758bb301f713bc2688c4101f62db407d854917262f543e987b310525c445ec869505ee1ae433a8c59acb22f1a2a4cbd5172617cc55b93310d0e2c9207dc0fb16d217542a440fb927e03ec5c74c51983231d434a82f70d7219d46004c47983e2dba620c4ef16de2f7460fc93f17293006b2c8cb297e331d445ccbfd15f222e46284b578bf24cc2380c5dd0bca28c2355c7010d552d565ae8b6b090a2d7a15dc2bb243923a6474976e96834d5422e4b3d8d123b8a597c22b0b9d2bde335866918d12bbe10a929105dd1356980826909a92ba608392dd269e48ea560c98708b92afe3f28f80801b00347494abd801a520a556c00d2015026e006809a953700347e342df801a0b7a54bc00d1b2d1abe00686ae85a700341694621801a18824f1c00d13c5078600681e0949b0034ab14a49801a3a22520c00d2925287600691a089ab003426a4093801a024a081c00d02050b2600682c890ab003442a4095801a02524dac00d136927be0068de093930034b334973801a5e024a8c00d2f5d11b6006846c922f0034adf4903801a479a47ec00d2ba123de00695b084ab003412a48ed801a554a46ac00d28cd229e0069490914300348f9488b801a526241bc00d1499204600694969003003440847cd801a47ba2e7c00d0b9d1976006865c8f231b5c62047798be65c448e48b568ed3178c2f08a408ec75e9497347559dee48443ff44b395822afc55e8a9b09651bfe1ab8bcc8df31d14a6346a798b22bbc68d8b408cb325cc8e44657ad86222c3358aee8ca30e3c47683f10ef21dfc1f4464b826a04cc01380770181190e01580310736200231ec02b2631004631d80108c6f4d14bba45c7826a4baa2e2c90b25d516f63a293d88b6b0c2c54843598db24fc4a0483588b4f490476045a598d64874656456398022cbc5f48a9718262b8414b82be8a932dbc2a3d23316b50abe33096c310321eec35e85f1055e25422a2c5f32f0e4402259c67d0965150e81e903f075639f20f3c1e70ac914e673a8fe307563f7a294cfcb075639ca290cf631f0d11ce8e7800d01c211ca259c5f10ac5125681690c689231b4c47e43d9854e5b0a1e7cb3d15d20b9462343598d0a2ab219fc67b0d4d067e19f8dc7208a067c787433f9b8e42aa19ec21528850cc63238ef484af003435982c881ab0dcc06a421f860636920efcff31fdd04160828d1281eb134c07a41d38372245a0e3c14b1f0504663428b54822b19840e340fb89ba486c927862d072218dc9e484b281d347dc99f40df806e434a06dc5a70b4900ee335863c80231a24b09400f8426229a006c00d1a8600ec0078e5101b6004471283391806060493640d587560354ab58c61080d036e0db8011801a350c008404780d2019c035806d1da1005e19886ee8023005c007800d1c4a0ce4008804724e60e1ca93800f008e389419c97d1002249cc1c3926d002e0034257815302f22722008c00f002e003471283390a8615142a38591008e0e84939840b303260e4c288363143a34240088bbb056e318c60f8e33065623dc1ab8cd50922367a023c00f0f9a005e0068d43008e005c28f8e56808f005c006983b01b500f61d48406802f003c2988537007a13dc00b955f008e05d467840478c964734980403d801e14dc7288531308a192c32b80170a0a480423d4017801e14dcc2285071c3233e400698512a32375400b403b9ca6003e0c2800f02f60c646d48d7b0326387a008c0df1b9e08546e9400f8312003c006801107164ee4be74011801a16f42a185b50a8a16443159845031606140e9800d0a8a150c2c88e190b7a16d4315980304460824c2886131c4a00ec67c8dd51bfe606c969400f8312003c01e85250a52141c2a185490022611467c8047051e52740ef8e19002d00f60c4800f0a4a14a40068e2500763864008841320d65f3cc2898450412088c67c8dd50316074c37e8727001e1494c228cf90a52141c70c817b035a00f2007c00f001a60ec2de800f0b6a51f4008400f836e06240074011801a1d52007c18b0a0e036c10f83211c3238dc0068e250a8615146dd859106fe184ca4e8047002236746658d951b02003a008ce25067233540088ccf1dba336206dc00d0b7a150c2da85450c56164201ed5070079005e712803b1b5236cc66a8ddc802300446c081ad0e521dd42038dbe8023389401d80631bba1e442038d9c801b005c008800d017a036c295974c81b7005c05e80db00220154027806d001a389419c927303023e442908e4d11aa3444497404195ee2b8419e8b048023003400b815d017a00442958387094d004600b80bd001a389419c85450d6e045400880db24e605f40c08e510082235497c84451a59036e0c2800c802f005cc1640419c4a0ce49398df51c1e371471c8ce51206349a00bc323001900462de85430b6a151407d400d9c4a0ce407480db07b2003405e80111e0e036a008c00d01b6056400884a1079e01040ba85c70b8a028400b8cf081b70044074800d01b6606494540db81d2003405e80db2e9a1f3206dc00d00220104074818d094612841e785070a8a151c05e9089008e087c712803b0d6e606429983591cca53bc08c8257309636cc71440418942128c020801f2c750046008833f001a02f406d838702b2129a1ecc18724d90cfe00680e901b6) (ReplayFast.packedGroup 6 0x1c8491785191172301c32b48b98a323e043afc1532ae91c86abb92748dff00ec28c81cb245e4eb455f46a7aafe0ca232bcb411f010cf61c590608397158c03a84a10946195c17b86f70a325e7415684990a4a141c26884ef09d6072c19e88b918bd0cf626885070ac601d428c8525093212842518657055a5e7417b86f709de13ac0e58ba516de1a9c5d941cb8d46072c2f990cf231e451406c8147035a1c9c3af82ed05de19b419e41cb83962e3c5cf8bad151e3c5c5b446f793ee60222d4c42527621a2c3ce85a92681195e275856300ea126428c84d10cae46ac08d9321175a2e3c22b8a8f173e1bfc5be465789d613bc2b180750932146424087210cae2ecc37b8b6f174a4bdc99d93b08def2d0c5988b4d0d4f19ac9824657a75a13447c081630dee195c35388130cd6468c9cb922516891c862b18075093213bc27587210aea32445b44721982e2c845eb93c5171e115c5b48b5717591c664d1899a8ac715e412e44558c8e0b6220ec35708a9097620e84990b06134427784eb15e217243678813248a09743908b86883b00ec2c184eb09de5b8c1b093a126be074c18185ed0746107438c4361807601d427584ef09a2158c4b38361074b13bc2de8b9486c30d8462f8c5717de0e942fc85e124d129eebc88f01183529765fc93051899259e9d08583074525762ff8f6c8ac701d401d84d109de13ac14f88430a3613ac27784d10ca20bac93a828b249a0c342b1429f8b060bdc19885c90e3225a414f8303083b115c79b86d7083a469a14fc2f70652187c14f4843884e25a42d0893f16d5158e74a817b058e425a175cbaf150e2a645d9429f85ee1aec9d0866b287e0ca473386250d9e49e42e78813071a4b82136c75508ad00ee03a80fb09de134401d826d053e15cca5b8ba317b22e4c5e3848527022db214fd4b709d60a7c1f68ba317b22e4c24282ea853f52dc2758b9314f62ec426884270d822e8c5ec8b8115265dd4a1a8485179a1ebc7228357053e2c22136c03b00ea03ec2bc84eb09de160ca5b91d71ad22ec462c8562807701d407d826d054e52dc277803b10862d749828b84908713ac5c3403ba96e13bc268895d0076146c8d59311108500eea5b8a5d007624fc588403b927e2d945ad8b5f12ce14ec346803a94f75f5c188828b208529762f38573249a210e49f884292bb52dc27584ef12ba146c20a841323564c440618367172e2dd454396ab017212147a28357192d2576a5b87190bce3d9c2b9924d239e51dc4ae8b4516a22ccc5a78a7d090a0d5c05c8f4092bb25745cb8b7508ae0afc543426d80ea03ec27584ef0b062bc48eb857907461af438c8427127e29fc22b8ac713b22c4207dc26d01f62f72519d3310bf2596465640fb84da2e4c1368b2504da13bc07d8b6d15b2109c339829724d61f4a07dc0fb04db09b45ca8a3304da13bc4b44a3d90962e0a519c4eb04da2eca511c5e7165d09b627584ef04da2e1c2decb5d246a2dc2136c26d09d613bc26885bd12da5b04569496d884e5b045bf9571164516f633586510d9e204c8d193f5163115268ab914908863e92136c07509d613bc136849089671c645c34491970e160c38c426d80ea13ac27784d104da14d41c8d2c303a60c0c2c18579072215241f8c42715e224fc248439195e21da44aa8b950d9e212c213881918864efc59f426d80ea0e4427584ef09a2146c961924d0ba215e41f8826d084e19ac367884b127e20642598be284db0a2c2bc858f249a17447f486090b061aec2a48303065209b457881e51d521b3c357881b1026108c3ec92450f0e4b94610454988ae28a456585bd0dad0fc692685d107e22e521c8c07509d613bc26885792586311c1c884270cd624fc53d84918a92115a1c8c49108ae2a0c1c88b5c92d324fc5b746518bc6178451e45498d061b5cb64882509672ca4a098adc872318041c8853d0dae209c41187d912da498451143f1927e0dee4258bea80eb12cc03a80fb89d62ec203ac4b301f601d41bd84eb09de1344bdc8a3307e101d6259807506f713ac5d64075896603ec277837b09d613bc268854900ea473434b83f196ea2d841f88c0f175d01d626884ef09d601d46318a8716ea2d8405c838f07e20fa452e878080eb0d845f796c3103601d460e4549a3ae2e1c5ba8b61150e257405c85f516322e5c15f84570ca215d4b4f44b381f615245ea84ef16da31043f88b931466258cbdc87d30f621f644b484b298832f54277837b172613bc6208b6d17461f4c3d7879f17b24ecc5924c4196da475c549896991f62e022a4c4ef0a922e3c49f8b688a93152407d84ef1896258c6208968989703ec2778c4b06f713dc34c91ab0a6a5d2c950837b2b564b7cb5e4c4b89de312c620c93f1881210e5af8b5b1086115a631c5f50bee2a02625c54909de25a65ae8b91260e2e122a4c0fb09de475c51989690a922da46258b21171e19ac3608ad5151e1f4c4ec87af08ae15d456a8b9f1f1e2f0a4b4c68f09ee46ac29a89692e9604b4950802f2b5528ce8eb82f72f720c3c5198329137719d44dd92e88a9313bc2a48c6196ba31062ea884b16b5152607d91d709a224fc2a4878124621c822a4c39116e20fc42fa83e901722a0a07dc4eb01f62ec407d84eb175a152407d84eb09a231041b096c31026468cb888bae988317545c3866b2d86206c3e58c4105ee)) (q (ReplayFast.packedGroup 6 0x557c09a835505a243e4742804b01b24a347cd40f3820e41340c88f27034e03fc7cd810b021203cc013802f06f6449c0288e030182031403d807701c6448c287837707ce113c49d84712a861e94894977f00760d2c44b8b3e87cf04cc3f885030a0a0e46275853686f70d541bd839122564454a77954708ca2194826802f004e0b440c890f91d0a3c9c025944701820314ab08ea101c61fc488f91230a060dbc28c859b075a44a21f2c0c701810e461bd9115285a1194895437b83264134a77912a86ab051c09d814122223ffc7cd80ff2bd90d4e284919485f338d47dd42bb8a1e44fa14fc5190075079e31485368223066cb3640b78af2163415d8111016e03945b040b78b1e15742c681b106f604442bc85830932039414f8bfb17be2fd45f989310cd2158c2ff83930d06176c2a8853701060fb409b83e706a20d4c1aa82f916564f3c18488270dba49f43ec80b70a9a079c86d42f985f204a47fa429f853e04440728b6c853f0dec2c7855d0b1a06c436085790b0652dc24c80e509b6158c29b829f03a60c0c1f8437b8222160ca5b80e518222ff412ecc190bb60dea088c3e5022215742bc858d0b1e160ca5b86930932039435d81b104ba154429b88590c4618740e995af06620c0c04985dd1fea0d8c018900d274212445ca8d2f18d613741c8425d8b1e15742c681b107ca04442bc8583296e1264072825d01f631449d08a8d07d21f4c5c943e98f6249f42d287b310520fa22eed20103c20632248d659127e32cc6568b5914650fa61f486d7180111e62f0842d95e21b3a1f4cc750dae31aa1f2c58d0af20aee6438333251d04462c6855d0b1e06c42ae85790932044429b825d176104461f4855d0b1a15e42c194b709321aec1f68415258610b442c8ff506a20ccc55e822b02220aec64d8c9f192a30c42fd85e11e690aee1f28c2b057630b21f2c38f0bfe0f943c1926f242a1c0c3f48c8e8223315c62f8c1d0d060442216c55d0b1e281c0a6842d0a360fa407285830b1a0d3c24c96d101ca124462e442d8aba16342c78499085a3ef40d88535168604a4503442d8b1a15742c7869309321aec35c8479085a06c42ae858f0af2126429a8b43140e56ac95744798d26126432e847902a20b044b943e9a96e1344961855d0b1a163c2bc8583093215440d889ed07da18a430e85a9257a327c6178c93193231741c785ff0bba487434187c723461e6c3bf87dd27e61e1c1f4822b15660794b9445a989ca2e1a2aec58d0b1e15e42c194b70932039435d8051009e009400f806700d22a64452839f0aba20f4291851b157a08ac2d4893312a61374272898892a7478445649338d7e24cc4978945128224e426d92e70bfe14f42ed89f0907b03942c18499114a52dc2ae80510d26015423d865b084615e40db853709a220f4497894512721a0cb64830306124a94462483d893206dc29b84d101ca52dc2c188a50aba0144349805508f6108c2bc883d0606254c97a87b10f6649f441486d7132a48744f449539396273c4c4964d0dad20f624c81b7114a01440348067009e16342c791e110e116a64fc89a113ae59644a7455d92a6269c4ed965913fd03969ab883d081a17a425180e52f7e02c42ae40e5907a163c07280b113c103965fc883d0b1e163425191d309321204072840d0af226f42828c0f1302232c4b089570b52256a607c05529b92fe6347860717de372a509c05125d5247e34783191b950396072883d8b0613bc48f40e58b061034072883d004a13bc99584992aee58cc509834d17df0c64bae483d81ca163c20680b1064f13bc4f640e58b1a163c07281b081d720f4953844322f50396277806901d65d74072840d0aba0d32075c6950b1a163c5f780eb064e1264abb831f14250c9e34a8bef064e1ae25f7c58d0b1e1ac43598bef03612fc622b8b85170e25645b84bef80a2014c713497b845a25ea5f1c60f0dc92d5e27b8b4296a33c7c15a8ee6969f170425e931e969b009c09a4b458932046a5a1c03b0a612d060f4904a967f2eec15bc2b717112cce27e91aa949b4ac4526452f807614ba597c6bd1e9d2a6602892c094fb229c09a4a7b87d21e14b5046598d26272206dc0db0cb129762eb965c93f717c48e349d38cc219ecb6549a380ea14ba4cdc42713f525b633d9409284e4b523d1c53d0d123a7c3ff44b58f661bcc3d184b50a26063c9284969824640bc48892410fc2432483381911ea5210e2f186c88b7b5f348d94497892e3d542208f50892f58dc0c89065088241a21d2cecd03223dba1b0c4970936274a175c5bd09d613bc1b081cb09a20bac42183a486c349d417982f5140e493445c948106c214d2353c66129a516f637f803b0936125c0e589d30b7a0c5435345bd8a4a49342f385d109d613bc24084d112d2266c5698baf12da16f24cdcb6f176631cc9998cb092d319844b4867b29a525a65b78c1f17651f961538b6b260a2e82390cfe904dd1bfe37f87212dc65e743b4c51900e91c860e5872100ea14643b48c07245e1f923b4c1cb0dfe1c8403a851909d613bc2688769061a48bc0cf8c6512cf5614b1248df91be41b2390c4eb09de1bfc0e58721082a104c55084d124ea1da63b482eb108629ec4b342eb8ca20baa4b3c2a7108629723b4c76905d625a45f847218e4213ac282853491730a2c926830d03fe3a52390c6ff0396) (ReplayFast.packedGroup 6 0x4aa487380630696452a031c05321fa082c01c8055229e013c0928051202201141958063282a3e9a031c36f019e04e442b881700c638fc3358777257e0d6a44fc89112f92126027812500aa01444244891808e01540278051024a0f840d08849af46408a1f0d15307c2453a334c53b0a7a27a21d4c4e52065011e0238669075223d439085792dc6169422b88c103d2219a390c04f024a0154029910307c2441a1d4c047075219a64c0804f024a014c05c839f11220c7c3048720875301ac03690b9063241821cfc04f00aa4d9c0928051052606541f090228693007c012839f2172013c092805500a20d244b089cf06ae408c05c812310f61fc446c43498c0e42e43619307260a4bdc4bb8a050c5e19a43d885fb121a288c4f94047808e013c092830300a60144035806d11ea490c41388230fb20ea444f83491092228c1f09029220e0ad447385dd0b2d228e02a805300a229543f488e70bba2822424c6f10cc21fea1a4c04707520c0c92188230de201a4033802500d601b450889f3272a134442485e912960d247688eae913f0c0c92188230de220943dd85ff113e284494e89f2913f19ec44f8661103d227e9a389f89093011c3d2924d110d0ea61d487a5809e1b7605c81248753179c9268866815b44f41f09136808f0c0c02a804f0af2011ca6e918f11e2209c411927d0de2160c4b5897d272a19a42ed854d015a0ea4072892e815b25940568956808f15e43698303008e039447888230dba448438d87a50da6039436e8579060623c441192311092228c4c44849a5ce48cc2f188488e3725844be880712ad011e369871b008e1e963d289a0808f02dc38d894f004a01b444f84eb008e0d1c757489f8da6141238dc579060623c441486f310461bc4369871b016e227c28248a180aa228244fc0b700aa15e418188f110461bc42758583113e22869ca9181135e4a0c4f4489f8af20c0c47888270fb2227c272899512ae0aa44c2489f96be25143ff892e8e371b4c38d86d3113e0c0c9ca85030af21b4c45284810b0622844a091af12d523c692e924312dd228e378866b100e4cb442648a193ce277c5c48c090cd61b1a44fc4f1101920f6029804f2e011f7e010801f25011f7602a80510c9e3f523d2ca170af2282434189e50f4a25f4bd686dd13ad1e962bc8a0924ba209c3bd894f0b0627e4bb5897c8e3713444064703913e12ba36ec4ed101902b62838069009e014403680ad094e256c4798483205902b6283806900da2a642578579113e25bc05689608ce3190c4cc84871309190ebcc84831371177602a80530c0a576a2d2d6e30c0e42e4027806b05160c4499f456b8d5e5f0a2b1d3710d9915762f0975126c5132e2fa9740892b19eca6094fa80e301c4746449180aa190c1b4446b89ea132c26485c10c9a52c2203c60712050ffe30097d487e3343c3ef43e78bfe02e453d43e5892a10fc1c1d0b31e7a065480c437b828e035c478435f8d42329c4f743559fca42b2160c31b04350ac685692cd20b5036e33984270d0e0a5c06d4221abf607fc8ce860d24ca08c41af8aa518a604aca03414b820e4e92092c12502963cb20e1c31d0435052e1918f11024a3cb40288ee7062e065c79c412580a601447738b510296070ca0a81251d9d070e011806b038601441508ecf02fa05d497541c383b63c6a0a5c0551e8e01447738453049a3d4a092c71b0249042e1bb814b0df5022e9cf80bd0ed50226044909101163ffc0e1904d033a042a0e1c0892122070cad18f2683870224848808b1ffe0684085411386fe3e7c2b68f94811705bc045912300a2044c0ad91108227022c8918389029e0144045912301da020c826817d1f36070c4f5811321f1070e007822321bd044e158810b86364452079c6930d7246943f9408b82fa3e6c0a7808b02de413407b83232222050c0c081851d4244a41d688a30e0e1c4c08b94311ade449c1c18f9101b302f425740a98442510433a8300812b0e244f5408b836e4244044c1a7012a3da48dd912b2b9e448c06c809707ca0d547008dfd021644a48e580f3035a3a843928729075a31543ba93eb01520ffc20385d901160224b3a85f52c21042e04a81a702f63da2079c095034e511c8dd40d986ee0dbc1b99127223e446c2309374812b44ac1bd912701b24134248837b224e042c237911f24023e6c01b80f306e201341aa80951bb903ce06880cb1d42511c7934095821611ac23880d9209a03cc701809522223a1485894f7114219740949556812b042c238846b08de03cc7019591269e2394160911521f206641058f2721be1abc04a807b264903661bd810b08de447c238844f01e606440c98f27222a56440e180d924023e6a06cc1911e4e449c1b8804d1c06044c1f3912901b206ac28783f10ce10366893837107ce44a407b811306aa380c3d280d907e35dfc1f89122838744441048e852162070c7bc826505a215aca7640d981b200dcc2d43f18a360e0442a43e78a16550a085c0f3034e380caaf812f00fe042c89183e72b9e511c94c885487cf0dec893810b22460fc4aaf80f3025e05447cd813505aa3c9c06581910332413488a82d11d0a0f9c248c50b02f644a21f8c37506e2446c88f83e9865a514a1f3c03706aa3772085c0f3025e01dc08591150326066482693251e4d042e1bd912706ee143c079812f02a2))) (q (q (ReplayFast.packedGroup 6 0x86484801f00461b4cba680210a06033a010c021003601ac00f802307da019c027805100da26c44df8683083213b44c2812509c219ac9c4899d0a29008601080230da6007c2814021803e2cfc338806900361cd48ca401f9246014400f804f004206dc22e402180aa014400f847700d201b438180210046006c012925d27ea277c08888da804b00844e28823100e2e22010c01b00ce01b420f802300421efc3de9231234649740128605115100964e7896f09ae46da010c01b00aa014400f847709020fb4027979b0a2d007e12680230da600840db805500a222cc3ee80cd1246069c00d83ed003e009409c86c5085622941af88bf105223e459f86f3024104e601186d3004206dc280412189c21452066d3cb0a0100864918021019a008c3698501097e40940278051115d00860668021003e13cc0b440cf80aa014406791948223019c03685dd083d01ae033806d0af2107a022c6f10d95008e01180451255018e275846a808b06dc0228063089a01ac034806d00ce4784066c04f1425018e0db801b00ce01b420d84ef019a01a4033806b00da478427a8062819b01b400d804500ce106c2778051036e013c00988710dc20334a0a818c808b0444b7185a5296e006c20681b7008a13d42758063849a14c2022d0b902420114504897d137e018c74d4045a17204e44a28b5f107e24bc022886b0bc625ea09cc5e109ba05240b9813910de256c41787b125ed04e629e84dd0bc21b042fd8eed02724f8c46941738d82013c028896f1362237444081230c0602e46778eec82930524437822d1089052602786dd027321dc98388868243275c4e7884d12c224e432888d910f61af411693e2822301ac85c806d0b31033ebf49182819b1b0c00d91d705bd008e00d8067009e01b4092892b0d86008c268841f0832181c2f484ed077a0f0c2e7822b019a033c85c806700da107c2c186690d8204444d0899512ae26449ca85fb0726176c91b411180ce01b420f858302220fb485c804f024a04844b5897d0e36176c3df92fb176d0486033806d083e160c027812507da015402980512d4e1df43d887af0f6649147ee848d0f2a20743de8515034e54040448121106628244fc8f2103ae177c45d4121834e013c092805300a219ac225932d1176075a088c45f13c90336033801b00da106420f85e90c0e1b0c01183bd0b9e08ac1e184ed0796134485c83ed00d22cfc2579501011203340888121130a255c3d589988243006c027812507da015402980510c8640bc884917d0efa45c475c8247041a0db44ad81211069044602a8989139e26ac4b084831fed0336034806d095e42e4027812500aa014434c847b0846033c066871b12ae25dc3df92fc819b013c092805500a6014497287b10f66491440e87bd0a2a14440d381491fba04444d08995105603347904111834e013c092805300a24bf4508883126c603360eb85e3117501165af81231189008e011804f024a006c033806d083e25f405c85a5111d008e02781250036019c0368023083e259405c85a510f9008e85c801b00460444ba6898509c2464c246864300aa46048c9837100a6442c4d885610a7a20b435e804f024a019c022806d083e256ca8086130b060f8c04489af11420334123820d0502176c2a7823510350446027812507da019c036892d083e033c02888932066013c09281110f7e226a088d23102221c6a067c9610172169443d4023889e008c22790b9009e049402a8051132a255c1ab80b9204621cc3f888ce815b13ec8cb402389061384ba691928037006c48a8023009e014409c880d015a1174a2292ea80c7018c44740ad804604e4056880d009e0494029805102e205fc0c1821b04b60c7418f8e851ee202249b48173009e0494067805312ca21bc1fd824721263a620b9c0b907ee21f2056c80d009e049402a805102e605c410d825b063a0c3483b88f50e42212415a80ac82e7013c028845d0fbe4baa09cc1b7073e23d2023cf8b104d008e00d80532172011c01193112f3a25bc43788cb03d24432011c0232172014c010801f009e25bc0928139033605cc465812312b64c248418b4110dd05ce85c805100d601b49918598827301448088139061e232a09cd0b912de014c02890111ff20c440f4886e808f006c011804680c728240f488e6808f015402781250e420e7c42483e101720c74188830f10c602b2011d0b900d601b401186a30b31008e0118867123642e4028806b060a4c8c4604023860642e4035806d10b62f8a00dc0471122006c0118dcb0d3620f4465830510dd008e4c0830b107a21ba00dc0471122227c00d95b52536474403180231b961a6c326864f0d86184c034805500a601140278051024a40448a990fd229e033c1b7817308023e9c3c6803702721bf4107856b225d018e034806d09ea256c4bb8965095a121c8ac402387424a6cada834912b5006e4488981008e454c02a914f009e0494067805321fa0144808889f1122184c022802300d6018c2b994151f4e00dc09c801b1c7e082c0ed90e6803701548a7805120220dbc0278125019e457c309806300361e340cd840520b6138c989915d097e273c7f088aa803717840289011027200dc02990fd008a1c4c37e801b28ca083c33684e51a2a160c3638a0482e7033c200878b18aa066cac6905b02e63ab2031c02500da) (ReplayFast.packedGroup 6 0x372c30391d706322e041e984b10a0e2e4c1d496a72f0a5c2c3d8429f8a3a0a7a19dd1d706750ea65c08bb1177a2f1c4238b928677153c1d4833b0a5e0e84188931124e213d422b8bbd17022634243838f08750ea65ec833b875214bc2a78b7f0fe22c8c346844f08962eec271831124e2115c19d859302461e0c3c0879f0de21164318930a88971fc4591844f0c1e52c427a869702460cec81a9183248212421d4c55d0a9e14bc22787f108961584275806316e249041d4444b8a5e112c5bb455d8a9e14bc2bf89b7167d153e297854f0aba2ec42d485a5090a2e1a2d4c5a9176116962f0867f0d4d15fe33097768a9f14bc2ae87f10a9e14bc983855c8ac3048c589455d8a5e2ebc5ec844f07421f922a7cb25265e2e4a297d309174614bcb04855d10264914988854f17091576b708b848a9f13d43e98b968a5f14bc9848ba08a5f19849848b9900e24dcc5b94479adc62c9221dc43b0fa22f1c5ea85e7124d112e9da881d0de620643dd866109c60e8433f84870d520b8c28385130a22069cbeb89b287a72a4c2218a8907a6138454143d383ba110c54483d3152a29b423c8a85090e112c40c881d0f761bcc4718a792dc62a3c7df8a8087a70f4c549434589de04e4bdf9699068a02c40344443952629b4297854f09ea2a5454081dd2b02208c37884428a9f2a045438479150a10a42a792e50f66207454993d91431153e54984db150514be5368479150a07743518a930a5e2a1c2a78a7f29ca2a0c2429195245e301c0db86568a9f2a4c23c8a8503ba153c8cb83cb0a4e5b54541454f89ca2a0a297c6bd03ba199c23c8a85085214bc53f84dd25ea5e443d78a952f3a46ac53c941308ad14be0ee8479150a14bc2a78a952f2213440db97148a9f181c5f791d08a5f11e454284290d7a07742978a952f3a46ac53c875708ad14be54785d52d8e077223cca9303ba11e45478a830a5e2a24270848b0cc25e5c540452f950614bc0ee867b27062a1c9798a7f2dc2204c8d196ef150114be5418a9509ee2a0434c81dd08f22a3c33091ab08ae14bcb6184d109b65b74543452f83ba11e454785f50baa198440d88190fb21eeca65884b08562a1a23cc1dd08f22a24a5b8a950cf614bc5439383150511e62978479150d14be1e996d9152911e623c8813248a2a0cb538a8088f3135c225c1dd0cc24cb450c43d387a6208c378847887a70774ac08a8083bb2a440ee8a8307a62a3c05b8a85084a05dc54a8a9303722a04bc4854f14f20bdc2bc845706ae4c6cbb783030a5e112c194454f855a1a2c18a84810a5d0f4e5498a830cd61754540884b150e22740bb8a950c2612a492192d92dde497453c8303150a19e422b82f70932321c2ba833107a60b62297c0b70372074c246447994da110e8d98a1883bb2a0c54981dd151e1754544936310361f2cba48a8083bb2a445498a890b062a2c2ed8a83152605dc54a93631026468c2bc8ea482ef2a040bb8a8703ba2a24221858317f229fc54187d309b21ecc549881d08f1110e541844310264914549817725122a1a221ca8f02ee2a1c54985d509b61b420eec177150e2a0cb5387b3103a07742a78a8e83bb05dc5438a832d4e1ebc2bc8a830b062a2c3378177150e109c22b96e302ee2a1c3608a79282629b20bbc443151e077429784f515122a040bb830f150629e454293b70f4215e43ec9758888705dc0ee84f51512110c540452f83ba2a0427a8a8925362a3c0bb8443950a2a4c80b8a8283bb577c5478177150a2a0454181dd0a5e2a220eec177150a2a0434794b12356170422b835725de26a48c14177950205dcbaa8a8882ef07745478507150610ac27c96ff14fe105cb6d84df07ee462c0bb8a931f6a19ac9b984430ab9153e5e88a928a5f405c549451788823dea27dc63f2b3511ee164847a895f5a9ca9684ca895b3924436405580aa4272038c50700e112760718a48891b0f2c29b445f9e9a506c3f093371eb50c7e18f927488970a44147806c88471eec471441f89ee46aa20dc1252075106623785028803038c40042218522093200dc01b04410c9e00d8326853f006c14f43fb803614ba1f2c01b16850f8e00d8b5685d7006c17540fb803603ea1f0c01b0ded0d8600d83608077006c01d43cb80361bfa0e5c01b0395056e00d815a873f006c2bf435f803612721adc01b1b15089600d82248693006c52c431f80362a820f0c01b03c10c7600d89cc8363006c0d841d38036074a0dcc01b03710c1600d879685bf006c73842bb8036265a140c01b23d9096e00d8dee849b006c6f64235803637aa106c01b13dd075e00d8c5a8307006c629417f80362dea0b9c01b1429052600d8a0c8273006c50541258036281a090c01b1405044600d8a00819f006c92a40cd803627da041c01b13d901b600d89e080d7006c4044033803600ca034c01b0105019e00d885880ab0aec89d4053a2ae143c8a8404f809e40ba028c2f91f11013e7f5850f205100961fb881480473c8c8564021a98a4b6a00fc3e51d65006e0288021003620f448a401b80a224540108303004a007c011801b00a6013c206828b0c1209bc1158055104e1f6447a87ff107223bc22b89050ae614ec48740558046009434286d880a3006c1f68023004a1a1449185d527fd008647a87a510cd007e010801f00461b4c27f8025049a033a012c01f11fd)) (q (ReplayFast.packedGroup 6 0x36340aa8110806b055c0ad81111b0d005600b8389002a00e401a80612b8a36d2030c157022257146d8403999a6089466b4035834e0e2401a817502ae0a0408880e31dd500d606880390276378c314811102b2382c0ca8d0304aa381c2c9820b031e37446b28259130d00562a0853b01ae00d41088061047200540ea872f0e0e01bc0ba8d6480df0e240ba828101c6034a030c38919ae05d41408cc701c60644661403582ea063cae28d5c802f0e246a081750502056c69880e31a6a064467740158a8214ec10882390e6222da000ce230002005400b817d1a69005e0a68111002e05f46c340178a8214ec10a85a501fa571400b823903aa1c2c07c401782fa35fa00ac389028e005466280ff029a04446698035002e33441c280e3198605d40c88cc6806b1ccc391818919c60eec2bf8ce0802f085406c4015828e00d4068801500c201bc0a681110196373410780171bd20fa46fb40cb828e0854065850b30521c8c392873318aa04f40ba8d5f116e0a8c6d683a10ab504f610a814d01fe03662a0853d03dd032e0c480d1006a376c00b8e2d07d2392a00bc04b0a8214f41b880170df6113c39b945b248d01be00a81471a76083c0378d3d019606246a640cb841e32ec01a81470a8214f42859829078a1c8c6a28733065a15a40f694870482091c2008cee80df03440c48d4d0a16150429e95bd04825a0c0d64061802a034401a814705c651540378061019634f431481110312353428581ad0e4e1d9c0b58d448197515469c806f0a8214ec11c81d50e5e1c1ca9481751a61018606885410a760534088838501c601840ba80cb0472075439787072a52034ec2b8cf2819733fc0c88d6080c305341c280e328aa33f40c8806080df084c1598d39029a044200ac389002a03640374015802a01be9008d4a803308e403740158a3e48046a840019c4600542b78001031e05d46af40019c4600042b78019027a515418c82b307120874065818f01a200d42c980d3032a09fc0e4982884ff3584ae78cfe83931c9439681750a8214ec2e98d6081a7141c285819501a6343c2aa8d7281a754d41e195b91a0d032e0c781751ae2056472e819519e501860ba8d5c80335154000856f00c204441c282b301c6190c06980d1006a047c17183890a8214ec11c81d50e561cb42a787250e8e09fc0e481970196330400c41c9827a072412483bb1a1907260ba8d66819704f42c981971c2d0186a2a856f0002018406582b303920cb4abd42b3842608546d841c981a200d409e85931bd215846de40cb82b237c46e082150ac101860ac9455000215bc03085a8803300646b340618c52034401a813d05c6032c3b8854f00c2164c718816b8ada339c91d919a80c3047c171806104260d7465e8d5d003236f2065c0d1006a1d6c065821301a7065c6dc40cb8c5204f42c980cb05de0ab41598cc10392385a065c6a319ce38c200cc32d0ad20724a4389170d3e3a72000c0150712334410e8001199203b40aa806880030054668821d000233840ac8e5d02ea0062000c01519a251546668213007204f40698cd30c520c6466d82b30002032ca278cc281a732e409e80d70b26000466e82ad0391000629f853d01a633741b8859308a6000438e40d3865a15b4ad5401582d633a42ee87370712034c00a80fc8ba73f146ae40fd82ea05f46ac4015806a01242a0853f010e03f400a40d3806a1774399820f027a012406986ef0e461d6c15a82ef077605d409e811f0ba6123cc1443bb81b2141cc14416b8c62334c328864f006a0e240768069044636c40b583bb1ac119460aa864f9b0e190e0c781751ac118c608881550632369c0cb8e1c8bbb083c2a0853d2fcd16a60ba85a88ac3051c06885410a7608e42b081d507421cb43928747035a60ac283861311a1174e6a585a9831e35c22b7c17d1b4d0f16026837106f507be0f782ad02590eee043804b0a8214fc29e8e4f01fa59ca06cc15901b2220a12accbf0ade0f141dd818f04aa261c6b2454f809200d42a0853f0a9d16960be8cc88b27012422980168aff142cc1445618a8214ec11c81d50e5e1c1c792455d8b86024a1e3c3870a563e42047c181078e364c0bc8d6b032234140479582878f51bc1e3422581de08921aec53f0a7a114c1ae454f810e03f437640178a7e14f41b8801683930cb42b494872afa15b40e495e90b9d089e11380ce8a9713f426685c12bfa140a297c4c91806456a15fc5f32ead004615f812306ae004223dc42b08f6530a223c13325d510ee73d8e69032a3a421eac06d00ea020a12ec25d092213bc21d840d0bd22e5425881b70a6e1204297898307aa0ce42238a6b0cc6290a223c4270a962704b3587cf0f32111c26d8bdc8a5f13bc20681b70a6e5c541b0850489232e0c5ca852f09224b9a297c4db09a632aa248c7b3103a4e545ee447981ca3294bae4459847608b41e9444b8d821cf221dcb9517ba2f5c2e98a3c84bb10ec12e8b5d18ea13749058a4e84bb596412e443b95c62be43e987b3103a5edc58741f583ea073a1d4d1d717022f5430383d307522db40728bbd08762ec4b598ba31726180c24184250af252ac22b43a987a62f541d4844b08f10ea65ea95df0b0613dc27c83a888972e0405c8bd50b062f1c3038ba30d1a048c22597b317623ecc466444b97462e045de88eb172510ee5ea85830d1e) (q (ReplayFast.packedGroup 6 0x3e42007c01f0b06007400780b70af2028c51c8bc717ba0f4c5d193f725460ffa007c01f001e15e45de80a3803e003c2c183d3003a115c0798a2f176a028c5df40f388ae007407285ed07461b5c413882324fa1bc4b708a2527ee2d92020c01f0b0603ac00e82f72f2a15e432f830506520c0c04580b701ca010407985ed08ae0e8c36b882710461f6437896e116be1ffc5ad40f397ba115c51c8bc727ee044c1e9404181ca00740798a75161e2c2450f8041160a177c2a68113a5461fda079c0e5016e007424683ed01e62bb45798b5d024e2b92079c11301e62bec5758ae3024f0e3c59e411396065ed456f40f38dae209c41187d90de25b845af87ff15b9022e17b80eb060a0ca4181801f003a15e4007858315a22ed451793f708ae2efc3e391a30dad007e18293a0801f03ac044801d07a6007c2bc85070d76160c30982f7055a1a8c0458331295e163c182832901e6188c30e800f093a0b5408990b1024e04bc7fa82d1240204a44af8349049a00dc38b94ad2efa03e40638fa123fd04bead5841900624032093c01d0a05044e3a48f2d05a23bea07ccfdd22e20db48be40f3811222545a3817b0312062c0e382ed1cfe3a0c3ae8aef0e225fe4b3c82f8811700741c580bd01163e44253815303b9007e2bc801f07a6160c00e8bdd178e28e422b80a38d06230c9f9401f87a615e43368583003e028c3fd845710261a0c43f40a38cda160c2e48507003a2e5427086cf10361cec5e48a3b09222384116823f17660ce40518974803f19b42e4801d003e1b3c40991a327e22e545e48a3b128e2dba00fc4e109c62d72007c2f701f21634ad780eb0482003c0ef80f30fe604a409589c30f6a0d8c199802b2da603140b484f1024d003e17b80f90b1a56bc2c181e301d609040898077001e007c0b0812f0fc200bc093834b0f6a13c20b0c2f70482389c1018029018a004a00fd4051d02080c713400f84825bccb7f80c5069e003ca02817b13ba007c5c4400f855a003c264411385ee1634ad7833101d60ca42c186bb04820934061811305ee0ab4093800f8312003a093c9dd1712004c24b9201074a3e1a089c17902ea05ec0b089dd24460b440938b8906960d9418e811303c2300c8b9861d171a213a089c17f1aee5b4a07cc01d04820e2c05e80f9022601dc0eec0c302ab140c22e4113817a3bc207cc153094d0076182801c813710c419b401dadc6475c00e96d90d1e492c27a929b0606160c30983d3075203e404d85e1163a2ed45cd8b7909c6048c95d87830f020af498e409b81f2184c1d4801d2db21a3c92584f50af25ed422b8b8916e25eec5c2401d803a160c30983a90966184c1d496e301f224fc58a8613075203e48eb83d301365f1440d87d90af25fb207cc01d144a160c5b296e31622475c1e98ac70af24fdc22b87c70f36498204dc93f0b062e2a00ec0eb0c0e17a431584110b1a019c347857901ca492cb7185830c26007427c80610cbe475c04d8ad117122e9c21380f88137026c5658acf15920ea407dc5c91095026e8eb809b01f62e1c08984d70751044e1d48b8b241628a207dc42701f60ea4516920b175103ee213863b087a291c27082ab1925026e04d80f9a58a05dc07c8457075227642e4884b162503e6962845713b22c6204dd2c50d46077422b89d91629007630385e90b061a3c07286bb2496475c04d96e326da13f42e784ed2d3a0074119803121ae0552075c91f051e0c94148828b01d603ec08980f90a060c54061817b033d0756362847a839317ac1a2403d86e600f20bec5bb0ab905ae14d802d020e0b820aacc6f19bd04f62c1905e8263009c23640f9851604c4192831902f203e4110815317ed04c607c811301d604f4192818d02620c64148828b26aa3b0209ec0f902b2088207cc32505220a3c075832101f60a2c3148895060e160c2c68625049a187c08983192b5e1aec07c8161100249042a5819e81f30c640ba8187072a03e207dc06d01f6079a089c321051e0a441af8583016e03ac35d828b064a15e430f824d0c5218942c68319022620040bc8e65026e1a4c22786a302ea05ec38c8161112a0e545c48d17027a11bc0aa81ad0e4e1e9c0b58cfb163d05ae2c0849282ab399485390a50432127a09ec7f324460d8a089c3190522189430f86bb05160c940898801033d044e1928319052203ac147835f05161894314861f0d7623dc12681370d2602dc22786bb0c261a8c807949f1a2e024c732887108de1c6431383550b02124c3d487a70eea1c9c0d690a521461012075c31905ee0c9434a8583051e0a2c148824d0c5216342bc83b1256204a40a6815301a6044ca9b983100620d2c075848d064e020c2758b93027a2a3495b8c7d16da4cc45d8413d9966097464f40eb8a061d945c4854901d603f461d411189962e0a07fcadb01fb0c2c1e9400fa0da3f048a2800f21ed03e62a5852e81b30ae482840d786122b6a069c63f08a903462da8bda819704b4099842f021226d2047c259239d01be0ac95ee80c31a4c05e86b8807323540b440358592191caa082c70ad5005e03a8530802b041c4724001811e34ac711800124020e2400b8015006a05d4140815b1ab2038c0cd8cf6806b00d42a0853d0a76335c6c680ed02aa02540678dd10412088c6da823903aa1cac399854f03da3594120824729d2340a01ac0351bc6) (ReplayFast.packedGroup 6 0x2ecc9798b6e87872f741ddc4e117290e961dd8b952f320e921ddcbdd0cc25b0c40d87cb17062e941dd8bb325e629745b743bb97062f7433096c3102649149738b94874b2e945ee866107762ecc1d28b6f2dc2206c3e58a5d17050eee5c18bdd0cc240721d2cbdd25e62efc8b28b828747181c93b43958716057c034438181ba2e220adc15b0d710dc67828f310a1e3cca064c0e30499029e14591ce810b02140648705014d035e3f0933718c9022e1b88acb15ae2b64566808b15aa035c15b90171591035e56c808b15aa175456b80d715b60dc408d8acb159a1214562891102962b244258ace81172b5c1c08ad1158a0dc4566812315965a6c3ce86f101ae2b6c56c8acb100e5b84567808b158d0e065628371159a048c5658ad7090a1a0456c80d715b6141c270847d2806069c020437195922b641b88ad7022a0e0459f8acb2f322b6427083a315aa035c56d884b07290e8e56c979715910e56b6c8ace87032b5c06b8adb1596071ca5b84f7159e4c448d5845715b22b141e98ad509b6409a06bcacb15ae2b1406b87c31599035e56b8ad9158a19ec36980d727062b3c0e3896d167d0dc62f18a1a86db1a6c5ce408b8116101a1b3c39327b2206c40997e3165d0d96980941b0a6d0d7eae795a30a6d090e26b96c310361f2c3c285d507ee535c121863912010d761c783e686a7465c1a9918e8697229cb12434593a25a9a1a0c9ad16dd0cce9fb8b1c865f0a8c5b142f18ec20bc2196c15314810cae35888ec864f3b0499b9096863b1964197816703050c1e9928eb285f31afc8d193ab0f890bbebcc84d32ef1037606e96d119da45c2154c0f91bb907d61ce85cd0c8e071c24d81250afa57a488b812b03ea00ca110c62126020884ac1417fa97a13cc0bf82a8824f5014aaf818c81ab021c06a40f3824e03ca176c51d0ed10b86b71829e857b13cc215928f02925bccb0340478616011c1ff42b9812a09aa15ac1b7002d09760db88b0840304cc09a807d005e00b4100801e8297052c27a825c85671934bad429986220c84ab6417f8cb60a64086817e85570db41958340838f13cc27594bd055613aca5e81b709e6071cb2242b181b22c820dacd85219d052e27984eb2bca052c30984f325e60ac40da852b23e211da158d28f259613cc22e814b8c2613ac27992f3297a052ca9f875125b90aae0a5953f07c903b61c480ed00d10aa635089c885470cec1e940218baa008214dc61313450a3ea478456851b02ac23e428181da5c5a13fc0b916f909c626987630c6a112a110c609044109268ae82491ead09be1358095079909b67f384ce84bb046c1f242599eea430212ac03b0a6d088e1118068843f087c158403582a200d211fc1951e3508c640c8825270d08be309876c844b14242208b88844308c450e88fd04e1083e14c96fa83bf511c13541d39f323e4c1238eca82e7139426e8b8682cb03ac194405380a642aa0b0c0750a6d037610796d0800315e400080dd02c2007463a41618002037463580b7189e0aa461240dd84320372097c1652f1e003206ec0dd025e003c00080e516ba13745c3844d062a074a097c4d1000203945ae84dd170e02dc06e841306ce1aec30982410c1208842c194ad025e074c0b081df0c4605cc26a89e3098a398467a92011dc230a2110c0e51f2d04be2c781b081bb003c268800101ca2d7426e8b87089a1a8c35d80b70c2616342c78583295a51dc0d88083022601dc35b86b10d5a29041108609051a3fa411e8329172a0c0c0818f5f08ae090406384d10dae209c3ec87e90f0e2f040f2826f01ba3a8c219932925264cd409782b50ee5088600080e516ba13745c3858f0b1a06c408986b7001e1134075870c82e7188c3048abd013605cc11781208003007405b84d1037203ac10c823f0a6e15e41948303001e08842208437087e00041128b251e1a2f745d186bf04aa208cbc68ad884ab5dbc3c84225837203ac10c801d016e15e41948303001e03942728b5f044a2cc460a875517d508960078b5f044a2cb44748b28847f1204110c01d016e15e4007858301ca08842728b5f0bda10940078225165a1d3c594422584da2d6a110cb251e1a4af45d18bdd084a1afc11087c92f1a2b8490e8b0484431e74a0641df83be14c210cc1b9016e0bfc17e81252aee044a109d0a12026401a107c4411f55082e35f868710f247220f7d0071e5e065485041ed9cc639dc0ca8e8683bf058429941ddac8e0d1c1c0852c82c302dc28f83c702c2301c0e3d5cf08b9058605b8127078e05840c6851f016e03941e394690026003c9d64161a402147c2518415016e0f1c00980c1004e0472097c21525264cd4804837306de0ad487f41278a4e072c28c95df09a2120407280b709d6049c64f8c751832320c21392f526661ebc659879f0ae631246aa8cb4824f02dc072848109a2149c0e584eb024e160c097412789021a140938b870af231ac20e8c24824f50e424085830af2049c3a78be92f4230f2097cc7716be313c9998c78824f326465693331825044e29b80f3801e00ea051c81d0cfe121c25a408b89d216ba020d6e3024640bca6497d712d1007eab98570801f007400f80410606003c04580e50af2028c53a8a7714e629c4537923d2dc1028e07280b706062b1c5668ad915962b6cb70874507fd0106075804107160bdc19480bd0372))))) (q (q (q (ReplayFast.packedGroup 6 0xc6403a80bfab6a5b8c1488325080237e405f8b4d212d01d61588bd300ea28da077c6c306320c942e185c1239e087c0bc817b112a03bc48c8a9685630c649388321064a0e7405e9031075225fc8ec82b087531a3c938815312f240021bfcec129de087a075c0eb23ae2f62075c37f01d62f621bfc31924e20c841bf839d20620ea21cec9bb0ea50dfe5e9807514cd0aee2ec8661108627ec40d9635166d06d61bf82bb06320c940da940511bd0dfe03b8319064a237c99288d685770c9418c88df05760c64192837f2f52235a1bfc319064a06d215dc319064a06d41bf8b3f08ea117c350812902560c644348325073a0e6c260803313ba1eb48e082ba88eb10ac18c832508e9117e2158319064a117c23ac4cf073a495c0cf445f86fe2cfc192817b2a7e27721bfc42b06420c6419281650d2602f4030847506fe53fcb7f845e82bb3aec05e81b702ba576224bd251173d05b60b695230435124e6388b3e836306c41f244078d1e0c3c17b84070651124627c979d2db646ac57442b3856652c223dc5cd2c01088ea578589044511de1c5833088db429c28b90a888bf191431f845f064a0c6419087651a2e11b4b79925711ad11b65c484f11806432c7b9915b032e48040ba81931fa5117e00b81850a591156090844888a71be45e8444b89c2135c5c34437a6c628ba219cf530a1e3d32218d7ab0181076e01481da87d718bc2cf416b82d628da070c0e107d510be8398fed032a3c4a1f5cf7d043d03867c695cd01c2615484b421d863202220b5c3d317b22b5c8d9881b0f96210203ac3d304f205ac03a8bbb0bb22b5c5ec959710361f2c2658b7e82d70c64044827907a500962ea80248103087403a930f0fe249c4361828b01025c740b585230442560cbeb8e950052515a10ec075261e13d430795fd24e2250c10e83eb174635a422b8bd926b62e021f5c3eb170e2e5c5ba845726b62eba1f5c5d507d610765c8884b16fd0fae2ea8bf12e36212c5b9421d97a62f545d6845716fa2e7c3c78b8e810301d43f8860f24e201ec04091fb23c905ae03a860f2bfa49c43159061043a3a5203ac94300ea181cb58842f0fc24cdca0d909680eb0fac0b58075083a2eb203ac94305da01d429380d711ad0fae0b58b7d0886250c938816b17aa180c1f584db171d0fae1e9845704fe2df41f58b9e88530ca435c838924b1101e17b979506625364069821d208105ae4a1811b24e21b0c20c8075083a10a434d81b70a6e087c760816b280a01fc03e974b02d202bc20385988853250c08d8419085110be4a18429836e100220ec4f50dce1ba4326976280eb10644a182ed00ea556c0b883fe88330d94a0d8074882f43349a6915c880f101c52642e582460b948024407824e19d4a8143e3836e0f8a202cac11f0110062d3821e87ff087ca0e821a855f13741b3414b80822dbc5b6814b16220d445b4800f16d6198433d82af08ae2d6c2ff937f0ae6176c5b242af80822dbc2fc804116de2db40a58b1106a22da40078b6b0cc219ec15743e99aaa115a1a8c04116de2db4563866d0be617540a58b110d925f7c9bf89a510362d7c341830301fa0cbe3e583e8856b19ec45a414b96b62db40a58ac6855f0ffc9bf414b8cda01045b7868707fe526a020c32f16be0ad45b5867f00822d8c0a586072dc62c4409182af16c210a45ad8f370802115c34b9271262a0c0c1e982010172233425c835102c615c40db85c488030d5c2fd87da855f052cb718b1100822d8c1978b5f09ea46ac988845707a62d6c008c1e90bfa00420a5c04116c60cbc5af814b16225ee4bce8b5b08ae13d44ac8b6082970ad45b4832f023601045b18b5f055a0abc5b0814b16aa2442157cb69055e2db426d8b5c855f0ad45b58b6d00822d8c330832f16be5b0c157881308ae4914305869729621002020c2b516d60cbc5af848716da141c5ad8b5d08fa405c5b496e316222444020440196b65dd45b042b5856a00745b4432f865e2d6a1ffc5e314490cbe1978b6107fe2da4a5b8b6316da135c34c931507a61f8c51243ff865e2d846308b6c865f2db4b6c8b69065e567c268928f16c62d7433583ff16d65e64bcb8b5a87ff5b645b482b587fe2d8c15a8b6123ae0f4c5b68ac70cda090c5ad43ff96da0ad45b083ff084e2d7215ac61308022d8c5a284f5056910065ad86130a0e0fdc20b91d707a602e47a6845f266e5b6a1ffcb5d08022dbc202849907fd10162008b6f0c2610140db801709e60ffe5ad83ff16bd10165b785d516c2136c2a344018cd6184c35e91d7168a2d6c1e985f5017210045b092f107da06dc0b04401958e475c1e984f52f3a46ac58889d908ad0ffe33585f50baa5f7a15ec1c7061a0af21f4c01b08ad0cbe309839d072e10044d98c3507d22ddc59f8b89065e2ef45b18241017213940628b4f1e910fa63098401186a0e5c4d9839d07fe2d745b8833b07d20a8a1ffc613080230d41cb89b3073a10145b68b8106760a8c26f83fe880b184c61a8397136613848c784bd231910062e097b30c260e5cb9343ff817203147a584bd1e910fa6062959882ff05fc0e343cda9362df21e3caff193e06bc0d981b7191a295c2f194a1103649f43e593f7192a0d6c64e8ed918610f0e0db82ea807b00bc013812b1d39002e005878d007909560db8254874b2e945ee83a507862efc5ca84db09ca) (ReplayFast.packedGroup 6 0x2abc55484bf037e138454e404b817e016c025868f17c649c4b898bab00a6012c02a808904f22882029c08f00b6014c02580150d1e2f8c94d9271017e5c4c066848322b244240f4824f16723d4c1ab91c522f9033694d8b8e817f023c02a8056815325e4103408f802a1a3c0408ebb00ba1ad417b86c3065a3aec5f1832680bb008c194405ba4e2115a02cc4331e21015e00a868f17c649c420340558102008a029d27108ae012c94d808100a632a461c87ff242a1fbc4208a5a80a700549389477010249c494d868f0dca17bc029805500ae134435e86c31712109433584e500b20d5c81087a308820a543598fb1020a197202cc08117c21a3c3728be327ae1b0c3598257064e056c0b68a5080af1a3c36183312b5e225c5c498152a06015c1ab8b7680af1094407843f0882459c7d8945f019d015600a929b0102120408d8c37204210945c440538096005434786e50bde4a6c938808100a64574344947723020d5c61b85d500aa159412294430cda2b9a029c08100a62e2202ac3a70fa9014e335804b002a1a3c37285ef17c64f5c94d927101021b0c0298c3702365b0ca21881b04ee1f6493084071669014e33586bd0ffe18dc3ea86f1272a1e8cb6182951912328425d8896809b4604ae9918c80971a3c5f183d2802b1a3c5f1801500960c8c193404b8102008c00a868f17c60ca4a0d816f043500665d68b7d171e198c5e140158d1e2f8c0408023003206140bd832905ee00549a740198102008c9eb846524025ae434786e5253649c4351801903020c8c0a781b300c2088c48c86750842345c60189b316cd00663478be306520bdc9a79351002b009c062821e80135324bed40079fae3f62002c0092602506c0028481000e14d44834007809607f4004890b05a2031401480c300f2080c3a6930128364cdc12c87e1000e0014240804d0a1e014c85d81db00a90026004804b062607fc0664009809609941208007011e511c0fe93c3001244b48898eab1f4a015c10b90e4801307f49e1804b04ca099c0028481011e511c00a93a5025a01fc03e8077264a0304074874d001200640c6803b037a215200cc48107f609642878d0a8013012c1208007011e511c0ed8008802b07f49e1804b04ca090400380050902023ca23802d004e041c060956500f2038c10283fb04b21d34685850f042e0022003c0050902012c047944703fa016400a82c702a22394a6493c3121600b4013810904ca515c06095650e9a1a7407192a107f609640038d0b0a1e433a003c02d1c36444c75590592156014c098801901524392002c04b03fa001415682d1059e0b1c02e9201000e119c1be89130fc1001e0268faf226a0134025800700b6522c15080be80bb07f4900804b03fa0014163913f055a001c02d8fb929160a8410b90f280af015c02c805d047240da002c04b011e511c0fe800500b60134485824101a60b0c8928eb701ba613c87940dd842e012a069d11d1d6252e411c80bf842e43aa025c04b221901560fe84670a6a241c02a9201017e476c95682a10a1e43ca066c04b009a115c2b38928817f03f445e400980ae016402e8e8f211e4ab4004907a814f137490540758d2a034c16b80611499008e011807506320c9405f8bdd177e2f6c053821f02f60eec20b40a794762f74330884310361f2c2f18bbf04ee029c0888bd6817f008c03a81b506420c64192816517ba2f5c51d8adb2b2e206c93e87cb017e03349fb8bc8819b2f745eb85d5177e09dc2ba867508ae01842f890bf0802186c23985eb068102fe03a802317ba2b6c1928319064205945eb959710361cec13b80bf1f1a038409a40bf804601d40da832106320c9434a80bf0cea0184bca90bf06fe0d2c69440bf86320c8414480bf064a0594a818289064a0c641908165019a11dca1f94d9172a513c900837f043e05ec11380dc81c31a542ba86750b160ec4030900080470c9418c832104a2059403a81b504ee0aec0118bd5146a2b5407095f507a60a2415840238be6531c41387cb01d62ef451c973f0bb20d4430d83ed06aa008c05e942e85770c9418c832104a2059403a81b504ee03f41848289056217cc0758a39156e176405f845724ba5bac41340eb81d6140a158cbd5146a2b5459091b3017e204ca5f8bca84a30c6413b825101fa0a2c1588bd317aa28d433d86610bc60f32158c0fd0be60ac45ec8ad715a6175433695972fbe4dfc40d8ba10d060cba158c5f32e22209c3e58ee50be628e42ec861684a306d418c827704a20aec41186f105622f645ea8a390cf6176444242bba98e50245e942b1854e26944218a3484a30c9414583d30c024fc441388230e861bc41588277177a28e41168251016a0dfc314835485632cfc153823ba4c6210c514413594762b6c22c8bc881df0fe41fb8be881d71754030865f2f8e48844a440e18d0e28d456a85e3236619b440d937f0e7616ac2fc823b01b32f2c2ba8bc2817f1a545f28bcf25620e7a03ac31901b202fc06c80e1239e214419281b500ea1a8c18c837f01de2cfa070c0d906320c947c680e081b301d418c927106420c9413b828b26121fc407586a30802513c06c813300fe480a075cb2114422c944fd82bb16a501d61908319064a09dc075807505160a2498487f123ae2eec5e985d50802513c56b959710361f2c2658b3b08020364ac2813480eb)) (q (ReplayFast.packedGroup 6 0xa404c829883375b3481790672836066c7a94171839a05c411f8281061e0734b5981cd02e208fc14095dd080a004c19a8133099e28fc2dc8394880b07340b8823f050209cc59f841906224c043b2432f8d2e007a140c6eb233209b6632864b033d08fe0b8823f009619340d9826c82e30cbc20c8273167e1084140831102e210143b2428184e62cfc20c823f009619344ee84c7072e0a04193442188420c3c9204421839a5aca20dc6770cb910660e696b3003a11f21fdc5b908e60fea20acedf2ff22882178c21505e1104e3308af688230a9c367440d8d3608fa205c0790185101e14480c288031b0c26a839487f74b2c193411789ce1edc3dc87130e12514408b41998332415a14bcec310423dfa020c681052e238c020880487d72bc4be343e18a060f8444c898a87c3140c6bc43d58be200821e6c1fd09a90f0e32086490d710ec62178199032e3b521d4d0dd1f310e9e8669033032e45721d1c43714510cce1998a20808b184c022408f8c26023a036c61300d90066ada80188097012c00c439d8c2610621cdc3c300310e561d1801886db0db400c40c981920062110c2210031005e309801683eb07d400c40e981d20062000c0010031086610c801882cb059400c41618c260582089c113003109b6136801884df09bc00c400f801e006200ec01d00310df6bcf801886e311e400c436f8836006218fc31f003103960728018816f02dc00c43698c265d2a175c2eb00310d8693a801886b7492400c43579172006219ec33d00310d5655e801881bb037400c4351a076006209ec13d00310d2e30996568693184c25b43419fd20062198cd9b00310cbe8e8801886570d6c00c432793060062192c61318650c161a4801885f3184c60640eb81d60062177c93d00310bb6309961685c3184ca8142cf860a0062162c55100310b0e2268018857b184c3eb425b84b60062126c24d00310aee98a801885635d7400c4291a6560062145d4b700310a269268018850f5c8400c427fadc6006213ac61323590496092801884e7577c00c42679b96006212cc61328c1095ea35801884a351f400c424f8c2648ea035c06b0031091635d8018847f492c00c42358c261662118c5730031089e2c380188447161400c421b8b060062103c57d003108162bd8018840715e400c41ff8c5200620fec623003107ce30e801883cf182400c41cd8c0e00620dfc605003106e62f48018836b179c00c417d8b1e00620bbc58d003105b6208801882b7103400c414f8c26164209ac415003104c620580188223104c00c41098c560062083c4e1170d0416356832a81f7199417740f3898a027a075d62103e500f6350803c81d306e407940e18b9605f206ec04b1ecd0366114839481a70b84176409b8736026a066c5ed17b9025e269899a808b1b140db806c803300645c740418d7a1bc41f587f8803300645eb8045146a2f5c0208bd509c219ac996881b102649f48d1925d179615d443a404597aa010427085070cd62f4cbcc867b04621eec785401997aa0104270804517a6475c004830f164200640478177173e2df49db80110f3a115c3788575272a2f0a047c491017a253200cc04517a600241878b2123ae05dc13f8bd500122eb45be92890f621d0c8eb81770c060c0c00c884b0aea168c9298456808b01145ea80410a0e5e64335808f16fa13e421593732dfe052a047cbd5039a0102022c6a30082141c23e9799019a2c8434d830f008a4e8c1e98b7d011e5aaa022c0cd16421a6c35180410a0e11f45ea84e1173e011433f85072f321e743df8805094a1444289962d023e06541f681a7032e0b8c6c8837122aa0b6c04b84bf29f101165ea804109c20112066cbd5008213845cf93b7008a1e7203ac425299d018e25084a307c101060208bd7019a2e7c342842500c60f4c0698bd50cd60c3406c881910261e7c8d1807481b32f54a158a3480eb0be492e82951dd2115a036c2f70d2a0c341948075050e0a240ff83d500da10a2069c0cd00822e7c2128bd716421a1c5ea866b0d7a4fe4412879f28222f4c56a9413126a0362031c04117ae2f5456a95f5146901060668bb917aa034c06e8bad046a018c27a84eb006246acbb485af06d2115c5be835722fe1394020839704e64cdc1e9827f1e8903760668b9e81a703345cf8bb917aa136c04080cd16fa0c4418781b725ce0f4c59087af04fe180c34681230f3e4bc424b83ed09021232054d5f9233a07fc489860d0151033606980dd084e2f5426d8bb9019a2f5c2d08bd309325e545be867501f503762278bb917aa2eb4bc584eb057a13ccb1784e508864cdc13f8f5481a703745ea84db1642033406992e70f66207441493cf16164f6453240dd9772071c5d640d3819a2f549e08c44819b2ee427b9609235603340e38bd5151e2eb422b8b7d09b64b9c1c9853d0f622cbc51a40cd92c62ee205fcf81058a4512054d375005600c432394eb0b7609d2047d41b01ad016e1b7913321d20a847d640558632015202bcc9b14c61d646364053ae4a485a025c04b06320a2c14883250186087a025c02302f6012c1b0828b180e573423f404b80460c940f34015847e3fc2004c08124e24a6c3478be3002a012c004811b1d762aac63d805d05ee2d240548baa80131a3c5f1927100aa015cb89804b002a4f5c040970300120c9ca0d82fb07fe) (ReplayFast.packedGroup 6 0x5c4993837e80c717cc75d85d50cda57d44d2937f2bee0f4c18186851e1201740318b16813b02742a18257033a14e204ecbff013a02cc0c985288167084c1d58e76813b065c0c78e3a80df11f40a5806f0a4a147c8cb809182e602745c9406faaee11f4917823f0122090c03782592c8d024604880b328d2009cb1292ea84b300ac83f80b319e908fe0a58519079606240c59145047e09641fa8ad884870f7c1214257a1423a1c1d590a4817f02fc46f42439d5e052a11fd1771d7a0eac8c74171843e05c484b4225884e134c2564205970e2e241218b7083ff17549129595174107d60c8904e83e32f740eec14b03ba07645c082a3176223ec5c941dd82960a8c0a58bbd17024aec3bf87eb245228e2054c30d0151076627a8100839f0c340db81e7001e012c08b970505e6049429a835707160d42077d58901de454a0e3c1b907b5070e78c824721a9069603284fc83470e2488740ed88d203b20cdc3892fb10656370800882ff073c01940ef81de0be20accbe707f20fdc1e0893717d104fe52d8ab516021ce4651413b83720a22032c0652d7604fc09d8b3f0132046c00483172b5d04ee09f813b0976026408d83ed00ca056444a4171aabe4bfa0acc4bb030219345288fd0827f019409f814982de112209fc3ed00ca13b404c811b112a2cfc03284ed0132046c1f6844902f229440ba885123ae5a7499b88af2d6e0894201413b80ca5bfc03283ed09da5774326817914a21b8a032c0650131045e025832881cf08640b240e189e60402042c4f70236002a026c211010901260db810109e613ac08b955f00920e44162804d031a0384aaf818d0d8a0efc1aa404d820213cc08b955f023e0124073804d0d8a141c0b184c324825f940bc8f611b56012c0078329043a3c2418182d105a61b64742865f104620a4378871f034a068c0d687290e960a0c14280b910862e0208bc04909d60b14073804d020213cc258899325d622bc0008f090db2208c3788091087636ac45780012d6e4bac2838175080604fc2208117076604145c9404989d6039c08084f30a3e01243af92eb115e0a4c0bc843b075a052a073c1b709d60404279813b01ce0e441af8365022204d484b831f0c9504ee13181b70d8a0fec07383550721039e0db8101288e13cc0249227245e0e2c992972d00d101260db8001219a040427986c50a0e147c251812f07f656841d3903301ce04ec10d96a504320122082c2a70d9101360058b95020213cc02695770716147c24081b709d6002c283804b020a12ac917813702b2054c0a48171069e05fca34964882ff100c22290af216a065479f4171836a08c4203840325d60a4c21e817908760eb45f58b5f204230520a4c04b009222bca568553080d041608084f32aee0e2c28f81b709d61b14283821b000204141a790cd2696012604490cd231a450c8199175042a01247e1404d836e13ac29b81ff0292022427581b70a6e04441f682c5020213cc28381710d46019c1018001228608f402690cd078a464a0b8c00b17ba052c08084f300165b8440c87bb174a38845ed4149820213d45ca412f915e50140f840d5a2e2419c75c80d5231104060db810109d605fcaff928f029214cc2988499093619dc09781f503b2096a097c10109d614c49478149038e05fc24c92f30cee11ec2998387057a5722083c11b002d04062758101029200a406080e30a65040622e8149005a58949c840f3a362041c40a40dd88d20e2411a40d388ba4cdc7c0409f97b2175420e8bae801706dc005409d82e613645d84093840e0814034400b8516020404c81cd0d86027c06986df013a03cc0c69447009609fc00e83170562024c432800b1159024e16280b3012600ac0138a0f036a10d420d400b839a012c158827f01a6141c28f886501ba0ff475f8ef31dd63d7c30896a5042a3b148238373088a002a079c0810622007413f809f01a60a2c0e680f306ca4c0448580c3018a0e2c06e807900560cbc2cb40f38516557c04e92ea8023115c0088a92813b020404f86c30132034c0808537052241fc079835506220272080c0990102027c36f80d3039a1b0c28f8179025e3abc080412fa0fe512412b89508203027c069817906fa052a04fc28b013210341f293ad013e04bc08097a708b904be20683e5013e056414593ad235609cc0e6801300964c441c5840b06dd027e04f828b081a0f949d68013235609cc040804b2622548c67a92270a4a0cf204fc28701321b0c83f931102f614cc04e809f06a9026604c81b7013213d4988804b23560b0c1b6828b039a0acc1f2838b275a489c255835102b21494980852108d657fc0ee8eb302f20e0c2228b5d075e35f204cc1cd0d8610640b884f90132130c26284bf04fe00749208b3f02de05e444a95cf033606e454d8331025e070c2af86df0cba155c33b41c3803a012cb5b8a4b0a165fe20cdc01d167e22bc55896b6813302640cd82670c9a11220cdc17104fe13e404c86c3009607340dc81090712215418d819a80232e8c59280111701066eb4e92ea813309fc0b884f9083202640cd81b501ba100451f822701da111a04cc04b0132099c02e864d036606142669717064d066e00e8677167e09fc36186df062229f40cd8c7118462fb455184132576497c986409982e213e413f94c90132070c9754099803a09fcb9580c10186))) (q (q (ReplayFast.packedGroup 6 0x6e4084401f8012002c04c84fd0012002c23e80712329002602a8173003e0024040830f06224cdc062839d004e02149068f80801300bc59f802f00aa007c05a8a2f00120c5c8eb80610cea04fc80a865f17120c0c1e985f704f2502c3a086f50de21fd4367861909b601940ee402fa062015400f8173288e00bc00491d7062e0c3c027402f80aa007c0b9802f00a201bc11795cf01c610c484b406fa06200bc037817300a201f427e889500aa007c0b9817b09da2ffc0a5833b0fc101f602a801f02e6143406b817b062609b2037c06507ee028c5c0405180aa007c0b9830f06224cdc32593011f0206947ad402f80aa007ca23903102e600bc18b830f0622013e99b890b2602030c0628e7f00f201dc01381db025a10540c7804e805f40c4b5c810f0baa041440e86f31026491440c8795054e027c0b8844b018253345138ac916e216f4bcc92fd24ce4fa407d91a716f20fb40c98339071a17ac8709154805b5e64037401f82e61b0c00f808124e20174760821f11ae00d4bf284f904d6055200fc311061e05cc047808902d601440ec807d0236041c016802f02c21b8436f936507da007c4e38021002101f6283831102d60c3c1e9827901fe2882028c08f00a22cfa02cc07f00fa08d2017c02f20fe171a016c02d1d02171a028d031011e0224188830f02e6032c07c80dd166640c4188830f247e01441f6808b18c6414c087405185aa0c4418b8173112a2d1c02c818902f6062c10a8f6100a24bac73f8e7908de0644861936701be04045c040ddae26037444a805902f64b3c12383d281f340c40b9860b0dc203743b240cb853a01940479031062205ac18781730da6032c4e3802103e25a7424996b6819701940478089019640c4188816b061e05cc361860b0d2e46ac2bb820125d60a4cb5b8179098a56242439799155a005452240cb82e6053c192860b0d2e032c03296b3037a0a4c1c4910481970d2c188830f02e619dc30a80cb1e5622ba047c311061e0c5c0b980610cea1ac409783e3011e081407c817b112a08bc96e821d0c2a22ba07cc311062e018433a86b1025e0c3c1f1808f040a52bc3478173011218540cd8765112a4bac1fe8b471cfe06540c4818b09e211bc10a8f6107a203c41d081a3025a0e7c01797132af23a2c07c41a3968e085412794ed006255e416a80f99cf203e4ac7419b861e0c5c03086b1025e0f8c188867502e61b0c117958908d2068c0cd81bb0c160ef41e485cf1e764172102d015027e2e245bb884b14a607761e98c850e722bf2097c12f02f20772097c12f03bb0c5c03086750d1e05cc97581bd86220c3c09982e10c1608020ddccf524024baa097c31700c219d4a578311061e0c0c0b9924102f604bc0ec8065115e06ec00a8a2909c228e20ddd015145e0f4c2fb82790c321fac39f93bb16ed04be18b80610d6219d4a5781751cda05cc1879241256a05ec730831120fe3a04abc93651dae04bc283810702c20654ab9832f0336082420a8af5055104be1c096b7025e142c20a40618d1e018408d86b880e301c459f4173863605cc0d981b7030a05bc0dd941b25924c248e695d709f906ee0b7818524e205cc0d782c12a8206ec3f888510b8213340aa41bb82de49c40b983ff09f24c240aa417382de0c6c988979d0b2a506c1ff4171889619845c38b7509165e5a0aac08100122cfc04f8155021e5e641e986610409055604f8b3f08ae043c22587e68147027c22583d916e6028c5ba410f9702027c5c991bf1761040615385d5089604049bb84108203027c28383d3040a03ec5ba40ff855a045415b808b083e3be2060c14b03ba1984bf0881d0de6204c922881b0e8613741fc81bb299a14540c981910546502c513406f842a123c28588571da63f5c7ce8c671ce9018e75d80c100c64eb4603806f037a0e6418687e080df018cb12888b00dd018e0378ebb0182018c22e8f811cb25e9c087810d102101be0608ebb245e2afc23e80c100c63aec0a98c072baa237c12e806e8183018c08d850480c7046c031850300c655dc75d86c501fe0304080805d106e004a080c0630ed6259c0808ebb01823e02080c0630236140a060c0630ed6059c06080631d76301c08d8154802b10ec0448239002a5fe207fc06308f902ce56b805d06062b644e98ada80c755dc08080630236120405980ff15ae05cc0b889d315b105c60b88b0e82e72b5c40288030de2468c6ab8359161d040603181011d76046c0b99577016608fc32a8088847f0c648e7837e82e717cc03184811e121b5441288230f761bc40b982e32b2e2f640e8c6670d5105ce03180b32b2e011a031c173047e55dc33681d1116a018c3428a2a83a33aec0b9823f0cda1af4362811b090228ec5ca8ba51706095c5e482430a7607440368955164e01d494f4257884a15d481084568487046c51d83d3047e1ce45e4423f82e6046c56d819d959a1a1445a866b159505ce08d82bf1d761b14240817300da06745928b93180a2e8a109d4df2faa2d2a0cec11b17b905ce5ee8047974628e45c0804707a502ce08084eb0236120405993ad011605cc0ce8213196e0b9464142138ef220943dd88e317b106760b984eb020202cc59241738baa041440991a302e617cc0ff41738baa041440c87bb09d60404059808b023612045ed88e3164d05c657d867f1e1502ce75d830d0652) (ReplayFast.packedGroup 6 0x5e422e89dd0156049a00ac00901be0144234822f05c60c0405f95cf20061172004c00900060144362814f010e034c00c80ab0986573c2768469045e00441808317082e27d4760846f059200d433b8d490242008c044962105f603f406581948013000c02886c5029e059c04380d30032130c1cb84ed00ba05e40048105002a17ac1ee83430aae083200ac003010e0174004810500a2053cae781791b561b140698019015605d47b0821d098613b423480110cee078c00a82d32d6e22bc201802d0e910026001814f010e05d402e805101a6006405595cf09da08bc186800925ba007cb5b88af080611045c94015810e0174001814f02f2008c02895cf045e05ac56b830d003e4b7400a8a6681a713b400883d713b9021e045800280a3000c0288087011705bc0a7408780a2004406f818502ba0d4a028c0110006014427680df051a1d92028c01100a21eb2001d5890022052c1fc80030b62463426f8b9280a3006400880ab1129000e008814b07f256242eb80030482061486180511eb6418c0c88193231e3d348a98023031600641348265061a0c5c10e8eb508e211bc7428571011644f404394b9003e0f3c11b81f108ae0e3c7fd4051837a12fc8c74003830a134400880d302960564ac490c300a206a40d58023240205ec14680891f6e418c3b2918902d603dc00c9799091e121caf883d308de066c38a835d04f6000c8bc41bd81be463a069c01109da037c867828d0eca4c047ac819102f641b2028c0d300a23d6a065c4e1019506ee06084e100e102ce00782ff049a55fc0d988948013002405941a58012302a0acc00902b1068e00483e083370024553419580120d2202bc00900ad063e00489fc82e700241d2417180120e6a056c0090159055600483c6829f0024b67413f80121c62098c00905d5033600480cc81a30024068412f80122c32096c0091fb50466004811882370024657410f8012481a083c00912a904160048314820300245d240ff801231fa07dc009170503e60048bda81eb002428240e3801213fa06fc0090a0103760048b2681af00245d940cb80122b0a060c00917b902d60048aea814b002456d40a3801229a204fc00914c502660048bc8812b002461f408f80122ae2042c009192902060048b0680fb0024527407180122e52037c009184d01960048c6c80a30024a22404f8096010400f801115ae013c186970500a2052c09d816d026209bc04a88550b960d6a028d36f1591013e00f808b0083004400f8025001e286c020814b304e204c8d193f515890106004804b0112091410d86a3048204eca57816d02622154167824d00ce446409b82f1228a438c28082392d9e05e47534025803e286c008801f004a115c020925c804b0094020c8270f963b6456440258be617549fa9225298e493c181862d1086206c3e58ac500362b3200fc0110cda007c2f180252bee46cc40991a324ba115c02084e100aa013c4d2922506062c542f991b310361f2c2f1805080ab46cc40991a324ba115c40d87cb24fa178c037830d00ca17cc00d81fe808346cc40991a324ba115c40d87cb24fa19b42f195f700820154032406f96265604591406584624fdc4308061ab022de202ad25d08ae151449b85f303fe0c0c00d8b22808346cc40991a324ba115c40d87cb0cda178cafb804f0f2615142f98303008201462de801b0aea2e6a020ced9162500960048b83001200441dd80610296004400f85e30082009440a83ed0275010600489250022007c8d9881b0f96178c02088190f7649f433681a9035601542b1979707e601445ed86a527ee19f45e4823108ad01560048011035606a4492801f2366206c3e585e30082143c5ca9799091201545ed40618012004400f91b310361f2c2f180410ef619b427183ef076e4dcc44483b503520dd40308bdb2f322e52030c0a52366206c3bd85e30772015602885f520a5014600489290482003c10d8955179202247e682a4809f49741018456803f013c186801e809f00240088a27147617fc00f804f1036204c3e591a32b024b6492e8a371456115c00785d50035013e9318a28808309dc265804a80270104759817b002501060b781850ca5007e0048a3b1442289c9e788230de2004400f9342805f00245214027801228ea00fc4e114510066004850280232b445de80110b7a28ba008cbbd00222cfc00785d500322b4433686c91026468c5da857508ae1a0cb78401d90820f4a008c011167d00660048bbe80232ef45da8009177e002458d821b15a219b468595e08017138cbd893b48013002413f8027003e00240058099003a4b145d88011089e0064984830315262c945ec8b93170228e4bcc84d30cca5a9c1c980b90c0608b45e680f50f621d0c3c2979304a64aec0f482aa8023007c0048099001613f498891ab0021009e004800b004d007e004800b003e009e00e8b3e803f002400e801f00120264225800b054e009c13f808b16fe2dc45899799084e0102013c01f001202645ba401f80120264005801f0d32009c330802f170e5e649b9814b037200240058099170e5e64225827f04ce0e5404583ed0a222c6421187c0805f0024133802f0576026422583d30fc628a2017c00900165e64425877d0ba20fb41ca4027803e1a6400481cd01322ebc5c892890f621e1402582bb07a64aec9d7814b07da)) (q (ReplayFast.packedGroup 6 0xc025814f0276573c0b682b88013000c10d4005801e000e00180050181000e0028027000a0694be3881b0f960074002800301ae00142ea8071109603ea001c00301c2001400440038042005400b81b70006072c00285d50d7a0114031810702c2040400d86cf103620644098785014a03ec06e81230d1a008cb4e80711a9a01d2011c06302960da4039813320563534228401b800a069200ac017036e000c0e5800500360084022806302c2008cb4e8409081e069416f95af089205d442e8139073e162c03881010236041c35e8119084a1f143e380150149008e002814b09ca01c2010c021002d006e0028026802f004400285d50036005c1fc814b00461b3440c8795034a00940a784ed02f204041ef83392d1e01c2012c01100c6038c05681850ec9008e008801707ee001400884e100dd005e00d80630022008c00b84d10032143200bc011000a175400b401b802200142ea83ed0046006c0a584e3002d008e03180110baa000c0d3816f06460614ad7818f01e5006e1f68063002200142ea801b00c60044276801913b9006e07189dd09a2005e366881d0de601c48de81008013007c05240058036005c2838003000a002422940058036005c0028507170a489441186f10baa0e8c8d98aca8013010407e400580120c0c00d8017000a114c5c380090606005ca6388270f96008c012802d2952052a016c0030cea13b4b30831c804b006c0048303298e208c37883ea8047002400b801b0a0e000c020810480130094004801b0baa005c0028b8726c6204c8d180fd298d002600d801700460022012c01b002e008e28380248013008c00b80fd298e208c378801b085600b41fb8008805b069c00b80fd003617cca1184e30292052a011c0170036000c05e80fd13ea151200dc0170036531c41387cb17025d242ec8a388037005c1818a8d156e008c5d1801b0ede28e40168b810bb2557422b401b8be6000c3f7882524ba115c2ba9015003500b656c80030aea2f1c9fb8a388047005c91288250f3e1a140018ab70d2a2a3418180230d7e2b645c984a5084a19cc08f82db17ca0a54b2784568047000c17b8ab7062e008c001801705ee141c07784ed029e00b4abf8e2e805b000c17b93512b9e0c8c7604023800a2ec200bc011036e008c031816107da005c2f99053033900860db800303960082011c017000606dc00285f3093203840b08acf07da414a00bc003000a17cc56c8bb10d8a03845d18b81002e2adc109882724fa1f6451c87ff27ee115c2ba8bc6802f000c0db806d008d00160028b81000a28e42ec8b93002e00441fb839307ce0f4c00285f32f5a09c425782250d0608ac13b8303051e2ada00bc4b1036e008c03180f5002d008e0018693093200b435c83c30cea00140118b92805b00b4001800505ee2e4c56c80db164900b60028b93000606dc24c81610d2613640a5840f0812019c35c83c30cea008e2138003036e00142f98ad914722f1c29d873904160f4c0368b24800b12c42f980030baa0014bfd8c8b1096134400881b7004212640b083ed20a62b2a010c1b700c603d42984009ab2e2b22002cb710baa17cc9c195a929a2201c343868306060c2c1e987ed08ae2dcc00d8b128007000c0048023056a0012004c0230042000c2f980050baa5f1c40d88130f96468c254922500122c8c5d0830300363a92011c2a70009008600282a707a6000c002830b113a0026a638003814a000c07c8005054e5f1c40c87bb01ba238c038848502e5000e07c80050cc25f1c40992450012000c01080d700e24a2407d402181c2018c63181b702c20fb40104009800a03e4004814b0cc25f1c40d87cb14ba03ea004c0f9000a0a9cbe3881b24fa00240528027002b4fdc04c40098bd6000c18684ef036e00240708015240204a40958033005a00c4011907f03ae11bcac1819e802b17ac186803505ea2f9400a40358006038418681b7006a592c84b4035800613bc18681b706f205e401a93252f4e573c03c810d07be501c13a4035861a06dc76040338d420384277830d036e4804094812b005a05a4019818d03f2083c19081de805b13bc0db80af2dee063409c97a903ed00260018005061a0a9c2f584ef01521ff4011802d00120052016c063036e0bcc17a81c9027203d414d4023acc219146a4401589f60b5c10b82ec801313bc2f580a92f8e20643cf881b0fb206dcaaf8009002a02bcb7b818d07da058c0b383d500ad0056186811f03060b640f2967b00ca5a6c07f4009821e5f1c40c87bb10361f2c27785d5036e193433c9691021e0c3427780f5072e5684266845500ee4c94a539620800b03045ec8a390bb25c4441388250f962524b9e87bb04fa000c002830b156e045433d86a515b20cfc1738921123a0c24546830302161cdc5c99711104e1f2c3ec882315b2045419f82e70bb217cc7108ba301c2006c5d884572c3259ec0e081ea800b176433d80050be6000ca7d8827104a1f2c3dd8b930cca2214b9e833f092a210471083770902002417181b70a0e247449083d317460dec186846d003600f402c811c80132b64af98b24800b000c277814b09d617cc5ec8bb11f462e4a001c051000608bc07640038012037c72c805100060e8400890cf0352005402e9145043a0854011906d03223d64a238855000a3af41b5859a804708bc00895cf02f6) (q (ReplayFast.packedGroup 6 0xd348fc95c5030e05e41d08019003e051c76480170016000c0db804b07fa06b43948775217a017a00fc00b002e000c1d0815b0276004c268804b05622944a9181b702f2061c1a695c5037e47e400c800f10a63c7480d814525560a5c1748b7e8033002c0018017036e012c01b8143054200644298f1d20363bf441090748033005c00580030542050c0db804b07fa06b43948775003243c400ec01700065b9a00cd04903223c52009c00b0006005c0db804b002613bc0ad813b056206fc528834d2a46061cae291f91e860ff47c283d119023ddc777805b1bb9004e001800b0092000c005814b036e004c1138701022e007433686cf1036204c93e91a300320c34199801f004e4f3c513401f801e482c04c806117890066001814b0026089c380801d003e482c04c80191751007e001800b036e052c00982270e0200743368207022e0c0c01386c708ad007600580030182089c10381b7022e0c0c51c8bc7003a115a00cc003001606dc33686cf1026468c08b8303001e0f4c77f895d16fd004e0058003003e06dc0118535071600840c58189009600640da8289004a5dec06280f10026054c03440258ab241ba011c00b000606dc010818b031205ec025808909d6007c14f851906c205c407a8023004a00640da822304620cac07880c500565dec1b188b28033000c005817109d600640a540258016000c0db80f5004624ec22783611ec2012c7418341064e052c08b95932a823f24166802500f603c4062802b00520d1c7e78e6f005e37ec2c088c7002e030470a8ddd0cf62754446970f133d00be00b800301a9009600180cf01860cac19b80a1295e05fa011d66300150086001800b003e06dc08b800f009614dc24080210046009406183d3001e052c017803501825c9435f803314722e0441185e5045a0e3c05c83f0806b000c339814b001e1784367881910261e7c8d18033019a040407d823107d100ce78493f2805f2e4c2f083d317225bf403840258006002c02581b7001e045c00f802100460092016c00b036e009691785368047002c0018537071614cc0a580e108c6119408280230b6616fc17780250c8e155c16e94f300523a040629046804b5dec06280391159008e001846308c204f41a881090ae219dc2db82cb0f990086001800b036e007c29b838b0a66045c007804b03ce0a24186813d06a216dc432802101c2118423186770ae21f3413290ed115900860058003036e14cc02480f4803f000c00581b7009604d40f981fd024a007c128851f02a60c1c7d4401f8016000c092814b036e045c181800f003e13ac28d803b0312073c42e817102520304b928bb11e124cc45c9401f9caa002c00181b7024a045c00f814d02ea000c1e688ac803f002c0018017009606dc0fe81f313c607ec2988125026e044409a811710ba33d4992891703c203840069241038a097c1b08eef1cda32041d48233035a00c43949573068e1d2c7a182831bba074c0e18e97054244ca007c003001606dc10c80b701ca0914007817d01d2059400f81f303fa01ac09289e3079a008442e924119e90086005800301d200040db920102ea22b200fc0030016005c00080e90096086410d94af1dde1a8c101823d016e51dc0be800f048a03940db8113010652b435886ad02060cb40638f851eee320480f845b1bb9007646186d680372f1cb2c8b9280332e4c62c8bb0802f141c0054015812a02041b38a308023198419f881f100a16749be400b8032005c00a800b16fe17fc1538ad7146e178c421949b10261a1c8d1805501a21b6a005c0030022005400580190cc2012c00d83290606502441186f10475006e00a80190cc20b8c00d85ff103d006e00a80190cc2289c42188190f760cfa00cc0150032198401388431036178c05280fb0022007c1e98e6b017208b40a5863301ae053c0dd96de8033005c07c400b8006005400c804f003e069c008800b0296222405a400b8006005400c804f0016178c0d3801102760fb48d8808b02a9006600183d30096004400a80890366030c0058181063605bc0c282fb0492085c27197fd025a052a005c0030016079c1e98a270172009c0d980c301fa0c6c79c400b800606cc0d781a7002e012c00a801100320fb4005814b060a081c1958a310036027c051935300f9006e00a88c91d49006600181090656024c0dc8a31029610e4005881307de468c752802e8017002c51b40178006005c00e832300060054008801d05fe0bf400c80b3060a052c271800f003604fc8ae401b862e007200cc01d05fa0bfc00c84ed01be1adc00d401980060064349801d05fe003c12284f1085605dc10186b70d661abc4b981d528520d8c942863c8033000c00e82ff2aee003c00c8003026600443b280c9020a068a00bc0170029007600182cf02ca00540078105002f007c02780a4802b000c025801501820044010801d002e0c0c5ec8b930cf6122c4c79709012d008600a8bb10006003c5928ad900060044060800f156e16b45c9401d802a2ec200dc00300221d944ee830509e1005e0608b8117620d145c9401595b2000c00a800f14722c940608017104a4f3c5c040178006086c3b78016802b00540608bd9164a0984bcc8b92802b00545ec80c1002225b45c94017a7ee2f1a00ac00301822f64008804b06065c1407e8b81002a052c52f8b92802b) (ReplayFast.packedGroup 5 0xc8d188130001000e0018013000a0054008800b12e100060048001002e10b400740038006080c00340098012001a005c303000e002c006800301cd001600280068003001c005800300010056003800b000602da003c007002e004400a800f2b2a2b5a00bc0210296001c0058013001a0044001800f01ca0a441538ad709021a4200ac0130bfe0042009c0071591004600380a4801f001c56c400d836e002a003c013062e000c00581b70026003c0af829100fe01dc09b82f502a2055c003803b06f24c940a580910abd001e0058003036e0a440a5825503fa07cc11481b10076012c36289e3062e06341108167001a157c0e28011068e00c41198241000e07b40cc8e5b032e397a003c85f002a005c11c83b11dfa0684003401794420c2401340158006005c2178239042201347fe8f048023004409f81ed075e07ba008c00b0006038413580eb23c6026c090400f8016000c00881b70262000c005800f00260044277814b009608a40928341060206dc00a830d05120d6c0da817b03160b1ca56809c802b0f4c5c9800b000628e4116801109de052c2759055002a4b142688b811762006c97382310f6259a422b40158016004427780210295004600580030096004c1148125064e06dc29b84810716036400c8011036a08c409e82890bde00740a58015003e00862f085e51471007e962800f003e415422b868317b2008c0108b808047004c17181d080431a0c40588030fb259a48d1878700a6092c1e9401f80260b8c007866d003e207c0108c9715760abc53040218d0620ea00fc00f2b2a2dfa00ec0030162071a00ac0030016003c00982e3045206dc092853709020e2c00c8011046206d4144804b027a17bc060812f01824b1407c802701f6035c1e984570cfa178c1c9822d0a7a1aaa008c00300160064007801304520c040db81250a6e0e2c02583712a36052c1ab801101820054bda8070802b0304042808f09ba0052008c00f003a004451b401d8006002c0098229009606dc092853707160dc40a58019001e00445d78bc5014e2f62008c013002217fc54f401180260b8c0078b8100222dfa00cc00b0006003c0098229036e049429b80d901c200b2009c00b0006004c00c8048802700640a58091002500660058003002e004c26881b700960e840ad813b056206fc528834d0162548c0bc81872b8a47e41fe8019003a214c01f8f1d20363c0c0a29039212a017c04688210f1204dc3878385008602ea00ec01d02823b1c0c88f6a803b002c00b8003036e012c1fe81ad0e521dd400f801d226d007e0fa8f288033002c00181b70096056c09d801309a20ac45289523037e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31871 : (runProg 6 (evenMask 217) (s31871,get4 s31871 0) p31871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31871 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7243,(R u1 Z5 1)⟩,⟨Z964,Z4694,Z964,Z964⟩,⟨Z2053,(R Z5678 u126 126),Z2053,Z2053⟩,⟨(R u53 Z2821 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4236,Z7415,(R u68 Z173 68)⟩,⟨Z1205,(R (R (R Z5224 u29 29) u93 93) u103 103),Z1205,Z1205⟩,⟨Z2242,(R Z5814 u126 126),Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6780,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4390 u29 29) u93 93),Z7613,(R u65 Z418 65)⟩,⟨(R Z1444 u90 90),(R (R Z5401 u90 90) u126 126),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6054,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4552 u103 103),(R (R Z7829 u64 64) u128 128),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u68 Z1857 68),(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2701 116),Z6294,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3682,Z7076,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7275 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5088 u29 29) u86 86) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2082,(R (R Z5712 u103 103) u106 106),Z2082,Z2082⟩,⟨Z2895,(R (R Z6600 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z225,(R (R Z4275 u90 90) u106 106),Z7453,Z225⟩,⟨Z1302,(R Z5270 u106 106),Z1302,Z1302⟩,⟨Z2285,Z5839,Z2285,Z2285⟩,⟨(R u121 Z3041 121),(R (R Z6828 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z4415 u29 29) u93 93) u126 126),Z7674,(R u15 Z500 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5427 u29 29) u93 93),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2487,Z6134,Z2487,Z2487⟩,⟨Z3467,Z6973,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4584 u106 106) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1924,(R (R Z5556 u29 29) u93 93),Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z6334,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3721,(R (R Z7127 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4145 u86 86) u103 103),Z7302,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R Z5137 u86 86),Z1129,Z1129⟩,⟨Z2149,(R (R Z5745 u103 103) u126 126),Z2149,Z2149⟩,⟨(R u121 Z2931 121),Z6674,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4316 u29 29) u93 93),(R Z7476 u47 47),(R (R Z329 u79 79) u103 103)⟩,⟨Z1370,(R Z5310 u126 126),Z1370,Z1370⟩,⟨Z2330,Z5918,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6885,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4492,(R (R Z7726 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1735,(R Z5465 u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6189,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3538,Z7017,Z3538,Z3538⟩⟩,⟨⟨(R u1 Z825 1),Z4617,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1955,(R (R Z5572 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u117 Z2744 117),Z6381,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3760,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4193,(R Z7385 u47 47),(R u4 Z157 4)⟩,⟨Z1167,(R Z5184 u86 86),Z1167,Z1167⟩,⟨Z2220,(R Z5768 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2947 57),Z6719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4358,Z7518,(R u68 Z366 68)⟩,⟨Z1393,(R (R Z5361 u90 90) u126 126),Z1393,Z1393⟩,⟨Z2360,Z6009,Z2360,Z2360⟩,⟨Z3257,Z6910,Z3257,Z3257⟩⟩,⟨⟨Z595,(R Z4524 u103 103),Z7797,Z595⟩,⟨(R Z1813 u103 103),(R (R Z5524 u29 29) u93 93),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2632,Z6245,Z2632,Z2632⟩,⟨Z3585,Z7048,Z3585,Z3585⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4658,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1984,(R Z5656 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3805,Z7195,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,Z7259,(R u1 Z10 1)⟩,⟨Z970,(R Z4704 u126 126),Z970,Z970⟩,⟨Z2067,Z5687,Z2067,Z2067⟩,⟨(R u117 Z2836 117),Z6510,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4245 u126 126),Z7425,(R u1 Z181 1)⟩,⟨(R u96 Z1216 96),(R (R Z5228 u29 29) u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2253,Z5819,Z2253,Z2253⟩,⟨(R u57 Z3013 57),Z6785,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4396 u29 29) u93 93),(R (R Z7626 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u15 Z1572 15),(R (R Z5410 u90 90) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2465,Z6074,Z2465,Z2465⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4560 u106 106),(R (R Z7836 u64 64) u128 128),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R (R Z5544 u29 29) u93 93) u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2706 116),Z6302,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3689,(R (R Z7081 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R (R Z7282 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R (R Z5105 u29 29) u86 86) u93 93) u106 106),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u57 Z2095 57),(R Z5722 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2904 116),Z6630,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4282 u90 90),Z7457,(R Z250 u14 14)⟩,⟨Z1312,Z5278,Z1312,Z1312⟩,⟨(R Z2291 u106 106),(R Z5848 u126 126),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3075 u64 64),Z6850,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z529,(R (R Z4419 u29 29) u93 93),(R (R Z7684 u64 64) u128 128),Z529⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5443 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2495,(R Z6158 u47 47),Z2495,Z2495⟩,⟨Z3472,Z6986,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z765 15),Z4590,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1935,(R (R Z5560 u29 29) u93 93),Z1935,Z1935⟩,⟨(R u53 Z2728 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,Z7145,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4152 u86 86) u106 106),Z7313,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,(R (R Z5150 u86 86) u106 106),Z1137,Z1137⟩,⟨Z2159,(R (R Z5752 u103 103) u126 126),Z2159,Z2159⟩,⟨(R u121 Z2935 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4326 u103 103),(R (R Z7482 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1377,(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103),Z1377,Z1377⟩,⟨Z2344,Z5969,Z2344,Z2344⟩,⟨(R (R Z3180 u30 30) u64 64),Z6895,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4502,(R Z7773 u47 47),(R u4 Z564 4)⟩,⟨Z1761,Z5477,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6210,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,Z7023,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),Z4626,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1964,(R (R Z5576 u29 29) u93 93),Z1964,Z1964⟩,⟨(R u117 Z2749 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3776,Z7179,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4206,(R Z7392 u47 47),(R u68 Z161 68)⟩,⟨Z1175,(R Z5191 u86 86),Z1175,Z1175⟩,⟨Z2225,(R Z5776 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4365,Z7548,(R u68 Z373 68)⟩,⟨Z1410,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1410,Z1410⟩,⟨Z2376,(R (R Z6025 u64 64) u128 128),Z2376,Z2376⟩,⟨(R Z3261 u128 128),Z6917,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4530 u103 103),Z7804,(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1817 u103 103),(R (R Z5528 u29 29) u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2645 116),Z6258,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3633,Z7056,Z3633,Z3633⟩⟩,⟨⟨Z935,Z4676,Z935,Z935⟩,⟨(R Z2001 u47 47),(R (R Z5661 u103 103) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2782 117),Z6465,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3823,(R Z7199 u47 47),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R (R Z7264 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z4724 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2072,Z5697,Z2072,Z2072⟩,⟨(R Z2857 u103 103),(R Z6524 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z206 65),Z4252,(R (R Z7433 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R (R Z5232 u29 29) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2264,Z5824,Z2264,Z2264⟩,⟨(R u121 Z3027 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z436,(R (R Z4402 u29 29) u93 93),(R (R Z7642 u64 64) u128 128),Z436⟩,⟨(R u96 Z1588 96),(R (R Z5419 u29 29) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6090 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3413,(R (R Z6945 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z707 15),(R Z4568 u106 106),(R Z7843 u47 47),(R u15 Z707 15)⟩,⟨(R u53 Z1879 53),(R (R (R Z5548 u29 29) u93 93) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2713 116),Z6308,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3696,(R (R Z7094 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3962,(R Z7287 u47 47),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5109 u29 29) u86 86) u93 93),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2126 121),(R Z5731 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),(R (R Z6649 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4297 u90 90),Z7464,(R u78 Z269 78)⟩,⟨Z1346,Z5285,Z1346,Z1346⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨(R u116 Z3092 116),(R Z6866 u47 47),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z543,(R Z4475 u106 106),Z7706,Z543⟩,⟨(R u65 Z1694 65),Z5453,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u128 128),Z6169,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3495,Z7003,Z3495,Z3495⟩⟩,⟨⟨(R u78 Z797 78),Z4604,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1943,(R (R (R Z5564 u29 29) u93 93) u126 126),Z1943,Z1943⟩,⟨(R u53 Z2736 53),Z6353,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3738,(R (R Z7157 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4166 u86 86),(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R Z5162 u86 86),Z1153,Z1153⟩,⟨Z2191,(R Z5760 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2939 121),(R (R Z6697 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4333,Z7490,(R u4 Z345 4)⟩,⟨Z1384,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1384,Z1384⟩,⟨Z2348,Z5977,Z2348,Z2348⟩,⟨(R (R Z3184 u30 30) u64 64),Z6901,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4510,(R Z7784 u47 47),(R u68 Z580 68)⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨Z2585,(R Z6221 u47 47),Z2585,Z2585⟩,⟨Z3564,(R Z7028 u47 47),Z3564,Z3564⟩⟩,⟨⟨Z882,Z4633,Z882,Z882⟩,⟨Z1968,(R (R Z5580 u29 29) u93 93),Z1968,Z1968⟩,⟨Z2753,Z6405,Z2753,Z2753⟩,⟨Z3783,Z7184,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4214 u106 106),Z7400,(R u68 Z165 68)⟩,⟨Z1179,(R (R Z5198 u90 90) u106 106),Z1179,Z1179⟩,⟨Z2234,(R (R Z5786 u106 106) u126 126),Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z6742,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z384,(R (R (R Z4377 u29 29) u93 93) u103 103),(R (R Z7556 u64 64) u128 128),Z384⟩,⟨(R Z1420 u32 32),(R (R Z5376 u90 90) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6034,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3331,Z6924,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z682 78),(R Z4537 u103 103),(R (R Z7811 u64 64) u128 128),(R u78 Z682 78)⟩,⟨(R u4 Z1827 4),(R (R (R (R Z5532 u29 29) u93 93) u103 103) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,Z6273,Z2665,Z2665⟩,⟨Z3642,(R (R Z7067 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z942,Z4682,Z942,Z942⟩,⟨Z2033,(R Z5665 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z6473,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3829,(R (R Z7214 u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R Z7269 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5059 u29 29) u86 86) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2078 u103 103),(R Z5707 u126 126),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2882 u52 52),Z6582,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4270 u90 90) u103 103),Z7439,(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),(R Z5263 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z5830 u126 126),Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R (R Z6817 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z464,(R (R Z4410 u29 29) u93 93),Z7663,Z464⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5423 u29 29) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2481,Z6110,Z2481,Z2481⟩,⟨Z3420,Z6955,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z713 15),(R Z4580 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1907 117),(R (R Z5552 u29 29) u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2717 116),Z6322,(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3713,Z7114,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4136 u29 29) u86 86) u93 93),Z7296,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),Z1088,Z1088⟩,⟨Z2138,(R (R Z5736 u103 103) u126 126),Z2138,Z2138⟩,⟨(R u57 Z2926 57),Z6658,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4309 u90 90),Z7470,(R u15 Z301 15)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨(R Z2321 u47 47),Z5874,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3101 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4484,Z7719,(R u4 Z548 4)⟩,⟨Z1712,(R Z5460 u103 103),Z1712,Z1712⟩,⟨Z2507,Z6177,Z2507,Z2507⟩,⟨Z3530,(R (R Z7008 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u96 Z803 96),Z4612,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1949,(R (R Z5568 u29 29) u93 93),Z1949,Z1949⟩,⟨(R u117 Z2740 117),Z6365,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3746,(R Z7164 u47 47),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4182 u86 86) u126 126),(R Z7367 u47 47),(R u4 Z145 4)⟩,⟨Z1161,(R Z5174 u86 86),Z1161,Z1161⟩,⟨(R Z2215 u47 47),(R Z5764 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4340,Z7504,(R u4 Z352 4)⟩,⟨Z1389,(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126),Z1389,Z1389⟩,⟨Z2353,Z5986,Z2353,Z2353⟩,⟨(R (R Z3234 u47 47) u64 64),Z6905,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4518 u103 103),(R (R Z7790 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1787,(R Z5508 u126 126),Z1787,Z1787⟩,⟨(R u116 Z2601 116),Z6233,(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3577,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z894,Z4645,Z894,Z894⟩,⟨Z1973,(R (R (R Z5584 u29 29) u93 93) u126 126),Z1973,Z1973⟩,⟨(R u53 Z2757 53),Z6430,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3789,Z7190,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4221,Z7407,(R u68 Z169 68)⟩,⟨Z1186,(R (R Z5208 u29 29) u93 93),Z1186,Z1186⟩,⟨Z2238,(R Z5805 u126 126),Z2238,Z2238⟩,⟨Z2999,(R Z6761 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4384 u29 29) u93 93) u106 106),(R (R Z7577 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1429,(R (R Z5381 u90 90) u106 106),Z1429,Z1429⟩,⟨Z2439,Z6042,Z2439,Z2439⟩,⟨Z3351,(R Z6929 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4545 u103 103) u126 126),(R (R Z7822 u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u68 Z1848 68),(R (R (R Z5536 u29 29) u93 93) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2697 116),(R Z6284 u47 47),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3671,Z7071,Z3671,Z3671⟩⟩,⟨⟨Z954,(R Z4688 u126 126),Z954,Z954⟩,⟨Z2044,(R Z5669 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2817 53),(R Z6482 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3835,(R (R Z7226 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z7245 u47 47),(R u1 Z7 1)⟩,⟨Z966,Z4698,Z966,Z966⟩,⟨Z2054,Z5680,Z2054,Z2054⟩,⟨(R u53 Z2822 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4237,Z7417,(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5225 u29 29) u93 93) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,(R Z5816 u126 126),Z2243,Z2243⟩,⟨(R u57 Z3010 57),Z6781,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4392 u29 29) u93 93),(R (R Z7617 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1553,(R Z5403 u90 90),Z1553,Z1553⟩,⟨(R (R Z2452 u79 79) u103 103),Z6057,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3359,Z6935,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z693 78),(R Z4553 u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u78 Z693 78)⟩,⟨(R u68 Z1859 68),(R (R (R Z5541 u29 29) u93 93) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2703 116),Z6298,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3683,Z7077,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7277 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5092 u86 86) u106 106),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2083,(R (R Z5714 u103 103) u106 106),Z2083,Z2083⟩,⟨(R u116 Z2897 116),(R (R Z6625 u64 64) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z228,(R Z4277 u90 90),Z7454,Z228⟩,⟨Z1308,(R Z5274 u106 106),Z1308,Z1308⟩,⟨Z2287,(R Z5841 u126 126),Z2287,Z2287⟩,⟨Z3052,Z6831,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4416 u29 29) u93 93) u126 126),(R (R Z7677 u64 64) u128 128),(R u15 Z512 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5428 u29 29) u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4585 u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1929,(R (R (R Z5557 u29 29) u93 93) u126 126),Z1929,Z1929⟩,⟨(R u53 Z2725 53),(R Z6338 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3722,Z7140,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4146 u86 86) u103 103),Z7303,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R (R Z5147 u86 86) u103 103),Z1132,Z1132⟩,⟨Z2151,(R Z5746 u103 103),Z2151,Z2151⟩,⟨(R u121 Z2932 121),(R Z6678 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4322,(R (R Z7478 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨Z1372,(R Z5312 u126 126),Z1372,Z1372⟩,⟨Z2334,Z5953,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6886,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4494,(R (R Z7729 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1744,(R Z5472 u106 106),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,Z7018,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z840 65),Z4622,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,(R (R Z5573 u29 29) u93 93),Z1961,Z1961⟩,⟨(R u117 Z2745 117),Z6382,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3762,Z7173,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4196,(R (R Z7387 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1169,(R Z5186 u86 86),Z1169,Z1169⟩,⟨Z2221,(R Z5769 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2948 57),Z6722,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4361 u126 126),(R (R Z7521 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1394,(R Z5362 u90 90),Z1394,Z1394⟩,⟨Z2362,Z6013,Z2362,Z2362⟩,⟨(R Z3258 u128 128),Z6913,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z599,(R Z4526 u103 103),Z7799,Z599⟩,⟨(R Z1814 u103 103),(R (R Z5525 u29 29) u93 93),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2634 u52 52),Z6246,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3586,(R Z7050 u47 47),Z3586,Z3586⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4660,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1990,(R Z5658 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z6449,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3806,Z7196,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,Z7260,(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z4714 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2068,Z5689,Z2068,Z2068⟩,⟨(R u117 Z2843 117),Z6513,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4246 u126 126),Z7428,(R u1 Z182 1)⟩,⟨(R u96 Z1217 96),(R (R Z5229 u29 29) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2254,(R Z5821 u126 126),Z2254,Z2254⟩,⟨(R u57 Z3014 57),Z6787,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4397 u29 29) u93 93),(R (R Z7629 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u15 Z1573 15),(R Z5414 u90 90),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2467,Z6078,Z2467,Z2467⟩,⟨Z3378,Z6941,Z3378,Z3378⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4562 u106 106),(R Z7837 u47 47),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R (R Z5545 u29 29) u93 93) u106 106),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2707 116),Z6304,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3690,Z7087,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3934 u106 106),Z7283,(R u65 Z30 65)⟩,⟨Z1023,(R (R (R Z5106 u29 29) u86 86) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z5726 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2909 u128 128),Z6634,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4284 u90 90),(R Z7458 u47 47),(R Z253 u14 14)⟩,⟨(R Z1313 u30 30),Z5281,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2292 u106 106),(R Z5852 u126 126),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3076 u52 52),(R Z6853 u47 47),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z535,(R (R Z4420 u29 29) u93 93),(R (R (R Z7686 u47 47) u64 64) u128 128),Z535⟩,⟨(R u1 Z1663 1),(R Z5444 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R (R Z6165 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3488,(R Z6989 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),Z4592,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1937,(R (R Z5561 u29 29) u93 93),Z1937,Z1937⟩,⟨(R u53 Z2729 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3733,(R (R Z7151 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4158 u86 86),(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1140,(R (R Z5154 u86 86) u106 106),Z1140,Z1140⟩,⟨Z2160,(R Z5757 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2936 121),(R Z6689 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4328 u103 103),(R Z7483 u47 47),(R u4 Z339 4)⟩,⟨Z1378,(R (R (R (R Z5330 u29 29) u90 90) u93 93) u106 106),Z1378,Z1378⟩,⟨Z2345,Z5970,Z2345,Z2345⟩,⟨(R (R Z3181 u30 30) u64 64),Z6897,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4504,(R (R Z7775 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R Z1762 u106 106),(R Z5479 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z6213,Z2560,Z2560⟩,⟨Z3548,(R Z7024 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),Z4628,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,(R (R Z5577 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u117 Z2750 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3778,Z7180,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4208,(R (R Z7394 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1176,(R (R Z5192 u86 86) u126 126),Z1176,Z1176⟩,⟨Z2228,(R (R Z5781 u106 106) u126 126),Z2228,Z2228⟩,⟨(R u57 Z2952 57),Z6733,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4368,(R Z7549 u47 47),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),(R (R Z5372 u90 90) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2378 78),(R (R Z6026 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3263,Z6920,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z679 78),(R Z4532 u103 103),(R Z7805 u47 47),(R u78 Z679 78)⟩,⟨Z1818,(R (R Z5529 u29 29) u93 93),Z1818,Z1818⟩,⟨(R u116 Z2646 116),Z6261,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3635,Z7057,Z3635,Z3635⟩⟩,⟨⟨Z938,Z4677,Z938,Z938⟩,⟨(R Z2003 u47 47),(R Z5662 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),Z6466,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3826,(R (R Z7201 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,Z7265,(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z4729 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2073,(R Z5700 u126 126),Z2073,Z2073⟩,⟨Z2859,(R (R Z6530 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z207 65),(R Z4254 u90 90),Z7436,(R u65 Z207 65)⟩,⟨(R Z1231 u86 86),(R (R (R Z5233 u29 29) u93 93) u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2267,(R Z5826 u126 126),Z2267,Z2267⟩,⟨(R u121 Z3028 121),Z6798,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z440,(R (R Z4406 u29 29) u93 93),(R Z7657 u47 47),Z440⟩,⟨Z1597,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1597,Z1597⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6092 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3415,Z6950,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z708 15),(R Z4570 u106 106),(R (R Z7845 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u53 Z1885 53),(R (R (R (R Z5549 u29 29) u93 93) u106 106) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2714 116),Z6317,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3708,Z7103,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3966 u126 126),(R (R Z7289 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5110 u29 29) u86 86) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5732 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4298 u90 90),(R Z7465 u47 47),(R Z277 u86 86)⟩,⟨Z1347,(R Z5290 u126 126),Z1347,Z1347⟩,⟨(R Z2316 u47 47),(R Z5862 u126 126),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u116 Z3093 116),(R (R Z6868 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4476 u106 106),Z7714,(R Z544 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5456 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),Z6170,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3498,Z7004,Z3498,Z3498⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4605,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1944,(R (R Z5565 u29 29) u93 93),Z1944,Z1944⟩,⟨(R u117 Z2737 117),Z6354,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3739,Z7159,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4170 u86 86),Z7362,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,(R Z5165 u86 86),Z1155,Z1155⟩,⟨Z2198,(R Z5761 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2940 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4336,Z7493,(R u4 Z346 4)⟩,⟨Z1386,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1386,Z1386⟩,⟨Z2349,Z5981,Z2349,Z2349⟩,⟨Z3211,Z6902,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),Z4512,(R (R Z7786 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R u116 Z2598 116),(R Z6222 u47 47),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3566,(R (R Z7030 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z885,Z4634,Z885,Z885⟩,⟨Z1969,(R (R Z5581 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u53 Z2754 53),Z6406,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3784,(R Z7185 u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4216 u106 106),Z7402,(R u68 Z166 68)⟩,⟨Z1180,(R Z5203 u90 90),Z1180,Z1180⟩,⟨Z2235,(R Z5787 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2956 57),Z6748,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,(R (R (R Z4378 u29 29) u93 93) u103 103),(R Z7558 u47 47),Z387⟩,⟨(R u96 Z1425 96),(R (R Z5377 u90 90) u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2428,Z6037,Z2428,Z2428⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z683 78),(R Z4538 u103 103),(R Z7812 u47 47),(R u78 Z683 78)⟩,⟨(R u4 Z1831 4),(R (R (R Z5533 u29 29) u93 93) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2693 116),Z6277,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3644,Z7068,Z3644,Z3644⟩⟩,⟨⟨Z944,Z4684,Z944,Z944⟩,⟨Z2035,(R Z5666 u106 106),Z2035,Z2035⟩,⟨(R u53 Z2808 53),Z6474,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3830,Z7216,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R (R Z7271 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5074 u29 29) u86 86) u90 90) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2079 u103 103),(R (R Z5708 u103 103) u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2883 u64 64),(R Z6592 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4272 u90 90) u103 103),Z7440,(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),(R (R Z5266 u103 103) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2275,Z5831,Z2275,Z2275⟩,⟨(R u121 Z3038 121),Z6821,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4412 u29 29) u93 93),(R (R Z7666 u64 64) u128 128),(R Z466 u14 14)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5424 u29 29) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2482,Z6112,Z2482,Z2482⟩,⟨Z3424,(R (R Z6958 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4581 u106 106) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1914 117),(R (R Z5553 u29 29) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2718 116),Z6324,(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3716,(R (R Z7117 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),Z7298,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),(R (R (R Z5114 u29 29) u86 86) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2140,(R Z5737 u103 103),Z2140,Z2140⟩,⟨(R u57 Z2928 57),(R Z6662 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,(R Z4310 u90 90),(R Z7471 u47 47),Z304⟩,⟨Z1363,Z5304,Z1363,Z1363⟩,⟨Z2322,Z5886,Z2322,Z2322⟩,⟨Z3105,(R (R Z6880 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z551 4),Z4486,(R Z7720 u47 47),(R u4 Z551 4)⟩,⟨Z1726,(R Z5461 u103 103),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6181,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z7010,Z3531,Z3531⟩⟩,⟨⟨(R u96 Z804 96),(R Z4613 u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1951,(R (R Z5569 u29 29) u93 93),Z1951,Z1951⟩,⟨(R u117 Z2741 117),Z6370,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R (R Z7166 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4186 u86 86),(R (R Z7369 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1163,(R (R Z5176 u86 86) u126 126),Z1163,Z1163⟩,⟨Z2216,(R Z5765 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z6714,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4344,Z7506,(R u4 Z353 4)⟩,⟨Z1390,(R (R (R Z5339 u29 29) u90 90) u93 93),Z1390,Z1390⟩,⟨Z2354,Z5993,Z2354,Z2354⟩,⟨(R (R Z3235 u47 47) u64 64),Z6906,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4520 u103 103),(R Z7791 u47 47),(R u68 Z589 68)⟩,⟨Z1788,(R (R (R Z5521 u29 29) u93 93) u103 103),Z1788,Z1788⟩,⟨(R u116 Z2602 116),Z6234,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3581,Z7037,Z3581,Z3581⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4648,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1974,(R (R Z5585 u29 29) u93 93),Z1974,Z1974⟩,⟨(R u53 Z2758 53),Z6433,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3791,Z7191,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4224,(R Z7408 u47 47),(R u68 Z170 68)⟩,⟨Z1189,Z5210,Z1189,Z1189⟩,⟨Z2239,Z5807,Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4385 u29 29) u93 93),(R (R Z7587 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1430,(R Z5389 u90 90),Z1430,Z1430⟩,⟨(R Z2448 u103 103),Z6044,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3352,(R (R Z6931 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z4546 u103 103) u126 126),(R Z7824 u47 47),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u68 Z1851 68),(R (R (R Z5537 u29 29) u93 93) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2698 116),(R (R Z6290 u64 64) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3675,Z7073,Z3675,Z3675⟩⟩,⟨⟨Z956,Z4689,Z956,Z956⟩,⟨Z2047,(R (R Z5670 u106 106) u126 126),Z2047,Z2047⟩,⟨(R u53 Z2818 53),(R Z6484 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3837,Z7229,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R (R Z7247 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z967,Z4700,Z967,Z967⟩,⟨Z2055,Z5683,Z2055,Z2055⟩,⟨(R u117 Z2833 117),Z6502,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4238,(R (R Z7422 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),(R (R Z5226 u29 29) u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2245,Z5817,Z2245,Z2245⟩,⟨(R u57 Z3011 57),Z6782,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4394 u29 29) u93 93),(R Z7620 u47 47),(R u65 Z422 65)⟩,⟨(R u15 Z1570 15),(R (R Z5406 u90 90) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6069,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3373,Z6937,Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4556 u106 106),Z7833,(R u94 (R u78 Z694 78) 94)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R (R Z5542 u29 29) u93 93) u106 106),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2704 116),Z6300,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3684,Z7078,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,Z7279,(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5103 u29 29) u86 86) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2086 57),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2898 116),(R (R Z6626 u64 64) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z244,(R Z4278 u90 90),Z7455,Z244⟩,⟨(R Z1310 u30 30),(R (R Z5275 u106 106) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2289 u106 106),Z5842,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3073 u52 52) u64 64),Z6833,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4417 u29 29) u93 93),(R Z7679 u47 47),Z517⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5429 u29 29) u93 93) u126 126),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2491,Z6150,Z2491,Z2491⟩,⟨Z3470,(R Z6979 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4586 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1931,(R (R Z5558 u29 29) u93 93),Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R Z6340 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3726,(R Z7142 u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4148 u86 86) u103 103),(R Z7304 u47 47),Z88⟩,⟨Z1134,(R (R Z5148 u86 86) u106 106),Z1134,Z1134⟩,⟨Z2154,(R Z5749 u103 103),Z2154,Z2154⟩,⟨(R u121 Z2933 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4324,Z7479,(R (R Z333 u79 79) u103 103)⟩,⟨Z1373,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1373,Z1373⟩,⟨Z2336,Z5961,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6889,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4496,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1750,Z5473,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6205,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3543,(R Z7019 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,(R (R Z5574 u29 29) u93 93),Z1962,Z1962⟩,⟨(R u117 Z2747 117),Z6386,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3763,Z7176,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4198 u29 29) u93 93),(R Z7389 u47 47),(R u68 Z159 68)⟩,⟨Z1172,(R Z5189 u86 86),Z1172,Z1172⟩,⟨Z2222,(R Z5770 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2949 57),Z6725,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4362 u126 126),(R Z7536 u47 47),(R u68 Z371 68)⟩,⟨Z1398,(R (R (R Z5363 u90 90) u103 103) u106 106),Z1398,Z1398⟩,⟨Z2365,Z6014,Z2365,Z2365⟩,⟨(R Z3259 u128 128),(R Z6914 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4528 u103 103),(R Z7800 u47 47),(R u78 Z632 78)⟩,⟨Z1815,(R (R Z5526 u29 29) u93 93),Z1815,Z1815⟩,⟨(R Z2635 u52 52),Z6249,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,(R (R Z7052 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z917,(R Z4668 u126 126),Z917,Z917⟩,⟨(R Z1998 u47 47),(R Z5659 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2763 53),Z6450,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3808,Z7197,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,Z7261,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4716 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2070,(R Z5691 u126 126),Z2070,Z2070⟩,⟨(R u117 Z2845 117),Z6514,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4247 u126 126),Z7430,(R u1 Z186 1)⟩,⟨Z1218,(R (R Z5230 u29 29) u93 93),Z1218,Z1218⟩,⟨Z2255,Z5822,Z2255,Z2255⟩,⟨(R u57 Z3015 57),Z6789,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4398 u29 29) u93 93),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u96 Z1584 96),(R Z5416 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2469,Z6081,Z2469,Z2469⟩,⟨Z3380,Z6942,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z700 78),(R Z4564 u106 106),(R (R Z7839 u64 64) u128 128),(R u78 Z700 78)⟩,⟨Z1871,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1871,Z1871⟩,⟨(R u116 Z2709 116),Z6305,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3691,Z7088,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3938,(R Z7284 u47 47),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5107 u29 29) u86 86) u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2123 121),(R Z5727 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6637,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4286 u90 90),(R (R Z7460 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1341,Z5282,Z1341,Z1341⟩,⟨Z2293,(R Z5855 u126 126),Z2293,Z2293⟩,⟨(R u116 Z3086 116),(R (R Z6855 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4470 u103 103),(R Z7702 u47 47),(R Z540 u79 79)⟩,⟨(R u65 Z1689 65),Z5449,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3489,(R (R Z6991 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4597,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1939,(R (R Z5562 u29 29) u93 93),Z1939,Z1939⟩,⟨(R u53 Z2731 53),Z6349,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3735,Z7154,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4160 u86 86),(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,(R (R (R Z5155 u86 86) u106 106) u126 126),Z1141,Z1141⟩,⟨Z2161,(R Z5758 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2937 121),(R Z6690 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4330 u106 106),(R (R Z7485 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1379,(R (R (R Z5331 u29 29) u90 90) u93 93),Z1379,Z1379⟩,⟨Z2346,Z5973,Z2346,Z2346⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6898 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4506 u126 126),Z7777,(R u68 Z574 68)⟩,⟨(R Z1763 u106 106),Z5480,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2581 u52 52),Z6217,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3550,(R (R Z7026 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z4630,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,(R (R Z5578 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6401,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3780,Z7182,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4209 u103 103),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1177,(R (R (R Z5194 u29 29) u90 90) u93 93),Z1177,Z1177⟩,⟨Z2230,(R Z5782 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z6734,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4374 u29 29) u93 93),Z7553,(R u68 Z378 68)⟩,⟨(R Z1417 u32 32),(R (R Z5373 u90 90) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u78 Z2383 78),(R (R Z6028 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3317,Z6921,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z680 78),(R Z4534 u103 103),(R (R Z7807 u64 64) u128 128),(R u78 Z680 78)⟩,⟨(R u4 Z1822 4),(R (R (R Z5530 u29 29) u93 93) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2649 116),Z6266,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3637,Z7062,Z3637,Z3637⟩⟩,⟨⟨Z940,Z4678,Z940,Z940⟩,⟨Z2030,(R Z5663 u106 106),Z2030,Z2030⟩,⟨(R (R Z2805 u86 86) u126 126),Z6469,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3827,Z7206,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7266,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z4730 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,Z5701,Z2076,Z2076⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4258 u29 29) u90 90) u93 93),Z7437,(R u65 Z208 65)⟩,⟨Z1235,(R (R Z5234 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2268,Z5827,Z2268,Z2268⟩,⟨(R u121 Z3029 121),Z6800,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4408 u29 29) u93 93),(R (R Z7659 u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z5421 u29 29) u93 93) u106 106),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6098 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3417,Z6952,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z710 15),(R Z4572 u106 106),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u117 Z1903 117),(R (R (R Z5550 u29 29) u93 93) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2715 116),Z6318,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3710,(R (R Z7106 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4122 u86 86),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,(R (R (R Z5111 u29 29) u86 86) u93 93),Z1077,Z1077⟩,⟨(R Z2131 u106 106),(R Z5733 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R Z4302 u90 90),(R (R Z7467 u64 64) u128 128),Z281⟩,⟨Z1349,(R Z5296 u126 126),Z1349,Z1349⟩,⟨(R Z2318 u47 47),(R Z5868 u126 126),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3094,(R (R Z6873 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z545 u79 79),Z4478,(R Z7715 u47 47),(R Z545 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5457 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),Z6173,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3503,Z7005,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z799 78),Z4606,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1945,(R (R Z5566 u29 29) u93 93),Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z6357,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3741,(R Z7160 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4174 u86 86),Z7364,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R (R Z5170 u86 86) u126 126),Z1158,Z1158⟩,⟨(R Z2210 u47 47),(R Z5762 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2941 121),(R (R Z6700 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4337,Z7497,(R u4 Z347 4)⟩,⟨Z1387,(R (R (R Z5336 u29 29) u90 90) u93 93),Z1387,Z1387⟩,⟨Z2350,Z5982,Z2350,Z2350⟩,⟨(R (R Z3232 u47 47) u64 64),Z6903,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4513 u103 103) u106 106),Z7787,(R u68 Z583 68)⟩,⟨Z1777,Z5502,Z1777,Z1777⟩,⟨(R u116 Z2599 116),(R Z6224 u47 47),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3568,(R Z7031 u47 47),Z3568,Z3568⟩⟩,⟨⟨Z887,(R Z4643 u126 126),Z887,Z887⟩,⟨Z1971,(R (R (R Z5582 u29 29) u93 93) u126 126),Z1971,Z1971⟩,⟨(R u53 Z2755 53),Z6422,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3786,(R (R Z7187 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4217,Z7404,(R u68 Z167 68)⟩,⟨Z1181,(R (R Z5206 u90 90) u126 126),Z1181,Z1181⟩,⟨Z2236,(R (R Z5788 u106 106) u126 126),Z2236,Z2236⟩,⟨(R u121 Z2974 121),Z6749,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4380 u29 29) u93 93) u103 103),(R (R Z7563 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1426 96),(R (R Z5379 u90 90) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2430,Z6038,Z2430,Z2430⟩,⟨Z3339,Z6927,Z3339,Z3339⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4542 u103 103),(R (R Z7814 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u4 Z1833 4),(R (R (R Z5534 u29 29) u93 93) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2694 116),Z6278,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3647,Z7069,Z3647,Z3647⟩⟩,⟨⟨Z945,(R Z4685 u126 126),Z945,Z945⟩,⟨Z2036,(R Z5667 u106 106),Z2036,Z2036⟩,⟨(R u53 Z2809 53),Z6478,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3832,Z7220,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7273,(R u65 Z23 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5076 u86 86) u90 90),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R Z2080 u103 103),(R (R Z5709 u103 103) u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u116 Z2891 116),(R (R Z6597 u64 64) u128 128),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4273 u90 90) u106 106),(R Z7441 u47 47),(R u65 Z218 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5268 u106 106),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2276,Z5834,Z2276,Z2276⟩,⟨(R u121 Z3039 121),Z6823,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4413 u29 29) u93 93) u126 126),(R Z7670 u47 47),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1638 96),(R (R Z5425 u29 29) u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2484,Z6122,Z2484,Z2484⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4582 u106 106) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1917 117),(R (R Z5554 u29 29) u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),Z6326,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3718,Z7123,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4143 u86 86),Z7299,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R Z5130 u86 86),Z1099,Z1099⟩,⟨Z2143,(R (R Z5741 u103 103) u126 126),Z2143,Z2143⟩,⟨(R u57 Z2929 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z310,(R Z4311 u90 90),(R (R Z7473 u64 64) u128 128),Z310⟩,⟨Z1364,(R Z5305 u126 126),Z1364,Z1364⟩,⟨Z2323,Z5898,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4488,(R (R Z7722 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1729,(R (R Z5462 u103 103) u126 126),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6185,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R Z7013 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z4614 u126 126),Z811,Z811⟩,⟨Z1952,(R (R (R Z5570 u29 29) u93 93) u126 126),Z1952,Z1952⟩,⟨(R u117 Z2742 117),Z6373,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3758,(R Z7167 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4189 u90 90),(R (R Z7376 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1165,(R Z5177 u86 86),Z1165,Z1165⟩,⟨Z2217,(R (R Z5766 u106 106) u126 126),Z2217,Z2217⟩,⟨(R u121 Z2945 121),Z6715,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4352,Z7508,(R u68 Z361 68)⟩,⟨Z1391,(R (R Z5352 u90 90) u103 103),Z1391,Z1391⟩,⟨Z2356,Z6001,Z2356,Z2356⟩,⟨(R Z3237 u47 47),Z6908,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4521 u103 103),(R (R Z7793 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1789,(R (R (R Z5522 u29 29) u93 93) u106 106),Z1789,Z1789⟩,⟨Z2611,Z6237,Z2611,Z2611⟩,⟨Z3582,Z7038,Z3582,Z3582⟩⟩,⟨⟨(R Z913 u86 86),Z4652,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1975,(R (R (R Z5586 u29 29) u93 93) u126 126),Z1975,Z1975⟩,⟨(R u53 Z2759 53),(R Z6440 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3801,Z7193,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4228,(R (R Z7410 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨Z2240,(R Z5809 u126 126),Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z6764,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4386 u29 29) u93 93),(R (R Z7604 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1438 96),(R Z5390 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6045,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3353,Z6932,Z3353,Z3353⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z4548 u103 103) u126 126),(R (R Z7826 u64 64) u128 128),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u68 Z1853 68),(R (R (R Z5538 u29 29) u93 93) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2699 116),(R (R Z6292 u64 64) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3677,Z7074,Z3677,Z3677⟩⟩,⟨⟨Z958,Z4690,Z958,Z958⟩,⟨Z2051,(R Z5671 u106 106),Z2051,Z2051⟩,⟨(R u53 Z2819 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3839,(R Z7235 u47 47),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,Z7257,(R u1 Z9 1)⟩,⟨Z968,(R Z4702 u126 126),Z968,Z968⟩,⟨Z2056,(R Z5685 u126 126),Z2056,Z2056⟩,⟨(R u117 Z2834 117),Z6505,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4244,Z7423,(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R (R Z5227 u29 29) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨(R u57 Z3012 57),Z6784,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4395 u29 29) u93 93),(R (R Z7622 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1571,(R Z5407 u90 90),Z1571,Z1571⟩,⟨Z2454,Z6073,Z2454,Z2454⟩,⟨Z3375,Z6938,Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4557 u106 106),(R Z7834 u47 47),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u68 Z1862 68),(R (R (R Z5543 u29 29) u93 93) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2705 116),Z6301,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3686,(R Z7079 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R Z7280 u47 47),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u57 Z2089 57),(R (R Z5716 u103 103) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2901,(R (R Z6628 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z249 u14 14),(R Z4281 u90 90),Z7456,(R Z249 u14 14)⟩,⟨(R Z1311 u30 30),(R Z5276 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2290 u106 106),(R Z5845 u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4418 u29 29) u93 93),(R (R Z7681 u64 64) u128 128),Z522⟩,⟨(R u96 Z1649 96),(R (R Z5430 u29 29) u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z6154,Z2493,Z2493⟩,⟨Z3471,(R (R Z6981 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z4588 u106 106),Z758,Z758⟩,⟨Z1933,(R (R Z5559 u29 29) u93 93),Z1933,Z1933⟩,⟨(R u53 Z2727 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3727,(R (R Z7144 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4150 u86 86) u106 106),(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R Z5149 u86 86) u106 106),Z1135,Z1135⟩,⟨Z2157,(R (R Z5750 u103 103) u126 126),Z2157,Z2157⟩,⟨(R u121 Z2934 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,(R Z4325 u103 103),(R Z7480 u47 47),Z334⟩,⟨Z1375,(R (R (R Z5328 u29 29) u90 90) u93 93),Z1375,Z1375⟩,⟨Z2342,Z5965,Z2342,Z2342⟩,⟨(R Z3179 u64 64),Z6890,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4498,Z7771,(R u4 Z563 4)⟩,⟨(R Z1760 u106 106),Z5476,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6206,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,(R (R Z7021 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z4625,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,(R (R (R Z5575 u29 29) u93 93) u126 126),Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z6390 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3775,Z7177,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4200 u29 29) u93 93),(R (R Z7391 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1174,(R (R Z5190 u86 86) u126 126),Z1174,Z1174⟩,⟨Z2224,(R (R Z5772 u106 106) u126 126),Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R Z6728 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4364 u126 126),(R (R Z7538 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1409,(R (R Z5366 u90 90) u103 103),Z1409,Z1409⟩,⟨(R Z2370 u14 14),(R Z6018 u47 47),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R Z3260 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4529 u103 103),(R (R Z7802 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R Z1816 u103 103),(R (R Z5527 u29 29) u93 93),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2639,Z6257,Z2639,Z2639⟩,⟨Z3620,Z7053,Z3620,Z3620⟩⟩,⟨⟨Z926,Z4672,Z926,Z926⟩,⟨Z2000,(R Z5660 u103 103),Z2000,Z2000⟩,⟨(R u117 Z2780 117),Z6462,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3809,Z7198,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R Z7262 u47 47),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z4717,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2071,Z5692,Z2071,Z2071⟩,⟨(R u117 Z2847 117),Z6518,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4248 u126 126),(R Z7431 u47 47),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z5231 u29 29) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2259,Z5823,Z2259,Z2259⟩,⟨(R u121 Z3026 121),(R Z6790 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4400 u29 29) u93 93),Z7639,(R u65 Z431 65)⟩,⟨(R u96 Z1586 96),(R (R Z5417 u90 90) u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2472,Z6085,Z2472,Z2472⟩,⟨Z3382,(R Z6943 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z706 15),(R Z4566 u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u53 Z1874 53),(R (R (R Z5547 u29 29) u93 93) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2710 116),Z6306,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3692,Z7091,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3942,(R (R Z7286 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5108 u29 29) u86 86) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),(R (R Z5730 u103 103) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z6642 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4294 u90 90),Z7462,(R u78 Z263 78)⟩,⟨Z1343,(R Z5283 u126 126),Z1343,Z1343⟩,⟨(R Z2294 u106 106),Z5856,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u116 Z3087 116),(R (R Z6862 u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4472 u103 103),(R (R Z7704 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u65 Z1692 65),(R Z5452 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,(R (R Z6168 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3491,Z7001,Z3491,Z3491⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4600,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1942,(R (R Z5563 u29 29) u93 93),Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,(R Z7155 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4164 u86 86),Z7347,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R Z5156 u86 86) u106 106),Z1146,Z1146⟩,⟨Z2189,(R (R Z5759 u106 106) u126 126),Z2189,Z2189⟩,⟨(R u121 Z2938 121),(R Z6692 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4332 u106 106),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1381,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1381,Z1381⟩,⟨Z2347,Z5974,Z2347,Z2347⟩,⟨(R Z3183 u30 30),(R (R Z6900 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4508 u126 126),(R (R Z7781 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R Z1764 u106 106),Z5483,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2582 u52 52),Z6218,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3563,Z7027,Z3563,Z3563⟩⟩,⟨⟨Z859,Z4632,Z859,Z859⟩,⟨Z1967,(R (R (R Z5579 u29 29) u93 93) u126 126),Z1967,Z1967⟩,⟨(R u117 Z2752 117),Z6402,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3782,Z7183,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4212 u103 103),Z7399,(R u68 Z164 68)⟩,⟨Z1178,(R Z5196 u90 90),Z1178,Z1178⟩,⟨Z2233,(R Z5785 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2954 57),Z6740,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4376 u29 29) u93 93),(R Z7554 u47 47),(R u68 Z379 68)⟩,⟨(R Z1419 u32 32),(R (R Z5374 u90 90) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u78 Z2389 78),Z6033,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3325,Z6923,Z3325,Z3325⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4536 u103 103),Z7808,(R u94 (R u78 Z681 78) 94)⟩,⟨(R u4 Z1825 4),(R (R Z5531 u29 29) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,Z6270,Z2658,Z2658⟩,⟨Z3641,(R Z7065 u47 47),Z3641,Z3641⟩⟩,⟨⟨Z941,Z4680,Z941,Z941⟩,⟨Z2032,(R Z5664 u106 106),Z2032,Z2032⟩,⟨Z2806,Z6471,Z2806,Z2806⟩,⟨Z3828,(R Z7212 u47 47),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7267,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z4732 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2077 u103 103),(R Z5705 u126 126),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6573,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4269 u90 90) u103 103),Z7438,(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5256 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2273,Z5829,Z2273,Z2273⟩,⟨(R u121 Z3036 121),Z6812,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4409 u29 29) u93 93),Z7661,(R Z462 u14 14)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5422 u29 29) u93 93),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6100 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3418,Z6953,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z711 15),(R Z4578 u106 106),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R u117 Z1905 117),(R (R Z5551 u29 29) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2716 116),Z6320,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3712,Z7112,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4134 u29 29) u86 86) u93 93),Z7295,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R (R (R Z5112 u29 29) u86 86) u93 93),Z1079,Z1079⟩,⟨Z2137,(R Z5734 u103 103),Z2137,Z2137⟩,⟨(R u57 Z2921 57),Z6654,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4305 u90 90) u126 126),Z7469,(R u15 Z290 15)⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨(R Z2319 u47 47),(R Z5872 u126 126),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u116 Z3098 116),(R Z6875 u47 47),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z546,Z4482,(R (R Z7717 u64 64) u128 128),Z546⟩,⟨Z1706,(R Z5459 u103 103),Z1706,Z1706⟩,⟨(R Z2506 u128 128),Z6174,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,(R Z7006 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4610,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1948,(R (R Z5567 u29 29) u93 93),Z1948,Z1948⟩,⟨(R u117 Z2739 117),Z6358,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3745,(R (R Z7162 u64 64) u128 128),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4178 u86 86),Z7365,(R u4 Z144 4)⟩,⟨Z1160,(R Z5171 u86 86),Z1160,Z1160⟩,⟨(R Z2212 u47 47),(R Z5763 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4338,(R (R Z7500 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1388,(R (R (R Z5337 u29 29) u90 90) u93 93),Z1388,Z1388⟩,⟨Z2351,Z5985,Z2351,Z2351⟩,⟨(R Z3233 u64 64),Z6904,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4516 u103 103) u106 106),(R Z7788 u47 47),(R u68 Z586 68)⟩,⟨Z1782,(R Z5506 u126 126),Z1782,Z1782⟩,⟨(R u116 Z2600 116),(R (R Z6232 u64 64) u128 128),(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3575,(R (R Z7033 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z888,(R Z4644 u126 126),Z888,Z888⟩,⟨Z1972,(R (R Z5583 u29 29) u93 93),Z1972,Z1972⟩,⟨(R u53 Z2756 53),Z6426,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3787,Z7188,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4220,Z7405,(R u68 Z168 68)⟩,⟨Z1182,(R Z5207 u90 90),Z1182,Z1182⟩,⟨Z2237,(R Z5794 u126 126),Z2237,Z2237⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6755,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4382 u29 29) u93 93) u106 106),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1427 96),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2433,Z6041,Z2433,Z2433⟩,⟨Z3341,Z6928,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z685 78),(R Z4544 u103 103),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u4 Z1836 4),(R (R (R Z5535 u29 29) u93 93) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2696 116),(R Z6282 u47 47),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3651,Z7070,Z3651,Z3651⟩⟩,⟨⟨Z948,(R Z4686 u126 126),Z948,Z948⟩,⟨Z2038,(R Z5668 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2810 53),(R Z6481 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3833,(R Z7224 u47 47),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,Z7274,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2081 u103 103),(R (R Z5710 u103 103) u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u116 Z2892 116),(R (R Z6598 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4274 u90 90) u106 106),(R (R Z7443 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1291,(R Z5269 u106 106),Z1291,Z1291⟩,⟨Z2278,(R Z5837 u126 126),Z2278,Z2278⟩,⟨(R u121 Z3040 121),Z6825,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z493,(R (R (R Z4414 u29 29) u93 93) u126 126),(R (R Z7672 u64 64) u128 128),Z493⟩,⟨(R u96 Z1640 96),(R (R Z5426 u29 29) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2485,Z6126,Z2485,Z2485⟩,⟨Z3465,(R (R Z6970 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4583 u106 106) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1919 u103 103),(R (R Z5555 u29 29) u93 93),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2722 53),Z6330,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3719,Z7124,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4144 u86 86),Z7301,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5134 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2147,(R Z5742 u103 103),Z2147,Z2147⟩,⟨(R u121 Z2930 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4314 u29 29) u93 93),Z7475,(R Z328 u79 79)⟩,⟨Z1367,(R Z5308 u126 126),Z1367,Z1367⟩,⟨Z2325,Z5910,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6884,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4490,(R Z7724 u47 47),(R u4 Z555 4)⟩,⟨Z1734,(R Z5463 u103 103),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6186,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3536,(R (R Z7015 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z814 1),(R Z4616 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R (R Z5571 u29 29) u93 93),Z1954,Z1954⟩,⟨(R u117 Z2743 117),Z6378,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3759,(R (R Z7169 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4190 u90 90),(R (R Z7382 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1166,(R Z5179 u86 86),Z1166,Z1166⟩,⟨Z2219,(R Z5767 u106 106),Z2219,Z2219⟩,⟨Z2946,Z6716,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),Z4353,(R (R Z7511 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1392,(R Z5358 u90 90),Z1392,Z1392⟩,⟨Z2359,Z6006,Z2359,Z2359⟩,⟨Z3256,Z6909,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z592 68),(R Z4522 u103 103),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1805,(R (R Z5523 u29 29) u93 93),Z1805,Z1805⟩,⟨Z2613,Z6241,Z2613,Z2613⟩,⟨Z3583,Z7042,Z3583,Z3583⟩⟩,⟨⟨(R Z914 u90 90),Z4656,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1976,(R (R Z5653 u103 103) u106 106),Z1976,Z1976⟩,⟨(R u53 Z2760 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3803,Z7194,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4230,Z7412,(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R Z5223 u29 29) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z6770,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4388 u29 29) u93 93),Z7605,(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),(R Z5396 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2450 u79 79),Z6053,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z691 78),(R Z4549 u103 103),(R Z7827 u47 47),(R u78 Z691 78)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R (R Z5539 u29 29) u93 93) u103 103),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2700 116),Z6293,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3680,Z7075,Z3680,Z3680⟩⟩,⟨⟨Z961,Z4692,Z961,Z961⟩,⟨Z2052,Z5677,Z2052,Z2052⟩,⟨(R u53 Z2820 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3840,(R (R Z7237 u64 64) u128 128),Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31871 ok31871)
