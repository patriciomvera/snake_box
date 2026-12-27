import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28246 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375437) (lf 286725) (lf 286725)) (node (lf 122608365592719) (lf 9371909858729212428340) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705567) (lf 1022408385884373028) (lf 69823216705567) (lf 69823216705567)) (lf 9371950412022486253726)) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 11879653543) (lf 138552156323916) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 1022435875420307518) (lf 127008023109831) (lf 127008023109831)) (lf 2056363)) (node (node (lf 46732801122323) (lf 1144026464464650316) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 1022398488668962828) (lf 1466419) (lf 1466419)) (node (lf 999913480378695822) (lf 8191201123528620867598) (lf 999913480378695822) (lf 999913480378695822)) (lf 7986798647)) (node (node (lf 14698373275) (lf 113260301500446) (lf 14698373275) (lf 14698373275)) (node (lf 3825655833) (lf 1022439171136667668) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 7231970441589584003104) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 516157) (lf 1022425978204897318) (lf 516157) (lf 516157)) (lf 130307497435301)) (node (node (lf 9961376916589078724614) (lf 10604306462) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1400995) (lf 8486529207877977800782) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1130522267014070342) (lf 1663051) (lf 1663051)) (lf 15906676909)) (node (node (lf 84023517546404981246148614) (lf 1135023663390621780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661834789) (lf 1130517865075179532) (lf 33538661834789) (lf 33538661834789)) (node (lf 6107586579) (lf 6936669408524805292054) (lf 6107586579) (lf 6107586579)) (lf 2056315)) (node (node (lf 12684894357) (lf 9150611968144450551838) (lf 12684894357) (lf 12684894357)) (node (lf 34638710399003) (lf 1022425977131155478) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905947) (lf 7010609521500759752752) (lf 52232909905947) (lf 52232909905947)) (lf 3244321))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 9372062982216054931510) (lf 99517413531813) (lf 99517413531813)) (node (lf 401441) (lf 1130525564072607792) (lf 401441) (lf 401441)) (lf 57731273498697)) (node (node (lf 3288473615) (lf 918833289090400308) (lf 3288473615) (lf 3288473615)) (node (lf 97318390243469) (lf 136353804124246) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 7969822179145682452492) (lf 44535388872717) (lf 44535388872717)) (lf 958547)) (node (node (lf 5972893719) (lf 16644087928) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163571364) (lf 1022413881966198798) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564368595) (lf 7010591492808599076886) (lf 14564368595) (lf 14564368595)) (lf 115457101795695841518534718)) (node (node (lf 34636831121431) (lf 116559775957036) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 1022420479841370138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072795) (lf 8191246185913173721150) (lf 2072795) (lf 2072795)) (lf 3211569))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 15503532199) (lf 136351925076026) (lf 15503532199) (lf 15503532199)) (node (lf 125908377182403) (lf 1130507972691607612) (lf 125908377182403) (lf 125908377182403)) (lf 892971)) (node (node (lf 14027071633) (lf 927843786880041018) (lf 14027071633) (lf 14027071633)) (node (lf 12819161231) (lf 136354743648356) (lf 12819161231) (lf 12819161231)) (node (lf 44535523106831) (lf 6789095451536813932558) (lf 44535523106831) (lf 44535523106831)) (lf 8389599349)) (node (node (lf 1269787) (lf 8043555122140730982430) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 1044959917650018318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 6936804518712649908250) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761)) (node (node (lf 88521357615247) (lf 100067638165556) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 1022420480244023328) (lf 139100906021037) (lf 139100906021037)) (lf 69825364353055) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3440975) (lf 286739) (lf 286739)) (node (lf 8191210140627843104910) (lf 136351522422836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866551) (lf 1022421580024102948) (lf 140200551866551) (lf 140200551866551)) (lf 811043)) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 12416524453) (lf 8043744299713359953998) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575865442438) (lf 1044959920871243838) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8389501029)) (node (node (lf 10182981059645083369476) (lf 963883579015348302) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 1130491476795719692) (lf 3959873587) (lf 3959873587)) (node (lf 1513254010252525584) (lf 8191237152325639897102) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 66528305946681)) (node (node (lf 8043618172539877081226) (lf 8043744273325080887326) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94300641405253634983526424) (lf 1022405086409916438) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691760790363645214744) (lf 8191237162221244547104) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162391))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 9371900852629469298742) (lf 12013887651) (lf 12013887651)) (node (lf 4228259873) (lf 1022435873809694758) (lf 4228259873) (lf 4228259873)) (lf 1044961022799544484)) (node (node (lf 9961593097067773902854) (lf 810742499986800684) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550758539) (lf 9371909876321398472788) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 1022435876628267088) (lf 6107521035) (lf 6107521035)) (lf 7449927759)) (node (node (lf 100615985488019) (lf 1026938371710943318) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 1022398488803180558) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916691) (lf 6125039690877872898070) (lf 14295916691) (lf 14295916691)) (lf 1007675)) (node (node (lf 1548449) (lf 9297969755648862617644) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550600218) (lf 1022435872735952918) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 8191201146618365050936) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178789))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 9371864826031473524794) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 1130507972423172152) (lf 13624713411) (lf 13624713411)) (lf 13282196222757233557544)) (node (node (lf 5435957261) (lf 12080701492) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 9150611998930776129622) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432139) (lf 5903624714399380570126) (lf 14027432139) (lf 14027432139)) (lf 974899)) (node (node (lf 3825475609) (lf 17046683653) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163456660) (lf 1130506870092955662) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368533) (lf 7231970436092025864214) (lf 14564368533) (lf 14564368533)) (lf 8523849849)) (node (node (lf 52231030448159) (lf 9298122878036193493036) (lf 52231030448159) (lf 52231030448159)) (node (lf 8389107771) (lf 1130517866014703642) (lf 8389107771) (lf 8389107771)) (node (lf 2072781) (lf 7674737355146901635140) (lf 2072781) (lf 2072781)) (lf 3424565))) (node (node (node (lf 1384593) (lf 3424627) (lf 1384593) (lf 1384593)) (node (lf 8486322021408760414342) (lf 9298185936127558189114) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 1022431477239513148) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 909355)) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 104465417158798) (lf 138553901154406) (lf 104465417158798) (lf 104465417158798)) (node (lf 100949364644900102929465414) (lf 8191048001141289992206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566549)) (node (node (lf 50031738707987) (lf 9371756724247253647390) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 1022407285298987028) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 8191210137324945391642) (lf 119311441748119) (lf 119311441748119)) (lf 3293449)) (node (node (lf 122606352326807) (lf 102266661453876) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091061) (lf 1022424878290599968) (lf 16980091061) (lf 16980091061)) (lf 140202699612367) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 2214846481) (lf 9371972909123995729972) (lf 2214846481) (lf 2214846481)) (node (lf 12819292319) (lf 1022431475628900388) (lf 12819292319) (lf 12819292319)) (lf 1859747)) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637881001) (lf 9371909873022863589454) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 1130517868833275972) (lf 5973286983) (lf 5973286983)) (lf 8389500973)) (node (node (lf 14295441557) (lf 1135020364855738446) (lf 14295441557) (lf 14295441557)) (node (lf 12148170899) (lf 828739303894351884) (lf 12148170899) (lf 12148170899)) (node (lf 14027448465) (lf 8191075026037589147668) (lf 14027448465) (lf 14027448465)) (lf 66527500640313)) (node (node (lf 1319067) (lf 119857371365406) (lf 1319067) (lf 1319067)) (node (lf 136901614280873) (lf 828744801452490774) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441764505) (lf 6936804524210208047140) (lf 119311441764505) (lf 119311441764505)) (lf 3293463))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 119858981978166) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094107681) (lf 1022420481317765168) (lf 4094107681) (lf 4094107681)) (lf 108203214782563847118798918)) (node (node (lf 10671480971) (lf 11543814188) (lf 10671480971) (lf 10671480971)) (node (lf 33538393350157) (lf 136353669906516) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1044959922079203408) (lf 13758980235) (lf 13758980235)) (lf 15906513073)) (node (node (lf 7895918115861830975622) (lf 1144031962157006934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 1022401787338113038) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 7010483406417541988374) (lf 14698569923) (lf 14698569923)) (lf 2056379)) (node (node (lf 1548429) (lf 9297996777246626889772) (lf 1548429) (lf 1548429)) (node (lf 105016045559979) (lf 1044959918186889238) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070875) (lf 8191237175415384080440) (lf 14967070875) (lf 14967070875)) (lf 3309861))) (node (node (node (lf 335889) (lf 3506535) (lf 335889) (lf 335889)) (node (lf 8412526040113757855876) (lf 116560715481146) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 1130517868027969592) (lf 14161633475) (lf 14161633475)) (lf 16712016103)) (node (node (lf 9731956877) (lf 837769595174993974) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 125358956118106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432133) (lf 6493929531958414721038) (lf 14027432133) (lf 14027432133)) (lf 111830139851395718072385586)) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 1130511268139532302) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 8191327228716233981974) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 34636696870927) (lf 126455380754476) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074925) (lf 1130525562596212762) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 8191327260602071187536) (lf 69825364451415) (lf 69825364451415)) (lf 3424567))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 7046766631) (lf 113263388508236) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 1130522266342981692) (lf 47834058006599) (lf 47834058006599)) (lf 109412288176133264657432618)) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 139654889193596) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945543) (lf 7010483402019495477262) (lf 122609573945543) (lf 122609573945543)) (lf 7852433461)) (node (node (lf 10671579283) (lf 102265185058846) (lf 10671579283) (lf 10671579283)) (node (lf 855785096552530086) (lf 1022418280415428628) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122609976631495) (lf 6936768493214165762080) (lf 122609976631495) (lf 122609976631495)) (lf 3260685)) (node (node (lf 87421577519247) (lf 112162266251316) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 1022431475360464928) (lf 4228341815) (lf 4228341815)) (lf 122609976598687) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 88521290481808) (lf 9372080995515052818484) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196298398) (lf 1022420480646676518) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 107598678076773038304280644)) (node (node (lf 13758505101) (lf 927828393717252126) (lf 13758505101) (lf 13758505101)) (node (lf 1417387) (lf 125358150811726) (lf 1417387) (lf 1417387)) (node (lf 7047028805) (lf 1044959921273897028) (lf 7047028805) (lf 7047028805)) (lf 1941709)) (node (node (lf 47830836387863) (lf 14227767301) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 1022424876948422668) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8191291198819703324692) (lf 5839167571) (lf 5839167571)) (lf 16712007864)) (node (node (lf 12684845197) (lf 136350046027806) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424628740248) (lf 1130506870629826582) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 119311374647448) (lf 7010609516003201613862) (lf 119311374647448) (lf 119311374647448)) (lf 3408159))) (node (node (node (lf 1351813) (lf 3539291) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 139650191573046) (lf 125905424130211) (lf 125905424130211)) (node (lf 499745) (lf 1022425978875985968) (lf 499745) (lf 499745)) (lf 127558852821158)) (node (node (lf 7600770206283894702214) (lf 1144008872412823596) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238057828838834188) (lf 119861129461846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 1044959923018727518) (lf 14698504387) (lf 14698504387)) (lf 129757943038128)) (node (node (lf 1253401) (lf 15301910628) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 1022407284896333838) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 8191075027137100775446) (lf 48933972369429) (lf 48933972369429)) (lf 139105000063164)) (node (node (lf 18144022454287) (lf 113261241024556) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 1022408385213284378) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 8191210156016643063868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309863))) (node (node (node (lf 79791760605869320014184452) (lf 3441003) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 119859250413626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 999900278990553144) (lf 55531042054213) (lf 55531042054213)) (lf 16712016041)) (node (node (lf 10805715085) (lf 1026920779524898870) (lf 10805715085) (lf 10805715085)) (node (lf 12819243175) (lf 139652607492186) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323533) (lf 7969669057857863204878) (lf 130306155323533) (lf 130306155323533)) (lf 1859795)) (node (node (lf 14563877013) (lf 1135033558995271782) (lf 14563877013) (lf 14563877013)) (node (lf 65425170161703) (lf 1022435872199081998) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106488855) (lf 7010483408616565243930) (lf 48934106488855) (lf 48934106488855)) (lf 3326211)) (node (node (lf 52228882882575) (lf 9298194935630231552044) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399665325) (lf 1130500274231050272) (lf 103916399665325) (lf 103916399665325)) (lf 69825364451359) (lf 3277113))) (node (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 3825606697) (lf 9298140910026889052236) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 1022424880303865918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941675)) (node (node (lf 12013756563) (lf 13690830855) (lf 12013756563) (lf 12013756563)) (node (lf 1450157) (lf 9372081023002843512934) (lf 1450157) (lf 1450157)) (node (lf 122609439662223) (lf 6936768483318561112078) (lf 122609439662223) (lf 122609439662223)) (lf 8523800679)) (node (node (lf 12550627475) (lf 8412634118803669221406) (lf 12550627475) (lf 12550627475)) (node (lf 855784546461073558) (lf 1022424877485293588) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917878962176198) (lf 7231952427191074488352) (lf 999917878962176198) (lf 999917878962176198)) (lf 3244303)) (node (node (lf 122608365592731) (lf 8412670159695316156468) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341879) (lf 1130522264463933472) (lf 8523341879) (lf 8523341879)) (lf 1004422578034032798) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 7010483411371519295630) (lf 119858847760436) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672799) (lf 1022418281489170468) (lf 69823216672799) (lf 69823216672799)) (lf 827491)) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 12416524455) (lf 139651667968076) (lf 12416524455) (lf 12416524455)) (node (lf 963883583311200390) (lf 1130522266477199422) (lf 963883583311200390) (lf 963883583311200390)) (lf 1663147)) (node (node (lf 46732801155093) (lf 1144026463994478599) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 1022399588180606988) (lf 3691421747) (lf 3691421747)) (node (lf 999912930287337614) (lf 8191210130727875624974) (lf 999912930287337614) (lf 999912930287337614)) (lf 7986667575)) (node (node (lf 102815008776339) (lf 8486430102297896402974) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639543) (lf 1044959918052671508) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 8191201133424225517600) (lf 1777753) (lf 1777753)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 113261912113206) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 1130512369261789222) (lf 4228325425) (lf 4228325425)) (lf 1062977070778040516)) (node (node (lf 81605370651179753903570950) (lf 1134993976576671774) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1532075) (lf 9150611994532729618510) (lf 1532075) (lf 1532075)) (node (lf 5302231115) (lf 1022439174492110918) (lf 5302231115) (lf 5302231115)) (lf 16980484269)) (node (node (lf 84023517546408279848181766) (lf 14362001413) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33538930286629) (lf 1022435872064864268) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 7010456384819777716246) (lf 14430150867) (lf 14430150867)) (lf 1024123)) (node (node (lf 1319061) (lf 9371972897029367824414) (lf 1319061) (lf 1319061)) (node (lf 32439015923739) (lf 1130512368188047382) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 8191201142220318539824) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277089))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 9372080996614564446262) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 1022420481854636088) (lf 4765294659) (lf 4765294659)) (lf 66527500738633)) (node (node (lf 5435957263) (lf 12080021509) (lf 5435957263) (lf 5435957263)) (node (lf 130304007577765) (lf 138552827412566) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 7010609501709550452748) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 958515)) (node (node (lf 2214797333) (lf 16644104312) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163571348) (lf 1022418280012775438) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311307530437) (lf 7305739397988488773654) (lf 119311307530437) (lf 119311307530437)) (lf 17114808542)) (node (node (lf 52229017165847) (lf 9298113870836938735660) (lf 52229017165847) (lf 52229017165847)) (node (lf 1548349) (lf 1022421579353014298) (lf 1548349) (lf 1548349)) (node (lf 16980287693) (lf 8191291221909447508030) (lf 16980287693) (lf 16980287693)) (lf 3309873))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 12282290339) (lf 138550948364346) (lf 12282290339) (lf 12282290339)) (node (lf 125908377247941) (lf 1022424880169648188) (lf 125908377247941) (lf 125908377247941)) (lf 909411)) (node (node (lf 14027202705) (lf 12482723845) (lf 14027202705) (lf 14027202705)) (node (lf 104465417191590) (lf 138553766936676) (lf 104465417191590) (lf 104465417191590)) (node (lf 61029271347279) (lf 6936669404126758780942) (lf 61029271347279) (lf 61029271347279)) (lf 8121131093)) (node (node (lf 50029859659795) (lf 94568603549726) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015777091763) (lf 1022399588717477908) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215052822) (lf 7010591495007622332442) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211529)) (node (node (lf 105014166282395) (lf 8486322028001467220020) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091067) (lf 1130506871300915232) (lf 16980091067) (lf 16980091067)) (lf 122610245099727) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3490127) (lf 548883) (lf 548883)) (node (lf 8191210140627843072142) (lf 138550545711156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 1022424878559035428) (lf 12819325087) (lf 12819325087)) (lf 1876195)) (node (node (lf 42334217674763) (lf 3383707) (lf 42334217674763) (lf 42334217674763)) (node (lf 15637749925) (lf 117661569302606) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 1022425980218163268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315693645)) (node (node (lf 10182981059645284720644) (lf 981897977524863054) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282405043) (lf 1022407284762116108) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010252492816) (lf 8191327224318187470862) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121032793)) (node (node (lf 10805797013) (lf 117658348077086) (lf 10805797013) (lf 10805797013)) (node (lf 136901614297269) (lf 1130491477466808342) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900403601495359512) (lf 8191327234213792120864) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3211543))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 117659958689846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516145) (lf 1022439172344627238) (lf 516145) (lf 516145)) (lf 1062975421309026468)) (node (node (lf 9731956875) (lf 837764097616855084) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1130522267685158992) (lf 13893214411) (lf 13893214411)) (lf 8523735119)) (node (node (lf 118208171532435) (lf 1026938371845161046) (lf 118208171532435) (lf 118208171532435)) (node (lf 93089501971846011145191444) (lf 1130484879860072462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698602707) (lf 6493974572352735019030) (lf 14698602707) (lf 14698602707)) (lf 2072827)) (node (node (lf 12684796045) (lf 9371756731943835041836) (lf 12684796045) (lf 12684796045)) (node (lf 94905178115550791936065562) (lf 1130522263792844822) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 7231979461982978293816) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 113262180548666) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 1022424879901212728) (lf 14161584323) (lf 14161584323)) (lf 15638257893)) (node (node (lf 3288604689) (lf 1135006071204577332) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 9371972927815693402198) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 8191020979543525720078) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 5972959257) (lf 17046741118) (lf 5972959257) (lf 5972959257)) (node (lf 1499191) (lf 1022421578547707918) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 8191201127926667378710) (lf 119311307415701) (lf 119311307415701)) (lf 1040509)) (node (node (lf 17044242358287) (lf 9371909854331165917228) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504365) (lf 1022435873004388378) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553096569036) (lf 8191246189211708604484) (lf 138553096569036) (lf 138553096569036)) (lf 3473717))) (node (node (node (lf 1384601) (lf 3473779) (lf 1384601) (lf 1384601)) (node (lf 2751782949) (lf 9371972912422530613306) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 1130517868296405052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811083)) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 104465014505614) (lf 139653412798566) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644899552838074382) (lf 6493974567954688507918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389566517)) (node (node (lf 50031738707979) (lf 7527091324072197799966) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015777091735) (lf 1022408384810631188) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 6789149504627947126816) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 105014166282383) (lf 8412553066105004310580) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091053) (lf 1130511269347491872) (lf 16980091053) (lf 16980091053)) (lf 122610245034143) (lf 3490115)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 1297054836638023696) (lf 9298194940028278063156) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325175) (lf 1022439172210409508) (lf 17114325175) (lf 17114325175)) (lf 1876069)) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 1400875) (lf 119860592590926) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1022435875822960708) (lf 7047028807) (lf 7047028807)) (lf 7315497005)) (node (node (lf 14295670933) (lf 1144027563506122757) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 1022418279878557708) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 7969822183543728963604) (lf 14027432081) (lf 14027432081)) (lf 113643491687329514818043960)) (node (node (lf 10403094669) (lf 9371927861033094037534) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 1022418280549646358) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043033) (lf 7231970443788607258660) (lf 136903762043033) (lf 136903762043033)) (lf 3326231))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (node (lf 499769) (lf 1130506872374657072) (lf 499769) (lf 499769)) (lf 108203214782563847118798886)) (node (node (lf 113810124955787) (lf 11543830572) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538124849165) (lf 138552693194836) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 1022439175700070488) (lf 13893198019) (lf 13893198019)) (lf 15638077617)) (node (node (lf 7896026202252887867526) (lf 14630821978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447603) (lf 1130488178395004942) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 7231844335302459260950) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 846764701211852940) (lf 9371783753541599313964) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559963) (lf 1022405086678351898) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 7231979464182001549372) (lf 14698569883) (lf 14698569883)) (lf 3162407))) (node (node (node (lf 598033) (lf 3211625) (lf 598033) (lf 598033)) (node (lf 1368103) (lf 9298113878533520130106) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 972878681226281016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136904835915945)) (node (node (lf 10805715087) (lf 927841587856785462) (lf 10805715087) (lf 10805715087)) (node (lf 11879669927) (lf 126458467762266) (lf 11879669927) (lf 11879669927)) (node (lf 114912724033677) (lf 6936651389728249266190) (lf 114912724033677) (lf 114912724033677)) (lf 2056419)) (node (node (lf 14563877015) (lf 1035953267681312868) (lf 14563877015) (lf 14563877015)) (node (lf 65425170178103) (lf 1022425976594284558) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232775721031) (lf 6493974574551758274586) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 52228882915343) (lf 136350985551916) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107765) (lf 1022407286104293408) (lf 8389107765) (lf 8389107765)) (lf 52232909938719) (lf 3473719))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 3288670245) (lf 116561923440716) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 1022439173821022268) (lf 56630687899719) (lf 56630687899719)) (lf 1941731)) (node (node (lf 10403111059) (lf 963882479369502796) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227708629008) (lf 9150621013826612281444) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858267791) (lf 7231844330904412749838) (lf 114912858267791) (lf 114912858267791)) (lf 8121147495)) (node (node (lf 10671579275) (lf 9371783745845017919518) (lf 10671579275) (lf 10671579275)) (node (lf 855785096552530070) (lf 1022420479438716948) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122609976631447) (lf 7010555469509138186272) (lf 122609976631447) (lf 122609976631447)) (lf 3326221)) (node (node (lf 105014032031895) (lf 113261777895476) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341791) (lf 1130517866417356832) (lf 4228341791) (lf 4228341791)) (lf 140202699579551) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 7896044233139708969014) (lf 2617548835) (lf 2617548835)) (node (lf 4228358201) (lf 1130506871703568422) (lf 4228358201) (lf 4228358201)) (lf 107598678076773038304280612)) (node (node (lf 13758734477) (lf 963857190736281630) (lf 13758734477) (lf 13758734477)) (node (lf 11611234467) (lf 136353267253326) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1022431477910601798) (lf 5973352521) (lf 5973352521)) (lf 1941677)) (node (node (lf 47832447049751) (lf 14228168788) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 1022425976460066828) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 5903651740395191353366) (lf 6107603027) (lf 6107603027)) (lf 16711876792)) (node (node (lf 1269901) (lf 138549069316126) (lf 1269901) (lf 1269901)) (node (lf 1116994424628641944) (lf 1022421579084578838) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136354006220952) (lf 8191210143922015158310) (lf 136354006220952) (lf 136354006220952)) (lf 3522847))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 8486529194683838267446) (lf 99517413499043) (lf 99517413499043)) (node (lf 3825606689) (lf 1022431476434206768) (lf 3825606689) (lf 3825606689)) (lf 127008761233574)) (node (node (lf 1187857) (lf 819754097153851444) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 9298140915524447191126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504331) (lf 6789140486433576091660) (lf 14698504331) (lf 14698504331)) (lf 15839396016)) (node (node (lf 1677910037) (lf 15301927012) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 1130493675953225742) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 6936723451720333836310) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 34636831121435) (lf 9298086849239174463532) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029098) (lf 1022413882771505178) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980336853) (lf 8191291220809935880252) (lf 16980336853) (lf 16980336853)) (lf 3375405))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 10847144912192706764806) (lf 9298140900131284402234) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 55531042086981) (lf 1130525564609478712) (lf 55531042086981) (lf 55531042086981)) (lf 1117020816129425576)) (node (node (lf 11879456909) (lf 1035927978779656246) (lf 11879456909) (lf 11879456909)) (node (lf 11879637135) (lf 8486529214475047567450) (lf 11879637135) (lf 11879637135)) (node (lf 8707800064226900869260) (lf 8191029986742780477454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 12416458905) (lf 1144040758250029158) (lf 12416458905) (lf 12416458905)) (node (lf 93694038668630720082395158) (lf 1130522263255973902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 7231844337501482516506) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 52231030431767) (lf 9372062976718496792620) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107381) (lf 828750299010629664) (lf 12685107381) (lf 12685107381)) (lf 69825364418639) (lf 3359035))) (node (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 7046832169) (lf 125358016593996) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1022431477373730878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1859787)) (node (node (lf 14161240211) (lf 13691314252) (lf 14161240211) (lf 14161240211)) (node (lf 1450153) (lf 9372081032898448162936) (lf 1450153) (lf 1450153)) (node (lf 999913480378728646) (lf 6936804512115580141582) (lf 999913480378728646) (lf 999913480378728646)) (lf 8523800663)) (node (node (lf 14698111123) (lf 9298077834343338311710) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 1022425976996937748) (lf 1515577) (lf 1515577)) (node (lf 999917878962176150) (lf 7969822190140798730272) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260687)) (node (node (lf 105014031999119) (lf 9371900851529957670964) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 1022439171941974048) (lf 8523341855) (lf 8523341855)) (lf 1144036915530088606) (lf 3260743))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 8191075032088930599054) (lf 125356405981236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 1022420480512458788) (lf 12819325111) (lf 12819325111)) (lf 843875)) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 15637749927) (lf 9372062994310682837068) (lf 15637749927) (lf 15637749927)) (node (lf 1035941177349128326) (lf 1022439173955239998) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1126029664382959786)) (node (node (lf 10182836929063844724740) (lf 954876379760590926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 1022401787203895308) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 7305793436785970806798) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 102815008776331) (lf 9371873817837565493278) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825639449) (lf 1022401787874983958) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 7231979448788838760480) (lf 48934106603593) (lf 48934106603593)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9298086854736732602422) (lf 11476983971) (lf 11476983971)) (node (lf 4228325409) (lf 1022431475763118118) (lf 4228325409) (lf 4228325409)) (lf 1062977070778040484)) (node (node (lf 9961593089371192508422) (lf 1144001175697211422) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1400971) (lf 9372081009808703979598) (lf 1400971) (lf 1400971)) (node (lf 6107537483) (lf 1130525565549002822) (lf 6107537483) (lf 6107537483)) (lf 15906480301)) (node (node (lf 100615985504407) (lf 14362386518) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538930286613) (lf 1022439170599796748) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698586323) (lf 7231817313704694988822) (lf 14698586323) (lf 14698586323)) (lf 1040507)) (node (node (lf 12684894349) (lf 6862999537914772619308) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 1022431474689376278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002650) (lf 8191210149419573297200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359011))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 125906229469349) (lf 112162668904506) (lf 125906229469349) (lf 125906229469349)) (node (lf 97322144410151951708749891) (lf 1130506872911527992) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 108807751456828358694338600)) (node (node (lf 2214731789) (lf 12080685108) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 8191210129628363997196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 974947)) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 828761849185206420) (lf 1130504671069667342) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916741) (lf 8191183113528157863958) (lf 14295916741) (lf 14295916741)) (lf 17114808510)) (node (node (lf 34636831121423) (lf 9371900847131911159852) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094124085) (lf 1022424877887946778) (lf 4094124085) (lf 4094124085)) (node (lf 1745101) (lf 8191327250706466537534) (lf 1745101) (lf 1745101)) (lf 3375413))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 127005875298467) (lf 139650460008506) (lf 127005875298467) (lf 127005875298467)) (node (lf 954875284410613892) (lf 1022425979681292348) (lf 954875284410613892) (lf 954875284410613892)) (lf 1007727)) (node (node (lf 7674638256168252850316) (lf 12483338298) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96768433111182) (lf 139653278580836) (lf 96768433111182) (lf 96768433111182)) (node (lf 52232238784527) (lf 7010456380421731205134) (lf 52232238784527) (lf 52232238784527)) (lf 8121131061)) (node (node (lf 50029859659787) (lf 9371720695450234617886) (lf 50029859659787) (lf 50029859659787)) (node (lf 101717107957927) (lf 1022405086275698708) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 8191183115727181119514) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227913)) (node (node (lf 88521357582479) (lf 9297978767246163886132) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058221) (lf 1022421579755667488) (lf 12685058221) (lf 12685058221)) (lf 140202699612375) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 139650057355316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1022425978070679588) (lf 17114325179) (lf 17114325179)) (lf 1892579)) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416589993) (lf 8412679181188222074958) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 1130512371275055172) (lf 4899528773) (lf 4899528773)) (lf 7315693613)) (node (node (lf 12147925139) (lf 13825515598) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 1022408384273760268) (lf 12550840499) (lf 12550840499)) (node (lf 1513254010118275088) (lf 5903633724897170210836) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8121032761)) (node (node (lf 10805797005) (lf 8412679154799943008286) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297257) (lf 1022408384944848918) (lf 136901614297257) (lf 136901614297257)) (node (lf 12691900403601361141784) (lf 6789194542823244169252) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227927))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 8486466144289054965814) (lf 1351717) (lf 1351717)) (node (lf 516129) (lf 1044959919260631078) (lf 516129) (lf 516129)) (lf 65427989127207)) (node (node (lf 10671497359) (lf 837764097751072812) (lf 10671497359) (lf 10671497359)) (node (lf 33538393350181) (lf 125358553464916) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 1022439175163199568) (lf 13758980291) (lf 13758980291)) (lf 15906709713)) (node (node (lf 118209782210711) (lf 1135024762768031830) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337380) (lf 1022399588314824718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 6789122477532624715798) (lf 14430134467) (lf 14430134467)) (lf 2089211)) (node (node (lf 1220749) (lf 100067101294636) (lf 1220749) (lf 1220749)) (node (lf 94905178124557991190806554) (lf 1022439171270885398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070931) (lf 7969849224932702535736) (lf 14967070931) (lf 14967070931)) (lf 3227941))) (node (node (node (lf 139271) (lf 3424615) (lf 139271) (lf 139271)) (node (lf 8412526037914533249156) (lf 9298086856935755857978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 1130512370469748792) (lf 13624729795) (lf 13624729795)) (lf 136904835916005)) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 9298194958719975735382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980293) (lf 5682272792713718054926) (lf 13758980293) (lf 13758980293)) (lf 811059)) (node (node (lf 10268893333) (lf 17046683655) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796951) (lf 1130507969604599822) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295802005) (lf 8191210135125922136086) (lf 14295802005) (lf 14295802005)) (lf 1040505)) (node (node (lf 34636696870935) (lf 119858310889516) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860085) (lf 1130522264061280282) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 8191291225207982391364) (lf 1826911) (lf 1826911)) (lf 3522869))) (node (node (node (lf 756688309946728580) (lf 3506547) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 3288670247) (lf 9298194943326812946490) (lf 3288670247) (lf 3288670247)) (node (lf 1026937276964839556) (lf 972880880249536572) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 811051)) (node (node (lf 1812127763) (lf 1135009369739460666) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (node (lf 122609573945547) (lf 6789122473134578204686) (lf 122609573945547) (lf 122609573945547)) (lf 7852564565)) (node (node (lf 10404224882845061103626) (lf 100066161770526) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107859607) (lf 1022413882368851988) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7010510433512864399392) (lf 122610110881943) (lf 122610110881943)) (lf 3195149)) (node (node (lf 122606352326799) (lf 9297996781644673400884) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135011022429913260) (lf 1022425977802244128) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 140202699612319) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 10805829785) (lf 9371981916323250487348) (lf 10805829785) (lf 10805829785)) (node (lf 140200551833759) (lf 1044959919126413348) (lf 140200551833759) (lf 140200551833759)) (lf 59930430971973)) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 3020251171) (lf 9298140911126400680014) (lf 3020251171) (lf 3020251171)) (node (lf 5436416069) (lf 1130522266879852612) (lf 5436416069) (lf 5436416069)) (lf 1941733)) (node (node (lf 7822230218758660702340) (lf 1144027563506122759) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 1022420478901846028) (lf 12282388643) (lf 12282388643)) (node (lf 114912791199888) (lf 8191210134026410508308) (lf 114912791199888) (lf 114912791199888)) (lf 136904835801273)) (node (node (lf 12684845205) (lf 125354929586206) (lf 12684845205) (lf 12684845205)) (node (lf 833265998702641304) (lf 846759199962005526) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136903762026649) (lf 8191210142822503530532) (lf 136903762026649) (lf 136903762026649)) (lf 3162395))) (node (node (node (lf 1155205) (lf 3473755) (lf 1155205) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 136351656640566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094042145) (lf 1130507971886301232) (lf 4094042145) (lf 4094042145)) (lf 128108608413863)) (node (node (lf 13892706443) (lf 1135001673158066220) (lf 13892706443) (lf 13892706443)) (node (lf 90671650296583557193433100) (lf 139652204838996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698537163) (lf 1130525566756962392) (lf 14698537163) (lf 14698537163)) (lf 15839592656)) (node (node (lf 7896026205551489900678) (lf 14630838362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740181) (lf 1022405085873045518) (lf 101716973740181) (lf 101716973740181)) (node (lf 8043744303020015894674) (lf 7305631311597431685142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020088513050675347516)) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 103916399648939) (lf 1130491477735243802) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 7674701321951836094524) (lf 122610245066955) (lf 122610245066955)) (lf 3211559))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 10846928731713944436742) (lf 117660227125306) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1613893) (lf 1022435875017654328) (lf 1613893) (lf 1613893)) (lf 16712016101)) (node (node (lf 11879456911) (lf 12214902838) (lf 11879456911) (lf 11879456911)) (node (lf 12819243179) (lf 136354072559706) (lf 12819243179) (lf 12819243179)) (node (lf 15906513101) (lf 7010438366023221690382) (lf 15906513101) (lf 15906513101)) (lf 2056403)) (node (node (lf 10805780629) (lf 1144039658604183652) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 1022431474152505358) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317923927) (lf 6789122479731647971354) (lf 65427317923927) (lf 65427317923927)) (lf 3227907)) (node (node (lf 52231030431771) (lf 138550008840236) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107757) (lf 1022408385615937568) (lf 8389107757) (lf 8389107757)) (lf 69825364451407) (lf 3522871))) (node (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 3825541157) (lf 117661435084876) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1044959920737026108) (lf 56630687948871) (lf 56630687948871)) (lf 2056429)) (node (node (lf 12013723795) (lf 13690830853) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 9298194966416557129828) (lf 11879686313) (lf 11879686313)) (node (lf 122609573945487) (lf 7969714093854136991758) (lf 122609573945487) (lf 122609573945487)) (lf 8121147479)) (node (node (lf 12550660251) (lf 7600977379558972555294) (lf 12550660251) (lf 12550660251)) (node (lf 828762948696850582) (lf 1130506870495608852) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118211661586583) (lf 8191147090228696973344) (lf 118211661586583) (lf 118211661586583)) (lf 3162383)) (node (node (lf 122606218076311) (lf 9371873829932193398836) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 972865487086747680) (lf 8523341883) (lf 8523341883)) (lf 140202699514015) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 87650737709102135901454371) (lf 102266795671606) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228358193) (lf 1022421580158320678) (lf 4228358193) (lf 4228358193)) (lf 107598678076771388835266596)) (node (node (lf 7527046280383705464964) (lf 981871589245796382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 138552290541646) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1130517868967493702) (lf 7047094345) (lf 7047094345)) (lf 16980484325)) (node (node (lf 84022336846697872777953286) (lf 14227767303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 1130512367516958732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 6493947550754970746902) (lf 6107619411) (lf 6107619411)) (lf 136904768684216)) (node (node (lf 1548443) (lf 139648580960286) (lf 1548443) (lf 1548443)) (node (lf 1116994424494424216) (lf 1022424877619511318) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136354006204568) (lf 7010591507102250238000) (lf 136354006204568) (lf 136354006204568)) (lf 3178785))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 125905692565667) (lf 9150611981338590085174) (lf 125905692565667) (lf 125905692565667)) (node (lf 466993) (lf 1022435874480783408) (lf 466993) (lf 466993)) (lf 1908841)) (node (node (lf 1140973581) (lf 837768495663366196) (lf 1140973581) (lf 1140973581)) (node (lf 97318390292645) (lf 9371927891819419615318) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 6936714439023520940044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15570960560)) (node (node (lf 2214797335) (lf 15436128358) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 1022408384407977998) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623812) (lf 6936768487716607623190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8523735135)) (node (node (lf 52229017165851) (lf 9371873825534146887724) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150619963546) (lf 828747000475746330) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794261) (lf 8191327249606954909756) (lf 1794261) (lf 1794261)) (lf 3440941))) (node (node (node (lf 1253511) (lf 3506539) (lf 1253511) (lf 1253511)) (node (lf 11342766243) (lf 125356808634426) (lf 11342766243) (lf 11342766243)) (node (lf 97926090784102505085681668) (lf 1044959920468590648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 893027)) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 14026940557) (lf 14026940557)) (node (lf 12819243151) (lf 9372081016405773746266) (lf 12819243151) (lf 12819243151)) (node (lf 1695823) (lf 5903651735997144842254) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 14563942553) (lf 1144052852743716988) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 1022439170734014478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 8191075029336124031002) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 52231030431759) (lf 9372080991117006307372) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021045) (lf 1022418281220735008) (lf 139100906021045) (lf 139100906021045)) (lf 52232641437727) (lf 3391803))) (node (node (node (lf 10403045515) (lf 3391869) (lf 10403045515) (lf 10403045515)) (node (lf 7046897705) (lf 126457528238156) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 1130517868430622782) (lf 118211393151171) (lf 118211393151171)) (lf 1859755)) (node (node (lf 7748434236364146507923) (lf 1135019265344110668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 1022395190134030348) (lf 1450129) (lf 1450129)) (node (lf 936862535504150670) (lf 8191183109130111352846) (lf 936862535504150670) (lf 936862535504150670)) (lf 8523800631)) (node (node (lf 12550627467) (lf 7896134291938117009438) (lf 12550627467) (lf 12550627467)) (node (lf 3825655861) (lf 1130512368053829652) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 8191183119025716002848) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326223)) (node (node (lf 122606218043535) (lf 117659824472116) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576148511) (lf 1130525562998865952) (lf 34638576148511) (lf 34638576148511)) (lf 1144036915530023070) (lf 3293511))))) (node (node (node (node (node (lf 286731) (lf 3408207) (lf 286731) (lf 286731)) (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 1130506871569350692) (lf 105015911309471) (lf 105015911309471)) (lf 811075)) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 116562057658446) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 1130525565012131902) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613)) (node (node (lf 10182981044251920580612) (lf 963883578881130574) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3557187619) (lf 1022405085738827788) (lf 3557187619) (lf 3557187619)) (node (lf 44535523155985) (lf 7674728318260832927758) (lf 44535523155985) (lf 44535523155985)) (lf 66528440295481)) (node (node (lf 120409073901723) (lf 116558836432926) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639541) (lf 1130488178931875862) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 8191210140623480274976) (lf 66526426882133) (lf 66526426882133)) (lf 3326229))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 516153) (lf 1130517866820010022) (lf 516153) (lf 516153)) (lf 8707908163813707907236)) (node (node (lf 9961593097067841052678) (lf 1144001175831429150) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12550758563) (lf 117661971955796) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1044959921408114758) (lf 6107553867) (lf 6107553867)) (lf 8523735143)) (node (node (lf 118208171548823) (lf 14362402902) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 1044959917515800588) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 8191048005539336503318) (lf 14295916739) (lf 14295916739)) (lf 1007707)) (node (node (lf 1319053) (lf 98967589650476) (lf 1319053) (lf 1319053)) (node (lf 94905178124558541550665754) (lf 1130517865746268182) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 7010609525898806263864) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3424547))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 9298077849736501100602) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 1022421581366280248) (lf 13356277955) (lf 13356277955)) (lf 13282196222757367775272)) (node (node (lf 3288473613) (lf 12080021511) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 8486529212276024311894) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 5534689832924518449166) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974931)) (node (node (lf 5972893717) (lf 16912539772) (lf 5972893717) (lf 5972893717)) (node (lf 846776247694688404) (lf 1022420479036063758) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368581) (lf 7010609507207108591638) (lf 14564368581) (lf 14564368581)) (lf 140204511576254)) (node (node (lf 52229017165839) (lf 117659287601196) (lf 52229017165839) (lf 52229017165839)) (node (lf 4094124077) (lf 1022425977399590938) (lf 4094124077) (lf 4094124077)) (node (lf 2072789) (lf 8560289153779092930622) (lf 2072789) (lf 2072789)) (lf 3391797))) (node (node (node (lf 1253521) (lf 3391859) (lf 1253521) (lf 1253521)) (node (lf 15503646887) (lf 8486529196882861523002) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 1130512370738184252) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 909387)) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 104465417191566) (lf 136354877866086) (lf 104465417191566) (lf 104465417191566)) (node (lf 52232104501263) (lf 7231817309306648477710) (lf 52232104501263) (lf 52232104501263)) (lf 8389566565)) (node (node (lf 50031738740763) (lf 98966650126366) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 1130491477332590612) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110882003) (lf 7010609509406131847194) (lf 122610110882003) (lf 122610110882003)) (lf 3260681)) (node (node (lf 105014166282391) (lf 9371765743541136310324) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100905971885) (lf 1130507970812559392) (lf 139100905971885) (lf 139100905971885)) (lf 122610245099679) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 9298185932829023305780) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 1130512369127571492) (lf 140200551866527) (lf 140200551866527)) (lf 1859779)) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637815465) (lf 9298122896727891165262) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1022431477776384068) (lf 5436416071) (lf 5436416071)) (lf 8389501005)) (node (node (lf 12147957909) (lf 13825531982) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 1022413881831981068) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 8191029990041315360788) (lf 14027448525) (lf 14027448525)) (lf 8120901689)) (node (node (lf 12684894363) (lf 9371909846634584522782) (lf 12684894363) (lf 12684894363)) (node (lf 136901614297241) (lf 1022413882503069718) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043093) (lf 6936768495413189017636) (lf 136903762043093) (lf 136903762043093)) (lf 3277079))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 29140078338083) (lf 9298122883533751631926) (lf 29140078338083) (lf 29140078338083)) (node (lf 4094107697) (lf 1022418282294476848) (lf 4094107697) (lf 4094107697)) (lf 57731273252903)) (node (node (lf 13892722831) (lf 11543085061) (lf 13892722831) (lf 13892722831)) (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1130525566220091472) (lf 14698520779) (lf 14698520779)) (lf 15906709681)) (node (node (lf 6715326495144419672198) (lf 1135024762902249558) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 1130485979371716622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 6936696430122569564182) (lf 14430134419) (lf 14430134419)) (lf 2056411)) (node (node (lf 1548437) (lf 102266124582956) (lf 1548437) (lf 1548437)) (node (lf 105016045559987) (lf 1130525562327777302) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967070923) (lf 8191210153817619808312) (lf 14967070923) (lf 14967070923)) (lf 3260709))) (node (node (node (lf 204817) (lf 3457383) (lf 204817) (lf 204817)) (node (lf 8412526040113556504708) (lf 9371873833230728282170) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 1022431476971077688) (lf 14161600707) (lf 14161600707)) (lf 128108608659625)) (node (node (lf 5436219409) (lf 1144013270459334708) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 9372081014206750490710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 5903633721598635327502) (lf 112713566560397) (lf 112713566560397)) (lf 679987)) (node (node (lf 10805780631) (lf 17046757502) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 1022424877082640398) (lf 34638441930791) (lf 34638441930791)) (node (lf 972894631594852500) (lf 8191237156723686408214) (lf 972894631594852500) (lf 972894631594852500)) (lf 1024121)) (node (node (lf 52228882915351) (lf 125355869110316) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860077) (lf 1022439171539320858) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 8191327255104513048646) (lf 52232909938767) (lf 52232909938767)) (lf 3408183))) (node (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 3825541159) (lf 9372080998813587701818) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1022435875286089788) (lf 1630279) (lf 1630279)) (lf 614443)) (node (node (lf 10134659219) (lf 1144016568860000314) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 139654620758136) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 6936696425724523053070) (lf 114912858300559) (lf 114912858300559)) (lf 7852564533)) (node (node (lf 10404368998033136959498) (lf 8412535039611866890270) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841255) (lf 828743701940862996) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 6789194540624220913696) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 122608365609119) (lf 9371783757939645825076) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 1130512368859136032) (lf 1564735) (lf 1564735)) (lf 140202699579599) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 10805829777) (lf 9372062981116543303732) (lf 10805829777) (lf 10805829777)) (node (lf 17114325151) (lf 1022418281623388198) (lf 17114325151) (lf 17114325151)) (lf 57731139018789)) (node (node (lf 11611021453) (lf 125353251864583) (lf 11611021453) (lf 11611021453)) (node (lf 3959791659) (lf 9371927887421373104206) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 1022439174357893188) (lf 5973286981) (lf 5973286981)) (lf 2072813)) (node (node (lf 1237015) (lf 1144027564110495822) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1022421578413490188) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 8191246162823429537812) (lf 1728595) (lf 1728595)) (lf 16712007896)) (node (node (lf 1269909) (lf 126454441230366) (lf 1269909) (lf 1269909)) (node (lf 1116994424628740264) (lf 1022420479572934678) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136354006221012) (lf 6936804525309719674918) (lf 136354006221012) (lf 136354006221012)) (lf 3277083))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 88255274414891845003001860) (lf 138550679928886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499761) (lf 1022424879364341808) (lf 499761) (lf 499761)) (lf 127558852821190)) (node (node (lf 13892837519) (lf 1144008872278605868) (lf 13892837519) (lf 13892837519)) (node (lf 90673421238059478307651620) (lf 9371972926716181774420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 1044959922616074328) (lf 13893197963) (lf 13893197963)) (lf 15839592624)) (node (node (lf 7896026205551422750854) (lf 1135026961925505114) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995749) (lf 1130491476929937422) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 7969714098252183502870) (lf 1744981) (lf 1744981)) (lf 16980484285)) (node (node (lf 18144022454295) (lf 9371864818334892130348) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276699) (lf 1022407285701640218) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 7969849227131725791292) (lf 122610245066907) (lf 122610245066907)) (lf 3227943))) (node (node (node (lf 598041) (lf 3359083) (lf 598041) (lf 598041)) (node (lf 10847144904496058220550) (lf 9298122885732774887482) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042021443) (lf 972878682836893752) (lf 55531042021443) (lf 55531042021443)) (lf 136904835899561)) (node (node (lf 14026940559) (lf 12214919222) (lf 14026940559) (lf 14026940559)) (node (lf 11879669903) (lf 138553095848026) (lf 11879669903) (lf 11879669903)) (node (lf 14027432077) (lf 7231799294908138962958) (lf 14027432077) (lf 14027432077)) (lf 2056371)) (node (node (lf 12416393365) (lf 1144039658738401380) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 1130517865209397262) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 6936696432321592819738) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 34636696838159) (lf 139649520484396) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 1022413883174158368) (lf 68723570810925) (lf 68723570810925)) (lf 52232909873183) (lf 3178809))) (node (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 119860458373196) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 1130531062436134972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941707)) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 9372081021903331885156) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 8191075022739054264334) (lf 122609439694991) (lf 122609439694991)) (lf 8121147447)) (node (node (lf 14698143899) (lf 112160789856286) (lf 14698143899) (lf 14698143899)) (node (lf 855785096552431766) (lf 1022421578950361108) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976533143) (lf 7010591498306157215776) (lf 122609976533143) (lf 122609976533143)) (lf 3211535)) (node (node (lf 122606218076303) (lf 116560312827956) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 1022435873407041568) (lf 4228309023) (lf 4228309023)) (lf 1144036915530088654) (lf 3162439)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 9297996782744185028662) (lf 11208532131) (lf 11208532131)) (node (lf 4228358177) (lf 1022424878693253158) (lf 4228358177) (lf 4228358177)) (lf 128108474179749)) (node (node (lf 1171471) (lf 10604290078) (lf 1171471) (lf 1171471)) (node (lf 11611234443) (lf 139651802185806) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1022435875957178438) (lf 7047159881) (lf 7047159881)) (lf 15906676941)) (node (node (lf 84023517438318590189256710) (lf 14228185172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1022431474018287628) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 6789095455934860443670) (lf 6107586627) (lf 6107586627)) (lf 136904768684216)) (node (node (lf 10805747853) (lf 8486529181489698734110) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 882787998591647766) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8191183127821809025072) (lf 1794139) (lf 1794139)) (lf 3211553))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 9150620988537844842550) (lf 125906229436579) (lf 125906229436579)) (node (lf 466977) (lf 1022439173015715888) (lf 466977) (lf 466977)) (lf 66527500755045)) (node (node (lf 2214731791) (lf 837768495797583924) (lf 2214731791) (lf 2214731791)) (node (lf 103915728511141) (lf 125358687682646) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 6789194529629104635916) (lf 1679437) (lf 1679437)) (lf 129757943038128)) (node (node (lf 3825410071) (lf 15436144742) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 1130494775464869902) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 6936804516513626652694) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8523604031)) (node (node (lf 18144022421519) (lf 7896161321232462676012) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224218816401005428890) (lf 846761398985261082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794253) (lf 8191237178713918963774) (lf 1794253) (lf 1794253)) (lf 3457325))) (node (node (node (lf 1384583) (lf 3539307) (lf 1384583) (lf 1384583)) (node (lf 12282306727) (lf 126456320278586) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115941660810297348) (lf 1022421581634715708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 893003)) (node (node (lf 11879587985) (lf 1135007170716205110) (lf 11879587985) (lf 11879587985)) (node (lf 12819193999) (lf 126459138850916) (lf 12819193999) (lf 12819193999)) (node (lf 52232238784583) (lf 6493947546356924235790) (lf 52232238784583) (lf 52232238784583)) (lf 137454121795762)) (node (node (lf 14564139161) (lf 1144052852877934716) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 1130525561790906382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 6936768489915630878746) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 7822239241346715402292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107373) (lf 1130504672277626912) (lf 12685107373) (lf 12685107373)) (lf 69825364418591) (lf 3440955))) (node (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 11342766245) (lf 136353133035596) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 972881979761164350) (lf 127007486173379) (lf 127007486173379)) (lf 2056395)) (node (node (lf 1220629) (lf 1144026463994478597) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1130481581190922252) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 7010609502809062080526) (lf 999913480378728590) (lf 999913480378728590)) (lf 7986798679)) (node (node (lf 14698111115) (lf 8043708244528061857822) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 1130517865612050452) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917878962077846) (lf 7010609512704666730528) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178773)) (node (node (lf 122608365592727) (lf 9298122882434240004148) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705591) (lf 1044959918857977888) (lf 69823216705591) (lf 69823216705591)) (lf 1144036915261587614) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p28246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc417282e30832080405b857b12b324bc427c84f17f924be397872d125e2b7455285cf159d24be4978eaf157524be2e885db1529213e2208c408fbb256c32886590c7a22b43598edf0e363b9c497839302b605441c782f90e6224dc30982510fba213a49bc3f507f2287a3eec73107da27fc16e87dc909f1cc41f689d914da213c50947dd8c061c8436a867f0e6225644dd87dd126d27fe5f3843918c1256637c86a70afa25642bd49bb8df21a9c27f84fd12b3173423787411c8a18c249bc73107da295c4ff89c9109f0f1477247dd8df21a9c49b874111222234431887f109e1f747438a4d1376289414b83c71c8124de2ed8a9c925f1964328871b1dce1acc31e86030e5e1c8436a867f05fa3af40368e0f07de0b7402389590afa13f435386f9126e3acc4974ee99d0e3a5c3f04ee78e5a257c3988a6f0c260bf417c806d13ba0e4c1e383ed04a22864772c233180d3b7e3968edf15e13ace3a08eb312212a3e43c876c926f173449b85d10baa24bc547806d1dc7035427f49378b9a24dc55d806d0bb6035427f8a949dbf1cbc76f8ad69dc303540364edf92b61c5432886590c7a22b430187210dae1cc45318ae90d4e1be476f859302a616545618ab30ba2147437683f50e822244447886310ea213c43486330da2094c1848375146d3b7e4a38ed49daf164c76ac2fd00d93b360ae8ead81be01b24adc6b70d6a1c6476a828d01c6256c4a2894700d9256e396895b18ef1d2c4a5495b81c61c641468ed500da1cb445ac74b129d22b63698ead1dae3b3432a86b70d6a188c38c8625051a038c01d806d1c3222d4369863900961cb439888ad18ee22fe3a5895a915b0f541e983c9115a091c45f48b58da618e4025873112b223b463b83c7078a22d412388ca98ef31dc60d862f18cd3b7602282e49db703840364ed9812e0b3276bced50caa3b324f5c3d3079227aa76ac7171da7057c38c4c33986611045f14a8d8ba217545464ed1927224ec0364ecf8d023b2a756cead1d9b2b8c3968ec89d97035c1734ec98e962b92763cddf0f9d3b162c6876780b21d9c4154ec19d821d92761c49b0296163428688291d8321c44074ebf85fe01b275ec6811c3201b475dc04505d51eb643887ac9d7325544ab806c9d5b1b4c39886551d5a1adc31282bf07d93ade39686810e6210641c6838b071e0da41f682f90d760b9475ac0d700d93ace4488e971d0d3ac60af806c9d5f17545474ead8da6195438c83390c493aae17c82e69d530ea475085aa9d4f0de41b880f302a204c2752c31b0632395272fc72d1cbd3a8e393830902ce37942d28ea18fca1fa441c4e9f81be086240fc875103d202e41e880a9d3b057c1468e9b81c601b274cc7e90fc93a5e431884e9c831ca41ff8e409d2b1ca418483fd07493a4e24086369d2337b443d4e8f8cea10543a34e8d8e520fc47204dfb8e520fcc0b38e8b074e19bc6fd4e8b87e6375a744c0d501713a1e23a86309d0b1a5c39c4e83851a0e72740c50f09f939fe109816d0f3a1e5643b87949cfb1d9c02c4e7b8a3a158273cc12500d91d7e3af87ba9cef1a6435a485b90b619c272bc69b096a1a1243ec7310dba0c6418d8e570b711d6e3ad887c9ceb0a8c3424e738e6210343a34e71816e13fa737c6a501360b32417c88b105d39b62408dd29cd703cc09b4e698a4e14a40144e678e62103c3a34e658e62061c7284e63825a0de2730c4b7096600a272fc40d0e893976209874490af0a1413f8624906f1d7c42b86708ebb1d7441b4e5b81360b3a72cc87f1061395e25c80289cab12c425680289bab37544184e459c8a223a729c60f0c2200a2728c52b0bce16e2401c8631005393e305869d0c49393639881750781392e05b82a308160b9a724c12d06e5391e36e85809c8b21d44264e438ce220d4431885a9c830c241d24e3f8a56179c09685809003168c262882f1116200271ec82f111621ea71dc0ef02291d9e43087669c73111c2424e37807209fc10f824c9c6b0dac1ca4e338f0238c643c879e9c5f0c341dd4e2d86160dca715c5670dbd38a601b8e2782ae01b231ac6351c25389610f824a889b012c22684ab0905388e305860f08cd3886140827f0591387e398829d0d0938760af8e189c3712ac3424e138092384a70cc049050601b270bc2990d4a385625786849c2709a401384869c2315c436f4e0f809601b2706c72d0dbd382e1a383949c13067c0d283468f5721e43d54e0584fe3812703c15b04313816024821f04d11fde43b87f69c071c8c6fe85a7074e20bc3618e018ebe37fe43d87349bfb1c8c3ed87e30ebe1d7443d88370b4a169c360865f0e6937ee36785a89bf30a74167819b077d37de395869d0e7137d639286fd08061d026f9cdf30e6a21ec3af87db10ca0e9433686d09be7197433086d1074a37c643488750fbd37be0338598873314ac39783990b7212e42424ded91161f6a6eac75b111936d6096820c9b6737542dc4cc39b66330c2608db49bbb180c377868d1bb937ae1868346902b20bc28d845b0ebe205429e4de98c16188a6f3c22d05da0ada6f2c1670759077e08d81de9bc71cbc29585e3096a16e26f0c88d1bbf21fc3ee4ddd846618726edc77510ee20321ccc4b50a5616e21cbc39900d60e5a6ecc7270a36168a6ebc72702ce0ea2444c88b1111375629885330051374e30682670c75) (q (ReplayFast.packedGroup 6 0x194432c872f0e5a1c144278043122e1c6c424850d0eda123c27084df0f022fe459b8bfd01aa18040368e29036a07f409c8b67171603a42ac858b023e2094407c8770f111e0638d876d09be138424784dd0dce1cbc39680cd0f0203542fb8b5e8f031c6c26e872f0e5a01b40a8838f0f02203c5ad8cb50c0208042168c82901f1c6c03681390e5e1cb439087310e0a287c2c685371c611e06397872d0e6206d43008419175e0704643476d9092010c26e872f0e5a1cc43828cab17e612440a5876d00da38a40a8838f16fe2e9c2ac858b104a21dc3c48acf036a07040e186010832321a3b6c14b09221374309872f0e5a02ec06d80d516422d5c016807109ce32bc30081b504261e7c3d0887910e21db441480910b1a12fc29b845b08da3242286c95b0cb21a0435d88ad0fba19fc42789170e36212431e86d50e0a15442be815100da02ec17f80db01aa14346558bf30922052c2c5882910e21e84340895b0cb21aec45687dd0cfe21245f98213087210b40da8c6b1d6e31f2286c6e70d12184c3018721091e13845ad8b3715fe052c016858b1052209c4388879101e1e0428684bf098218645a8884108da119c43a85370a9a009c4408b2b04961cd408583291675245e32886591dae1374396874b14ad213e456895b0fba1a0433f86bb0cb2213c38a8ecd189a10fc5f7484f8d023274456895b0fba19fc35d86e70d12196431e86130c061c8436a87050e36328424d884917de03340a5884f0aa215f42c581511052209c036887110f20bfc06d880f0f022c74286802d098212fc30c8c8d108211b423388750a6e1534013888116fa092c39a810b0652303a427c4dd109d22fe50f858a909f1cbc39689589093056c756467f8dce1a24328863d0c061cb439086d50cfe011c022804b09fa213c1e189170e2a15f45ec88bf0d5224c437f8e871c022122433c87f10ce1b42498c74b1261245e33f8045009613f402480470e5a1b5c1ba88d7167e2e9c5978ba309c2245a59fc67f008a012c27e8b3f17b31cb448bc74b122d2cfe5ec8049008a2fac1aa8c2709c22cfa5f5cc5109c22d125ecc04b009231341aa8c22909f19fc022804b09fa012402386d7109e0dd45ec8c6b188a2d2460d8c6717320d5427088d297b30f24396873117b1213e39687310e2a213c1e48bd98e9623c2427c6d5008e012c2be867f008a13f46358c711692319c5cc84e10ab22422340c8ad0fba256c32886590d021acc4278bd917d630d438d86130daa01b4714838f0a9e1344233802704d21cb4340873105ca0b8c20c80b70a2939161098a1394261e325f5c84f0d6619647228681186a1c6c309806d1c52056c5f584d108d92fae5b38bf917d614ec3968c329c8b213c38d86b30dce194432c8e449d7b00cc29d8c41020e3ace4138eaf90f21e02722c72f0e5a1c843408731186a38c60368393071e3296619874b085a10e456c8a6515d6283451c851b060a1c046f94c338e962ad25ecc8ad12b61f7442786b30c7a1cbc070851317b2172a4acc5f712b12f6636a8c3317b2329422a854f035e10dc5f14ca597b21b9c34486030e4218644208875110210dc39a4c338dce1a243018721186618644208875110210e439a495992b23292619c6d508aa153c0d78c329c2726ac1e689b29883125c2c64c33887230ca536ca8f0ec5213e359872f14da03842888513109e163c2e5484f8e5e1cb44274a6d8d6619643408a6d0b2a30d40364a6d8e5e172c340850f14da30d6022804905c92b3e074811e94db1cbc396806d0b260574427c5f712b2213a52bca9f158a11d457549598e5a25644f2c9e5153e173c56249e58ba2175454549598e5e1cb449bcad9125f2a4c2ed8ab88fbb256c32886590e5e1cb43ee86bb12b21c6c4a3892f126e01b42c9815d0b2a30d42878a6c926f1c6c397872d01c214442898c350b1e29b2497c71b126e01b406b892e926f164c52b492f8b9a1c6c49b86810cfe0b944f28411159e24ba61ac72f0b952b3e288850300da164c70949e58b9a1c6c397872d0cfe2b3c28189e508fa295a567c71b125f1cbc49785930b1e01b428985ca952b054c0974a578e5e1cb45788ad70ba22b0a4ffce310ed92796288806d0b2617ec2438502926f1c6c49b8c49087a30d249bc72d0dae1cc41f789e513fe01b40a98373126d27fe1f78ece92b31f7435d895b0cb21a044ac83ef13ca27fc1c78ecb00d927fe3968731126f24dc53783f1148527961f7872d0dae1cc4023804912be23b41bc83ff11bd2766182830913c926ee43a87d092b3256c38a87dd0d76194432c88ad14ae2764567805d0726056c0ab8151071e26ec134802712b2184c39786d50a1e119c2a785ca92b326ec39883ed13fe0b844ac49d98fba1aec28880d701c2016c4ad87150ca2196434089d912b20da4172495993b21cb436a86810e6210641728269004e121454a857912b12a56397872d0daa07fc2be85f694af256c38a87dd0d76194432c88ad0c261a0452b8acf01ba0b3454a82ca959f1a040368e191db92aee377886990ea21a43684a958e5e1cb436a8339049a009c00c806d01c214444ec84851c6a15f44978a6d8bee213a3e3c87f0f8d295e340805d02b605441c789bb04d2087c16481b1059529364388828944b21dc3ba4a1f842620a4509c8710f41276661a844117cd26ee39686d50d02) (ReplayFast.packedGroup 6 0x2fe6393872515b92fce30686511d252f665ec804b0afd2bd6301860515e92fbe2ca871a97d70bfc3ed4be7887a11046be4acd8df21bec5664b8b871e2e2a5f1ca9d0bb62b0a5efc58f0e352f662bf857b089e12125e8c5230a9d2f3654e85d515ad2f2625b80b3010d2ed60a981510e352ebe38b871902be0e525d5c5450dbd2e9e25584fe9747149436f4b8b871a01b25c3c659071a1c625bfc05f003209325becd191996138468b4b679a06370c2708dc096bf011c024837896b733cc69981cb1ab52d5e28786ba8fb7144435d4125871e04941b946bf85da1afa3afc75f0fb52d462b4871a969b180c41f87c50c360cb431e837b0e312cfe37386890e4637fa59dc60d164124f64a2874b12792cde3068b36927b00ec286806300c201947688945109e2cec49e8b0987aa0f24455493d928a180c4278b3b014e2c2446287dd12961d1420b874311aa227c59f867d05aa2cdc35b863d169a17a42f288e5116224f44868925115a1c043548ee8967f25144278b3b014e2c24462894b0e861d1420b83ef113e2cfc36d86850b5e1f7446a889f169b2d344584b3f8fba235401b8039068a0dec4588b4d0bca23944928309167e22b23e8c7d10fbd2d362e6893311ca22b40b38dfc967f1f7c381811b0fa321d43e8835e9613251418f884f014e2cec1f683d31612213c01d850d11622cfc1198938967f018c18f8065072a00e46c8837d11a92c26427803b0a1a397458483d30dd61c8c344874b11de22dc59f830504660a5c213842b16930cb415b8b458f961efe43187be967f23bc45b830504660a5c1d287db11161eec3e282b7087a0cb259dce5f18ee251259bc6510c720b6457f4b33894e3762597c03700722dcc602832718852cae6968ced03963552590c6510c712c763a5894496131d2c4aa4aff8ca21ada536c4090e89295e01b80350022003c0d98a1f8b6206224acc23312b1284e182832c92b70c7436f49598d1a180c37783d106060df430d8931865a210e42188630f9522b614b83c71d19213e01a803905f20a64165484d908221d43de435d86060df41ae480d9be21b423eec03700721e26185838b06891df61358c2c8eeb29b402c472185ae0b741e0468185461014175467f8be61d0a286c60b0a19188e42688751011143632a8622814f029c4a280a70e961cb44a545098b1e15e21a6c8631085029e340895b0d7622b43ee867f0efa14343738613109e06d432c882917e61cc4053842708422f7c5f187150e421e22053c1b50cb220a43288be7069a1c54390806d02a22e2c16e803f166e030c0538ddb0a111c8605d80db01aa14245848b37101a01c401e88770eea028a1a6c8290e362f7c76a843317ce1d2c397872d0e421cc42c98153158a2e2c5758a6515b21bfc28e8df3069a22fe2088a38909f1df4286895b0cb21a0435d88ad0fba19fc414872d0dae1cc43a5884f17ce24c420c871b05fa0b64036815306e9213e32c882917e61cb4398842708422f7c5f1871517f2126c4278b370186142c40688770eea299401e83f3014d213e39880d50f1301b41c982f907d9029601e80a48efb22b44ad87dd0d0219fc35d86e70efa10fc3c44813807a029a3bec50d12b6196434086bb115a1f7433f877d0e35142628585090936123c24a84bf1942325422384668efb1cb43988439085a0bf417c806d02a20e4c1f68c6b18e22e6463080cd093600fc49882dd0a1606d45a48813014e1f9c3be476590e21d9402c48258a163b0402c47898ca2196438a8ed50b26054c397872d0e421b5c398874b087210b45628aeb14ca2b64624851d0dfe0b646f98375061228e23c0c84110ea22023b6c15100d9143626e895b0cb21a0435d88ad0fba19fc41486510e5e1cc42868485004200943b68bf30f0206247448bc916ae06e442747818ca238e4648865910522fcc24485510e0a06d43c082d9184e010445f871b1956052c24b858b104a21dc3c48ed5024e055c5d38acf16fd22fe32c8ed68f032fcc2168c7c8edb13744ad8651115a1f74340867f0a1a121401280211c72122435d86e70cb21cbc39687210dae1b54398876d0f020354744806d05ba0b6c2c9812706f21c6c71483930a9e32923c0c95b0cb21f7434086bb115a19fc28684dd0ca212242428021004a1db43c088bf109d24c620c82fd122f0e3c03648bf915a256c3ee86810d7619fc286865909ba19442448485004200943b689170f0203342a888290e5e1cb43988705126215ac2bb874b087210b44a68a6515b225640fc88bf17562f3409e81690426284c08f48bf819a126c0a588be92b3080c0ce8c609263196436a89310e3615ec0a88ed492631c5421f8c5a922f13743288489090a008401287810cb220a436a85cd09ca213c48b89310af61c5421f8b44926307cc2168b4c922f08140938ed4909f1cb4413c74b13391e063978731036a06243c084e5037a2cca3c0c78116be2ccc2bb81b7165d1e060df81b9170e15dc5e8476d89ba20a439787310f021db40da81891d12209a414cecd10921c6a413cbfd176a2cdc2bb81cb17151e0636a85cd09ca209c38d857b109205443c048279d9a164c3c0cee1166d1db63b6871b1d9a15ac5fe476d8aa21c1438a884917f22ff424d8577171600fc0a0858b104a21dc3c48acf023e2d9c07681971769143626e88ad12b61f74340867f0d76))) (q (q (ReplayFast.packedGroup 6 0xd7a776c3c907e63bb27a1c3130dbd3d062c18ea69e7f120431b4f3d84661bbc30d4f3b860621a279cc66f07593cde18583429e6b1bcc4344f3387161c6a798c6610e693cbe185838b06813cb614c82cc9e570a641734f2985321a12793c16707553c9629186de9e4708cc1964f218a36169278fc45b0c393c7612383469e370f6c1868ece9e330f6c6484eff86120ff477f4f179cc21a1278acc67077d3c4e33585a29df71bac3488efa9e230f040ce83ba9e1f01dc0144f0d8d4e3be44478df49e170c0c3758ef89e131aac6fa4f078d1e1cd2782c11b0b0e1582781c68f1c45159608d84750ac93c060a6812e9dff20e43ae8e991126218c3348df49dfb091c3124efb87ae1cd277cc6050e0221a277bc1130a9d3a5614b83cf1d293bd63b287789de701ac2ce4e7b823639ea778c11b0e0639ea777c309074d3bb66fe83a69dd7054c09a46d18f9a1b42774c4ab0bf13b9e33785aa9dcb056c1cd4ee1861a0d0a71ec3df1c7935466a881bf1a153b7e12386a10c553b761e3829707513b5e0ae859a9dab0c3436f4ecf85460efa761c29d19213b061538ebd855239a275bc23b05913ab636f8eab88961192754c6f110d13a9e31e87169d47193431b4e9384460922744c44709053a1e41088589d0b223472c8d909cd71d7442c4e5d8d3a37a272dc45b1a2d39460af859c9c7b0a741df485187b60efa425c28d0729202e253851d1096214472c880b104216ac27581cb0ac938ee02c87b904a938e617382e9054209a271ac2a3077538c671185a68fcb10043f286ce9c5f08cc4454ba38d162e8a68bcd1714d938964468e5914d9388e71e87349c031a4439a4dff80fa32d26fcc07d017137ce30c8df18a7a379640d88449bb71a7c2318de89b670a3c0364d918a3a356e25285a29a33129c2d14d178a7a205c4194c49894a169a5d1c45b0c312d3634487349013202440f855e959f111c2434a6d894a3762445c6ef169921e63948ea890031c9c40048778e6237e243ac7231be521ce17b8c4890e30ff4751486f96be3a9a436c72f1b6521ae0668ec290cb1bfc743439980960e62431c7291bc921863978ba290bf1cb4536485d8e5a3972390c7310e41216e01f8ace8cff1cb433f4849851a212241ec1511c6920463528e5a87531ca41d446198c061862082c02f020918c63028630846f00c411b4235806208d222ec03308b9117e019845e811f00b40474091805a0242090c03f0241047e01f811e824700fc091411d807e0472050c03d0141028e01e80a2815300f405442578082095a12cc04104b109560208254821700bc085425b8082096a084c02f0211041e017810688f3010c23c447b808611ea23bc04308ed18ce30286328f4f222c3d3476391161d8a3abc8610ead1fc643087f08f5f21843d7477190c21dc23bdc8610ef51fee43088108fd321843fd475590e21d523dbc8710f6d1e36438878c8fab1fa43ea47cd8fd21f323cdc7e90f35111641e8444904320f4410481b907a206a402c83d10092156431885a843b21d410e484190ea21ca3e4c8750f91205e43a88168feb21d442047e78fce1fd2416c7e710591ffe3f387fe907720ec42a47c390761f0a3dcc83b0f711ec641d87b08ea721e43a947ef90f21fba3a8c8770ea11ece43b87b28da321bc368485990da1b423f5c86b0da11e9e43286d08ce3217c33847a590ba19c23b4c8590ce111163f58444843b1e9c10e47638f4a087202cc76900b11d863b180588eb31d8402c400d8eb200323abc75700191d563aa800c8ea71d4c006487f88b61a2c37684c701120b3c418c22d0c391f963f287e9112a1d02367c5d90802059c1d386cf0e4a0ea433786c90cd21d04446887f106216aa1d2c72907490eb639483ac874f1ca41d343ab8e520eaa39ac7230e691d0639287408b4f1c9c2d345ab8e4e16aa2d1c7270b45169639385a48b531c9c2d4461b8c06186a30ec6030c3930b60228c2c97d71a6c5f54a95808e2a5265ac0451d112e9e2878ba696af1a645ab40a78e56029a657c2991d5532ae3958e8490af182c42b4ca5806e38ea650c04b1c7132760238e6a992b1cbc7284c918e6238ba646c27f1c4918d6142863484d3012413444878096121a245c04b0915121602584848907012c2414489809612223a2c72d0e891d0e39687428e8f1cb43a3424b8072092a1e0c731078116e639785b88457184411544538c1e114a31dc60d0c7504c602381308267011c0994137808e04da09ac047026902e602280b8813b00d404e4115806e0452097c047025d189630586248c53182c31446398c1a18e231bc60d0c6d092601c824884a300e4128424d80720932127c039049d119e01d846688cb00ec232446b807611aa234c03b08d111b601d846c87771cc41dd43bd8e620ef21dfc731077d189e30586268c57182c31547398e561ce2626c04518992fe63918bf896ff00e45bf450d8d2a1432427c69b109d320e01d8e2298fb059c6fe8dd68ea31d440064c7781021a12638c4870c1e113c36f4c6b8dbe03f462d4c678cfa0aa415386df0a5f14b4297802898b719f462d4c61828e3af262dc67b010e394a628c025003a12f2626c0d709de30b2624c29901ae03741728e05059530b604080b8964318341338b20984f182c312871905122eba611c6550e2d303e3468233056d2ff656b85d91335) (ReplayFast.packedGroup 6 0x1662859c44708c9134e2698514a16305742cc50af8192130404850ad80e60242722c13d036e391408f50ab852201b2853d0a719f142a60ae90a781a60862852c15d0431428e3a285faa143195434a86b6a13f3f04098509d86c61b7a84dc28b1c1d229e45388a500d94266148839c9f67010c7d950978022005c036509584460c72849c00f002a01b27d3ca8f1f4d420e7e09082a123038428a508f8892119a7d1c1431f4542360a9856d0b31422e30f8466a00309fc8004fa1805e051c24d8fa088f3110c3178478a04b1a6c8124f4d82a63d32844c4ef0d0911ae2f787428897112c235508785ae1a120fac1f51e9942162ac811e857703ac1938104856b0ad433082baa107054c2b68130a1031ee412c4eb3827a03b40db8e45023915ce0838eb30b1103de2b980f702612a560798a94a0ff09ac10d8236a0fb0a441448624a0f713e46fc50798a46163c2a74e6b9cd616a2719c2131c66041a83bc075014141d635183eb0e7141ce2ac8bb0a0e341c4618843b188541c62188435185d41be03e8e52a0cb19f4832506d87164062835c04700923e5a834c0b1010d2da65b48c0318860ca45b85067817e2d52832c2cf1f260b32831c13b01d20472830c6db03d607941bc505181fa394a60ad04d19321254658477da0a21df460a505f86523db282ec039006a0b3a82dc0c520b301cc0474f938c1618447c9505782b215242ce5055819e03045aa505383da0baa4efc35513bd2da68298b7306462da2829c325064e30127bbc3971eee0e6a828c27704e23002827c0330062302a826c49d0932323a825c0c5019a2c7a7d3ceaf1f4d4126017803316f10cf619e901896c72dec2ac8b62a08703140399042a08f03ac6304c4190aa1f841d547678ece3102822ca250141410e04789ff93fe084a820c48f0ec140fe1c189e0a07b182c306903b8522196a80cc60b0c22406281ccded0f8940de2798484a06b185c5f45033827a047a818c7f10f1d40be021803f174140b636c860d0c1e15f42bd84f109093156816870b0e1a3152816cc5d0e1e32da815c66f0b5109363058611051609326f9c68b08b637ca814cbe90a762fda813c4f51f31409617f86ba9907182c30784690b86320a811c83b00b14086306860f0ad6121a80fc0dd0d75403e01b900ea03b037428a501b8bb62602545c5e115154066144824ca02f1bbc30b832c925f1cec4f2892ea02b40545ee843d17ad405621f8441185d32ce6518cb30ab22eb2809c2f90d6d40461488394a01f03c403c8e5282ff20e474c83a682f705fc0bd8028a01b17d43a3500b8ba22952804c67905cd401e22384688aeb15d436f50058f3e3abc0825003850609a2652c14d1949400610f82489fff18ac1458de89ffb036c07184da9ff71ac43424ff9808e0114106487d8dba21f27fbc51d0b553fd622d86189fe70a241284ff18ca21ad27f7c63d12b13fb634b8feb87ba1ce2781cf031b211b4611986d090cb18144324fe983ae33ba7f3c151026921f62dc84bb10f93f9629585789f3712042bc4e659cca061c34183c0853f0a6c14f8f9a9fc717c4096857e94270e1c50943bb86260eea35fc69310061efc26182b70a0a1afa7f0c4c30a0a1ad27efc8550fd51b467c683030da13f761a688348c3318642618fdb900a21127ecc1671eb13f5e1bd85830e353f563968fd386161b7a7e8c29707493f3e231850c9d7b1b747da8ebd077d077e20181de9f9b091c35082c89f9705747e4c0e104313f1e188810d06850b4616882cd04760a7c0144e2d871638b27e2c1590b313bf63508efc9f87196449e806c9f8303dc07a86de8d4b12ac3524fb586320a9c1df445d891a110c0838fb508b93efe31782569c371a84312469f88d2119434f8e1a9f7b1ecc12a4fa19f421d827ddc6ad0d093ee63ff87928fcf03fc193853b0a9e0d144fc47c380b21f0c179477388ba1f9c3b94fb780d6166a794c4170e8d1a963528f289f6b1f9c3c34fb389261d927d8c30b06e1391e0968e471cc53ebe133863889b319dc34182c88997132c26c86849f0f051c07485590241150e2a186de81a303447c34fad8c3e11a27d5c0f90dbd3ea607481069f4f0414002808e9f4b0d9c36f4fa381d6041a7d0ceaf020d1e163d887849f3f0d5410d82589f3b04147b2811e9f370c4401440a580e202927ccc07701a202e27cbc6db06e93e5625a85eb0b713e4e143824c9f23044c1a183471f1f0a241254f8d86060df41964f8b83de3e2606f8e0693db00ec03649a993da0f1c4d44f8780ee02727c2c0b708313e0e29a86de9f0326bc1ea8a629eff17445684f7d8dee1bd45174f7b82ae0cec1ce4f7984da096a7bbc157068d3dd61b581348c93016441d86489ee70dac0a8839a9ee314bc2bd4f6f81fa00a27b6c21b04693dae160824a97072e0c1948c14934b0f541e483d313493d0e01d803509b50c1e3988f42845f0c1c11783309eaf0c4c7ab4f69829e04d2132c2650c753d9e0828f659d5e1e2a7b1c1cb19e13d4e1fb8f529e330a8c78c4f6184ee39f27afc6e91e0d3d7628c8f049c031ba47004f1f8d163c7a7adc7710f053d6618283c5074d3d5e20282a307813d5625284c69ea7046c3818f4a87c31a8c1f087389ea30c4c2028f489e9f099c1bc4eed82ce3bb27a6c0f302613d2e1be830306bd3d261518f109e8f0e2c79b4f458236)) (q (ReplayFast.packedGroup 6 0x35f443381cf2255396e28d8e5aa31f087c165518d83023c6a8c5c6050d52129c42a4f358c0a3cd26f3cde70c494516123862b228a3c728c4c1511d05461e33d86dea2df0c24374916ea30b0c346338850a307116c31e853d0b0645ea8c0cefd0dbd45fe374872322fb146489e46cd8cda1b341d2516f8a3245ba8bcc63d22f145ee1c5871ca2f30dec38e4851861a21428bbc45b13253d163818f44a2eb125c866517388160ef28b8c4a310a945be3818874a2db0df4197516b9bda20bc1e48dfaa2d30124025863aa2cf1a0c16551018a3644028b2c1610b51458e89481bd14d927fe03980c513fd3d9e7b3811ca00b03ac0a19004a2c300bc019853ea25b059c896513d8c0a44f28afc16722523a847ac495b804a009c4ad515d8a0a130a8adc4b51ce137966f2861ca2b31ca418488ad0e0620328abc2631ee93d3e2088f4e904320843f14e49882239228aac0ad01c93f6e1f88eee9cf3082410380ad1cf13d567ed8f5490b314f440d8858a2a71a4c1e286e30466116c40888430c39454675083a8a29f14ac36f514d8d5220da18bc3170051374e3058dd32166120423f8fff00460c547c1514b8cde0ea28a4c3c51021451e1338374a28b115407f853ea28743c48945141a27244fe3ef85a90cd621a289ec6ff10d11da63fa876885370c3c14d513b8526215289cc729106620e44348e990cda0eb2432c16710f1202e23a880b10c9440625385a885370a6c8805137878e0a5c28d8167094e21e289ac4130e8d44ce28d8167094a284c6eb513188ca18aa735c025031103ee07d81889c2b1a6470a4bbd8e4e2ef47354f3b8dee3cea04ec0db013934de349885499e733cc0ec8d3299eb34dc0ec8cf4a25f33bc69781d91b05344607990ce8893112425e4d0d9a1a352c0e38cd29a1b070c0df8d009993343468881d919913b0e1ec8ec29a8306dc6a0512d8a36175c25385aaa2571f3c1af51258dda116c89291298a3612942d451278f4e20fa892cfdd0c39448e146839a847f08fc01450d1880a4342890c4651ffd447e2248464a23b102c8844a41836e2f6a4f3c9e7142e0df4520511b82b204526c7c3d11b1d446613382e293cf0e1c1c189e6a22f146c2d45115808e0114105445188a214d2889c2e3196a0baa42bc85704d11a7e259869ea2231c9c28d8866a21f02dc1044fff8c563ffc12444078626101c1e0510d8546102c1e0510b8d361aea75bc29b1d6d44261518c90a20f03bc09851058612059c28e880d1ddd440e17c869b0d6e0b2431e822d0c371a24373861aa20308ec11550ff861a38f287cc69b053a0b22620c7291881422e1e282331fa240e44085085853241ee34d86849c3f1a6c25a8e1e9c6312947184fd1860a0f2c7e84f158e623c52832d0210dbd38ce0a18e329017175c4054f058e063c12786c7251e19319e3988c6698e3012c6384801894a2002722c0ed1c8940c624890308f37177c3cd4fab827a3eaa805d00b14b1077e2ef81de9ebb1c0c7ae47e58bb21f9268bc51b1a2d396e3768e5aa0bf0c248454ec7808e3b1a15dc145057511e624c84789f7f05048424eff84d6417a3b1c2711f7d18262ec8efe843b182410e46078c121d8a222c60708893db61358f6c9f6319cc83241f783ee41ea7bac38b1f6121963548864814b02f40524f6b850e3daa784c1511ee9216e2f08f088ceb04ec42d40a78cea029a646c039191943ce05b82eaa1170a5c1ff83a49dfb0c448454eed9caa3a940bc83be94271f8c3ae85a890231b94509423d847a2ab4345868914e61724559423da1e63bb452883df053a1cc4343891f1236182c3428df715661a3c53988111d4a08f471e81791ca93bb68798687123e246c77e8eed07d62acc3448aad21f243cc77683eb21f743d45594573828e15ca796c2f91e5943e632a90a10e32309c17f8b8a9ddb3bf44fb830521f6173434390f915661a243478aad14e616fc5558eed130e1d3c3a58ab1156a1d1432a8415184d43e62e490f914e543ee87d85c915661d2c3a18ab4a1fb085c10a806ca1f729cc3478ab321e60fac87cc68b21ef37dc5564efda1e61a1c77e8ab307cf0f9c39c4efda1e61a245568efd0caa43d63a78ab0a1e727043488ab30d26172453950f19d420eaa758c28d1d6143be1438248a1db035c27a81f71bf143ae35c90e98cee13fa873c69b0d71439634185029d370a3c74d50e3810a020c342508b861e00a230fd08b0c3e0a2c013824aa08b084c822879ca1c313d486fc0d70a29437625590db8d321a1276dd039065d3b1e0a78eda86c30c241b08ec707493b563988ed4a1b3105c3a24abd9c7a387c54bc17d02f2394a548c6990956421c5d349938946130a4c7ca91131e26142e7899295232a5c54885d715792a5e2ee85d3152d435e51c8dd315d51e6e0ef879b112a37d286ace53088e1b7c18c8028a1a70d3430e50d1862638d26e8c60f0c1611a26e7c0d31bf1342e6858dd109c2373a6c7c2331b1d3ea609d8fa8a19f05441b5812ea19b39f4415858aa1971194859844909f5432634a8624a18f01ac0348218a18b1d943bc80a0a187086c12a49ff93fe0242860c01700220564036502783fa409a85fce7d0f46084a85ecc4d0d0942ee317825a9f5706dc10944d189a2119207dc0fb1f5542e609090b79f7211ea818c53b08863e1c818845ea00b401410950b582be) (ReplayFast.packedGroup 6 0x303a6e9c305052e08cc1d59039066136de2008db71fa2198c4064db78802177c8d7888d0e8136d643488330b4536b6738868305cd35ee5d1863d0d6d33063928cc09a271a5c62b4cc18c0a1a9c7ef4c7f9bda20fa636c4152349315e1f4873898a7071c67f4bf58c961ada569c1671bae1f8c74c875d110e1cd432f911694831a546f449d98d360b2a410c26322251bde34d82cc8dc718148a643e18ba2262a18bcded1e4d022e410831707c2022c8e14587830238f2045c821062e0a74045818107be10341de4317862e1d3c5698a62862f208418b907523850c5e3a7831710ba2b4c37b903f0e0a0e5c29b85970dc6473451b89d91efa2b0c1f885190b0e46bc63f8dac862f022c2e08a40862b0c5418b46f790420f9c410808b0dee060487f46f7a386315c636919707061bdc410808b0dc61c1429b8cc10b2e46ec39483c907e20c2456185190b0e10e4411899b02360d7c3e7886718a646fc5fa4cc19482022a636d1c310420f9462b86e30e0a14dc636859723761d3c51b8f7d15860e0c1f883090a32161c8d78db718ff1f3c1af811b23ad315e41083e710ba470a5b7c29922050f9e35183e6948346cc8e148238bda3ca2410c08b0b82470c4108e730e0a14dc410808b14820f8c1ed882318da165c81f83970dc617342f6874f146e282c561899b1efa0c0c28c85871eba315c6298e869047217c410ca41011620842e083ec8fab0d7c3ea8822904329041f48b6f14820fa442e8c6d237620843a1423fa26208fa410c08b0b9a17b43a78a371586266c456851910423c12636d1b301152f6e19b86de977b06742dc4a4195a6470c72f8a4096df1d3c4ea4b11807200dc1a34a41948232ac8e14a4194822b4e2e0808a94831d3c04586e30e0a14dc7c08a6313aa46cc2cb8ac30a32161c636915910ba28da43fcded1fa121060a6910690231a5c1f187388117476465591d907c61d34045471390060d34301868b227621fa379c64b1e7d1b362088db48c9f116c50245398bbe2ae2045cc7f0dc64764395808b15062b6453287270a3632ac1e183e9141a0c1429c899d07d6275c14b915322862b940b0869d0352193c51c8e8d0fbe1f2477c8811045a4744575464f8696182c54189d70d262b644a5894f0a6e10443668aeb21ae3ebc6e990b30c9e3ffc73c83151c2217da366c51b0e4e129437186050de63cd47ef88330d5229b454f85cd221d14e61f9915e811747648ed853914b20fa442e83eb0dc61c141cb851b13d20e1c50e83030dee06bc4d78c7f148a129429b819d035206c45de86cd12e219fc2cb8a550b0e35ec6608d13018a050c04581011cfd1b364f48a1d06061bdc3828397070e146c3938c7f148a1b8c1fb86cd106629b48b185cd22551b364f48a1d06061bdc4dd8e7b14820d7a29cd1db23b214e428d8c7f07d221741e186e3035206bc0d883eb0e26129442087290e861d142e683ef0b4620cc41c8e990d9a3f4479d89ac90831b8c63f851b0e2640fc38283970e5227844d386f70612450445691330fbe21a45b78b1117b602348024713a07e1c141cb872913e228844da83050dee0fc48a088ad235e059c3ef87cf1e760d7c5888bdb027a27fa29cc69707d2217481f872907861b8c5188a030dee0fc418483eb2116273445687df0f922104408832f045a189431e864b0e262b4c29c8ef89fc31a2c22d84a50d2e1d0c2e68a6d106a0d344018ba30c7a3f828edccab23b314dc63f85caa37f381c07090249f0346fc7c051d7882e266a8eac5d51665474e72c8f12a3a3192c31251af8e52377c8d7501b816e2e9a545ca8b0bbe406a545ca8b1315385e3978e169bab375468c4c7f8b9231fc8e15111a22222328e3d1c7239f473c2f085d91525473e56c85d7153d47361e491cb878a282a8e4d1c914160f444ea51c987a60f544d351c7933a26442ea8980a38b175452551c38e9a1d3c57851c195222d5a8dfc3c9237b0f1c4ea51bb8e9e298a8dcc72d1c2d46de2f48742a36b17343a151a58be61d1a73dc9e91e76287263fc5bf1cf61d3c63f85c914c6266c89bc40f0e8931fe3a78e7b226e31fc2e487050a6e165c5058ac313360e1c2c391b1072e28dc1f884171b5931fe38285370e9e39ec89b85970dc6172456b8ac31336146c2c385c910ba105c8d38a3713aa0fc463f9158a26f19fc2e4899a9cf746dc89b874f236a39ec3a7885d0b9240fc382839707e61ca429b85970dc6282c5618f7d146e0f142c38c53220939ee3a791b5226e172456185870dea174c2e481b510ba469c51b89d51cf60f1c41091a4a26f44dc8dbc74f1cbe1724531519d852e467289bc74507de1d0c2e6846b0e9e217489b91b50b92059c28d86e3153a28dc4ec912d0dee44e28dac5c915ad422e50189cd21162b4289bc5c9234e2b5c54e913713a946ce2f28742a36310543a24e678bda399a8d7c6cd10cd3f661f98fd8a35b0fcc1d251ab8be6399a8d4c1751ead469e1f28e6ea34b0a5c7468e8b12d9468e18683db1c694686287919f8956136a737c2f9053239ba8cec4a702ce0fcc2eb8878a33710543a3519988b629728cbca37079228727b3c0e902763d9a8a0c7290dee0fc418491411fb5465608b8560a3270f8c8684e35881a38d2899c297078e0fcc899519187d227a2898c03b007218aa11fc23f226144262069108a07f0e1c81f512b97b6)))) (q (q (ReplayFast.packedGroup 6 0x2ad26e0c1e11b9d36be1cc8e3e856f0ae406382b693db17c44f64dad8bae36967118b329b373a8489648558dfa1d0229fc51b08b614fa358c3db22391276252851b0d16116c39286030d3e29b472d883510660d344018855102e2e8c26384c30d4e14fc13b849d0192051c3584d9588b63d5478f480d8e4a0c244068e409a2b46dc56a480b8dfe202a662c5d31b2128965d187810e6927b67cd8f052055225e35786848f3f1a6473a479d8ada165a3c3ca691cb6291a3b3c6550d791ac681186468d3f29b47ee8f1e8c4f068c2a7458d8d2a19548508c230d6a3a7438c45858d363b6207dd0e301f515a67ad8fa8826300740984483896a44aa23ec5f50e850d9e0bb8f9486770c0c3788866810704b42f880b708221b34105833b06ce098c12f847d1ee215ec04186dd05ce21241b9447d82ba01b21b3c4110be2391c73190f308fa0a9418a433b816e038406f8dac85af18f45d1410b8a46163c2bd40a389f613f405b85fa814301c4050402b888210b421c843f041e36946d78db905ae06d401580bb01b603546628d03041201c40ca8d1502864112015c20f222a06d4146802b1b8603340518dc50296126c109879f0f423abc526833b1a2a042c18f836702a21612085c10b020a14ec0748dbf1a9a00ec3b643678296084c3d08a4d073a1c142c6853b13da36fa19dc19506763dec1038705194a14dc2c640a3841e445414680a31c523452051c15f1b8603341079115036a0a34017814304261e743d18a2501460d9c2b48dbf092a01b401c82db1b2a366c13580411cf90d9e88a81b51a06082c4098b670ade01b4009848281471e74512815f036a0a3426e80b71a06028c038806d006a3312015c20f222a06d414686b10d66371c1b38dc50e1600ac0ab81510b0a3452015c20f222a371c24f814b00da38a401d8039005600d468a8dbf0c4e3654662853b0c2e225c13b80c50ecd0d9e3598dc70d620a347588e29007600e401580351a2a36fc3138d95198a050c30b8499112e09dc06290be85af10b42208da5087236e421f8daf051a45c46438c85035e34540a1836700ce05440af915b1a9a37143a6803f01d231846df8fad1f421a7c29b8fa91c661e1c0df81b7105a340c6b4858d1bf20b5c844849b1b851a7e0748143190e321434f821322be1e748e0880f21663efc6e0469f990e32140df81b71a0635a46fc82d70d3e421a7d0c6990d2a1abc358846d08ce371c6e18537004e3e8412582771b293eb6216844105f236921b3c42d087e36bc21c8db90882369414681af1a2a050c0178c87190a0d9c18f833907d236547d6839b219a353401f80e9020a1dfc3c18eaf0f661ebc3cf9171042606fc681804501aa0b6c6cd821b04d641fc12b8e7d0c8201b46e386af127945c66438c85019a02fc6e18d0322c70b5c35890bca19b3f040974fad885a10e46dc843f1b5e11046d2836707d20e2c3a38baba3862bb42bac74b15dd0d9e14681af072a0e741b381b119890d9e0ce83668ad300ec02280d51d610d9e062834b1a2a321c6428d691d6635341b3836d1b3615d436f8fc10ad204c22bac705028600bc6438c851b8a411c6df8bab213e154401d8dc50082011c3828c87190a1b7c38b85750a5a3a6c6e08fad1b86123c6ca826b219916166a68139041e06d410580b705b60b5c6cd858522be321c64280cd018a370c66284cb01a1457e07482131c661e7429d880f1b7e047c7df85511d1237022c2c0e9007e00bc16282bf198a3654062826b042638cc3ce87a1101e1d942c2811ea2b710b421f8daf02a2353421c8db90e8e26740db819d1ad1454e1ef9140a29b2e8c22d8f54a2870f443685141854605d48b94ea58d32443436d8ea51ce93cfe08983469e3b3bec1eb82331e7e22026f3c1811bc52fd61ed81131dc1118628e85cf1a310a7e34a8bf50c96379a123c3e502263b7c1238f1d08c20a7a7e6c29905f20f947e6513f894a215273ac7311ce938563978e149e771bec79d4f1f8dda3c7a86ac69923412e8e3768ba29e7b17ac8ad4f138d1a3cf23f3c37b0fcd1a8602590d4848f1a841f281131dbe091c1678f1d08c2024c77e49318d1a3cf411989309bb31a6435b40818102112232fc51b1e261cd432e865f10d220cc6ec513b8a1e13ea7bec6911ef944e61e589dca2631a74898512b816e140a648c3fd1921414e0bb82049f3b03a47ce501385f2439a223c44708cd16ae6ef8e590b5507be0f790529e731a6c80945ab9e7216aa887c68f22e13e6e2f88f9a9c4b38943a04dd5a00a17546ea5107808e01141025103994215f286bc29905f20b8a845ce99112a1f8c3ae851d0ba21d0433385aaa07302dc172502b89021602802c6ab0baa1d0279dc6ab0bb61d02161c29905c90af615e82c30d092166301845b10b139fe00b8f3a99230c243938167192244fc73f4feb81ea04da7efce9107493e063058ae49efb0f3c74a8e919d221cd27aec94f0e92251a79fc7c906593cee02e81149e6b146c28c8ab89e4f3f444da4e3980d202b471c4f13910221ec434882f1e2539de2878e769e0b049c2ce4e879bbe1d6c79883a497eb1a545fa4e7fa0560eb21dec3e302ea0ef273dc729052e34de2518d369cf3449c5d14a95952a1602732c1870bce21f47324c9187fa0c240b3913887bb0f7464886791fd539ce34687a49c2332341ba4de9909a) (q (ReplayFast.packedGroup 6 0x19cc45c83ed13ba456c4d28c74a2ff19f4339917f05fa0b2c1f689dd134a30c435d844101c22f828bfc2ab07da426c1ea8c05162a0abc17e8c30a2b70e3c7e1513b81ae1aea7b7cb0717ae0abc5e949db859e22e445b8a9686e31d3c4ed419586e2065480a4b85970a2cc40df8bb296132edc5dd82af16090eee36c867d0db619cc308860f059606ac04981991edd06561b8819507762f742198be0877710e48ad419585f244ec83586db1ea20fb47318345032a04340d5902318b50dc689d917f05f20dc41dd818f1ead0eee36d83ed03420d121b8d17f06e20a0417c903505b2053c06f913b20d619f436d834107762c24036509b8c16277450c8a6f078e426c6024371a2fe40d40a786db22960dc2584c95d119a2c245975181952e0efa8bfd06b0db619cc35d80e1230245fc1ba8ea9829e3aa28bfc6730d6e182c306917f050a057438d865aa30341ac36d837306e2053c8bfc60b0ce6183435d86b701c20a147e1865aa2e730bc60182af162545c622a854ea2bf19cc35d513b8c16184489d828705f2092a32ec4a70cb9456e21f8c42a27744ec57d828b223944ee89d8719007241ac30586730c2219647d690250d7601b45da9034a2771c6c89d87190d66405248bc63d122e1c645d5513b807241ac36d80e102ba01b413f913b06e13afe305861100720a1c75f824a8adf1834307856f090d452e06f8ea89803300430b8c1ea28b2a5c1e04afb8ce61ada48bc63d0ce61adc5d589170ce622d449e863d15f319cc35a80e31715245e31e860b0ce6183457b895f12ba2be431f8afb0d6a1adc5c3871901c6245a81ac6db06e60b647cb419fa06a2f4a0c5c19f0316316a89dcea906e944ae17c82caa22b19cc39c509b95ee08cc4ee46338dfe18ca845d17f0fbd41c618283cd065941be18287a6a08b2db429d8c3690f3183443c50238db60b7416d83709e5b41c45f08bdd085e2f5a15fc60b0c220afc780c28704953aa60f382189d3b0c1437782970466303c5a2832c9d031c74719cc55016535ee079906e9a2b370c0594a178e9a02ca50aca17142218fc50a4aef8cf21ada576c08b01652b9e3a58ab295ab1be46ea4ac18a460c1a203c175080d2ac62c78716953719640364a7f8a562502530c4b50a0528d60258045141312ac74049ed8cee13b435a49d3890e44aa31bc6510c6d266601c909a92871bf41fc835c9283011c025858090f3183c242475f8e9e02ca389c0ef1e011bce4468ddf0d970fd47e8466ba296380a2dcc6fb211515d60dc8d02875b174428e908b0b560eb444686690e8112de37d85df0e811206397867b0976460214fc72f230e16e2059c0b315aa0a7c2ba80b315aa12048d98ac0890302cc56a85bf14fe16f45588481133212dc33586cb0de63e6c530916f1d391bce7cd83c914c11b2e54d84a30a321a3c3748f9b14c21ca4811881b15de3cec3558891111a1d6c39a83c3079a0f3c50489d3222a1a6c389914515c119ae2ba80b31a2916de37c87408a4b16dc3a144b79f360fcc530423f8a6214cc2928677047d12060598ad50902208c577448181662b5439d913b053f170457642658a363aa2059d15b15da19ac14f8aef0d96175454d8f9b14c20fd43af8ac122b62bb439485370a3602cc13283eb07d2274c5048fd1060a1bc43ef88690c06181457086f315cd0996365829f15de175454d85d9133217343af8ac122b62bb41328ae71c6619dc39c42658d960a7c57785d91332175454d85370166099451a915b15da18142408f9b14c20c2428d915b15da1ca43d38869107e1f7c45689d30b9237dc35182f914fe35ec57044818dda37dc57042658ebe2b044a18941010502ce14f8aef0baa2a6c2ec89990b9a1d7c560894312821be437e8ae7146a120413289ed0a5e12dc05985028d9721e43658ab090f3456c2e38aec8d97456c57690230eba1b2a3afc29f15de456c57690230eba17442e38ab10d9729b42e48a7e853f456c5768697053d19ae2e38ab08cbb175c2d3429fa2b62bb48228f9b14c2457c8ad8aed053e19ac25284a714fe2a6c2e1846b15622b0428d91591d390a7e8af86cb13323e6c53083c7052e45c48d886030c0a197451a8ae115ce22b43af829e8d973e6c53083c7052e059c1f98f2d1f36298436591b510f145c67cd917114c13cb67cd8a611e5a26648b8c67f23622b0451a851d22b13cb68ad8aed20461d747cd8a6102ce46d4796515fa2b62bb462b85c714121bc4558515ba2b6266486c913aa2b73e6c530913b20461d748da914f82ce0f246fe8dfaa2771ccc5d5511d8c1a182c32d511595360c2c51a899915de216c4468ddf1f3629842ba8aed07ce22b44e950e391060d347895045a0ea274a811d04515da41d481150459f3629843f183c9208a3a3451a8733211321745d55045a04621148228a091f9a0f945b78ae0a08b3e6c5308661079222143758734a0571a2c37387349ce7180c39482971ce5408e3f189d31f3629844568a3510ba2bbc5d583f50d2e3f4462b8a089f5b0a2c1254fa186320a9c1e04f9b9cbe2eac1f18cab175512b6256879e99ff33fc6bf81bf1a8d3d5603c80289e5b3c842d38ab1094a170c53f4f058e5e453a76cc22d1e3d3a7642e8a349cc700e401b83449c8f05d44284e33890244aa11fc4bb095e08fa6e7c4ab2275371e34d8f2c9b8b06c426d4dc38116) (ReplayFast.packedGroup 6 0xfbc7b781950cfa0fdc216842b12e62f746178b9b05d6305c0f28357172522de4d9860b14d63dbc308824f180627ba0c2c67d0db6064c1f783c112023dbc1fb895523b622e44b288b7030925563058955157a268a50ac7190e36056454d43718ce61aec0708fc2832724040ca83711736064c15f8a151ede1b6c3398c5d1d761c647a182f907da0d140878b831f853aee50a8baa98bb0dc40c98a1517562bc445a8673127a06545cd8f431ede1c6438d86d90db61b4c7e18bb502b22a5c39081b118d52e6e3068611050209a255ed01f009219f42058ebb203d0dc67b781950cfa31747c0837108322e6c55e437183260dc41ed8a0ca03f1b6c8c048cd9cc6233262fcb8903962cd25cdc19513562bea4f3c5490b310dc650a81931ede182c308831f18be0dc457b8a6f07be093c8ed89dc86e32bec18f81931ede065431e824d1f022e6c1ef901f13ce0dc480a81a522e52e6e18f8a1503262e6c1f6501f8cfa06544d582e520d20f7c80f50cf91021cd280fcf6f0e360c7c126837d202a0694069815d22e6407a834cf6f032a476420c4fc7806e1844307807d01e200a27c0c67d05c626ac6444f518ce624f262fc39f063e28540c983ed18ba2e6e1be8b9a98bb18f457d4b9b8cfa30d47b781950ce6311c62e8419049a26ac16582e5006a07ec1dd4b2f852e3f7a445cded111528560c983e914292af68ec82e4942b44ac30590751ede18441278a0d23b63e024d5c60d0c22257614282688327064c62f8f6f188625744d58a15165e433a50ac1951ede2854621895d119a433a50ac6db0cfa0efc621895d0c1a398c1a08343030a38148ee49ab93562e5c7b78c43032a10640f3843f17c126ae4d58f6f1886065436d860b0c1a18441aa8c1904d23814142834118ea1c6450a49ab9ede0df4621495d808e01248eb41939ede182c5cd895d002e01745bf88cf16d204542e3895f07ae0f340c988f092bb2e6c4ae438d871a29bc89c8a1892bb257483a8abd119a26ac1e390cf13dd2af61e883c5116e433c4d9495d957a257450c83c5219e29ba55ec3d307aa0f244668abc9e5b2e345d8862f17412e6e0ca860d1ede1b6c1a08e050cfa182c3088b9b00be011412582f905c92e6e7b786db068619f48ef83bf17363d448c38dc697371b6c33e91df077e06543068f6f068238145cd8a6f20ea245c79682e505c607ac20c4b9ba3be3dbc36d834306820f1c5cd9075122e068c7964b9b9ede1b6c7318fc71ca6065430683411c0a0d0c33d867d0ce627740498c5b059a41a416e8713188e30741aa8b9aa3bf3dbc36d8e63068603c472981950c1a0d04702807d032a19f454b817308320baa8eec71323ad476e1be8c038466300a8ecc1eb2029475e5cb83551831473636d83e9239947468e88c9aa387470c5f651d1996218bc61251cd83460d1a8e1cbd50c5e2ffa8dfc499093e324a8ddcc0b20fe307a8d2c60d0c22400a8d0c4851915303664586171819465e58c8b230a762c028c0c18522193dbe7b781950ce61adc146917f18ae465c5c19180a32f3dbc38b8baaa3033dbc33986b70d6a038c758893d175545fe5d78396a05340a45b2515b83521ce20cfc19f17fd276e21b843917ad06160c181851ca5064e33e86db0ce60efc0c989daa27714ec5b94a258dda2892822d04518792eee5b690471775433e33e86db230123be1f888eea0d710e462f4f6fa07a18340ca8611052209a431e867d0c1619cc4a5894f15ca28e47a18a9b07262ed41268a0d12b2275c17c83bb05913d0e33e867305fa44ec1724c8382a2425c8674c7f83d6381a5c1c8b512bd24060ca8a3890530a44414915e873b3c4c63f8fd0832b1844305819520ea2e0c5c3824b1ede456c83590350e321c6c0a98c830d660e7417e8a9a873b19ec36d860b0ce600d47318955116e23347a18233073a24028adcb831ede456c1c5837b05da065433987390786182c1f18a6515ca3a74506515b832a44ae83a89d69edf1844305819520ea2e0c5c3824b0ce61ce438286b71906384c0ce81af0352405438a89d716133dbc5848441186e30f48238b6ca03f22dc45c8a9a9ef740f480a4f01851e4472709c67303621ce25c1c1950b8e345248bc60b0c223c021cecc1116161304605438d9c260f5c1e789ee832b2eac1ce895f071a0654339891722b6036c80f4917873a06541c58a1920da0e3448b86731ef62e0c8bf8c749ef70e740ca838b1432257c1c68917201e06ac33e86db18ea0efc75cc3c514dd0e761c68195122e44ac1ce8eb90ce61adc01a80db116a2e2a1ced03d0ce60e7414686b6873b055c33e86db1ef60e7463a83c9230e23c40c983bea30f00d433e86db201e0efc7a88093021a394a8bfc6b7058b0b140cc8f5707d944ae75c912b03620e32895c38d006a245c36d860b0ce6184463a83d307920f5455e83471ed61ada55ec67b0db619cc4f788cf157a26aa75cceb921a23ae41c681991ead3ae60ca8291071a00d41bd860b207a0e2c1c7912b05da036c5c58eb905f2233c45c88f11ea23a72895c195071a00d433e86730d76037461a8b8aa1372c5463184c118d13d461e483d513650e361c68baa944b1a24512438d9ea2065448b860b0ce641b41c6838b071e45fc89582ab07da426c1ea8c75180a456c75c8233119d44ae0ca8f5120da0e2c8bf867d0ce644ac0ca838b122e))) (q (q (ReplayFast.packedGroup 6 0x46820f9c27118f2054460f8041005e19f4306860f05da09b417281fb0fae07cc05780d301ae12145f48c8f1916050c82041f382a209c463c867d05da0b940fd87d7183e09b402087c101fe00bc305860d0fb22fa40a18761070207cc24547d982a209c463c867d05da0b940fd82188faf02ec179c0cb04322fa20f9c70505da0544023838119320a4438a8c8300da079c0f98039006a2c24179448ba07632621cdc49b182a1f64649427184e219f41f782e284e30fbc1388745030909c639f8c97051a054402a8c1f0082214c017839507361f5c647848b04e2324c0a3849b03421d82138c70520421c546458c99182a18bc13886468faf0544146839b0d66038c38b90970ada04ca245c6db0c16184406680c917d22c647b58e0880ab307c3eb836b18f222dc1a587b50db21b6c369860b0c1a122c02a81471926419464590bb19321f6638a903a89170dac63c834b0f6a00bc305861103421f6464c83810646095410d8c0b00724064144824b06723b0c631848b169e030405e89988917011c306860f1af62f141d08a5f0c5e322c27c857709151f664aa8151008e0d2c3da87d9052200e4036499996323dac61b41a18c161844135826d04e2302c61b8c99057e3dac0d08b1892ab0544023895504d609b46058ebf186d255605d834b00821ed4305860d0ec20e0464c903b20da1f668618c0a8faf0d2c60f80410f6a1e2c01786db0da618345ce8379027603a483181210aa2109461b826d0f52325c3eb8643017631c43b08c8b08e63de2321c1b50c8608645a781bf17d11f5e09d80e90242154436d86d30c1a057c6388c931f0e322a321c1b504322fa406581b70ec22f148768c8f03ee190a3d4c5510c1a183c2ae84871915109662e841b836a06fc7c48be887130a34306861104d20b641b682db069631e45ce8b4f03ae418a191c04104e21d82137c041007e307c1b68b9c834303fc63180890ce61ce421c8be902b6037c0d090191d063ec460582b3065222a47e141a18db625541a3418b8c22182c144824b02aa32643599025191e26643214155a09a124c071841a80230324647400184de01043058611002200dc21283231366062c21f8be901be05540d083890fae1f643d982550002086c73e8c0b050e3dac58c80bd169e0114036418b8272052409f8be9173a03bc0238c2f031519060208c0b209e086c71d4323884a004401b826f008219ec33e860b0c220d2c1aa834f173a31e402380ef0e26394c19181b503f607cc0438be9169e2f147b58149070641dc8278ef4884b00441bd82530c1618344d98ae1173a3e5c1aa842519321c6451e8641147d10961bd801115c22e741aa89b300ae014c33d8f010e361acc0ac8c8f0f52123c18f8c8b084a21e48108ee295c300dc023814d070232647808e9b0e3615bc6478643891e322a1c1c0bf18b90046008843f17d10e068df849304af15bc645401186f623bc3218355173a2de4605832704360514824826f04a601041918011002e039c0a789b3020a1dfc3c187b30f5e095c8dd8383070239f474d8641193123be36d82bf06863e4a321cb79028a412413782530082302c10d832704aa1ed43d987ab0fae46ec1c4838311de1d643218c988f5309bc7c98c0b043609543d987d7209e010421f8be903422b845bc814507120e0c38287a90eb12b8621f8a6b83462fa20d0c31f1f26302c19381a08703037c1c18381084926ce53588ef8e0a3c023d4cf0118291096647826f00820e243eb87d90f660954000821b1cfa302c2478039050e106e7078c8a8703037c137804106aa0e041918b9d0022005c07380ef16f2412408287831cfa36cc60a438384de26cc605821b087a30dc21f838317d21ecc4778255173a0d3c0a7914b18f10e0e21f8be907062d3c05e8b190866300a191c34b06aa0d3c5ce8c79029e079c09741a186462de40d08c62870710fc5f487a907061f5c4d98c0b009e09bc16e8c79069e106c1c48c63064e06845bc43839366302c1c383831eda2e741788c3715c22fa421280bf18f2317616e8b4e95c331745a780c315c2323a62ec14f185f079474f49b3936630dc06580c7085e2fa458c8c03834a318a4d9c2bf0866318a1c1c383070e09bc605821b1eda095417887b9186e1e444d98be915c2323c0648b83834e2c62570c6b314d71c3464c49b3886208440628c6320c62c640d58b7893470cf480c8b79063e25ce0a1810492d3245c155808e92cb46945cd8c4b087630da480cc71191523be137835504a923360b98e52916f325c452c7470e431cfc0c2418b806e062a142c74d15c10656142911c8327317c0db81b9165906160ca88cd03260fbc33e818505d610a439089011ede1b6c1fb83dd114a25a41e0837d1af62e4c1ab8c16885319f41dd418583260fbc33e81850777011402482ea830b064c480896511de0fbc39081851ede065433e860d07e227bc53783d306fa310c45b82f905c60b9c6178e0508520eec0f28bdc92cb064c1f7867d0db63932390c19307de065433e860d0e423814171895585f2245a390c1950e4223364d58b9b15f51c867b786db068a398c480819307de19f417182eb008a3f1c390810d1ca602c41eec3f707e225ca0c2c193120206141f88954830b41d4480819307de3dbc36d860b0c220f7412783f7030a233455e896892ab064c21389010326) (ReplayFast.packedGroup 6 0x6445f44071802210fc625405584fa09e464c86b3186d00460088c3700aa079a02bc68b0c3101560c880568023015c0088eaf0c16184402a8b19006a01e47b581991816318c194818d17d2050c08280e701d2394c0238b9c80ab015c0088a8f02aa04ec5a78071011e0aac48b8c0b0566318c084815500222a3c09d8b4f00e2023c1558055122e302c3598c9904ee02941098eaf005e19f40a1810501d22e741c087651cfa1de43c780a107120e6c175413b82aa029402a86b31932015c0088eaf008a09c403e8c0b04ee04ec5f48143020a039c0748e53173a018c0f88381025e0b6c1a58641183d055602b80c5017a2fa45a7813b82b6078474f40a580ae0c7c80c8c0b0652318c05280c50213063c5f440a580aa015c0088a8f014a023c0388b4f21da325c3a181850e7e036a052c31f2032302c02a86b3193209dc109802f0466029409c815f192646fc3858648814b0c7c80c8c0b0652318c02a828d0d6608cc64c827700ae084c017860b1d061c140c78be902860554324405780aa00445478bc5014a2c640c58c3702121acc02b8c98821307dc5f48011151e2f140528b19031630dc0ad80eb00aa3abc33d81050212013c0a3813b0a6e42b46498b9d211a12fc848856f0a0602dc74f405780222a3c5e280a51632062c61b828d03ee2fa40ad80550cfa0c7c02b8395009e04ec8568b9d097e42441b6836b21e63a7a0c5c0c70316416202bc1f717d20c7c80c8c0b00ae056c5e280a51632084c0088a8f005e0a3474183950e0a08c405e8b4f02b60b6c8308e9e846309dc82c82330c91015e02a81f717d2056c5e280a5163203ac0088eaf151e182c029805720b20b14082818b18c630dc15f828d0d66302c64c823302ab24e40aa41f7978a029458c80eb042601540088eaf151e00bc3058143018a416c4d181050316302c18f8c37046608c414686b3193245fc42e8185050a24e4382838f02aa1922052cbc503ee0292109c04104de469460f41f783ee30dc1098c03058b03ac0088eaf020a0c7c19490191815084e0ad805501ba00d400887ab02762e7470c8ec7183e0a2460581a518c60ab477f41f780aa00d407580111d5e0a340fb810502763b1c5ce41f78c22182c7b58c0b0652300a052c055178a03ac0088eaf17d2050c082831f2032302c1948c6303ce30dc14686b322fe384c1624055814a30dc02a81e788822fa202ac0a5186e00440d08a8f1706062c82c80548317182c30882ab055e3e3c60540a580221eac0528c1f03422a3c0fb8b4f07062c64038818b17d2023c155891703ce302a0c5c1f7169e0e0c58c80710022029460f81a10082062c547802f028625a4605826b0eca1e8410981c518f20e6e0da842503722e746888bc4870707dc5a780a5183e0684020818b005e182c3088f6b181609ac1c18199178a01d40d28be9028606e486243838c22182c7b58c0b00223abc63183290336069c5e28be905e703ac4b94273865204120fbc0a5183e0684138818b03ee2fa40a18c0b04d60b7463c86410e8a0fe40c24271808a0a340088a8f0c16184401c901904963dac18f82ab16323e9c82c813b178a35ec5ce41f780221eac0528c1f1816069c58c81e78352318c1598efe8343323c06480cd1632069c5f440a58316323c05280cf018630dc16d8b4e814b02948d2836d173a04ec1b48c7904de00bc73e878f071210ac61b40a5a34a0da463c836d173a02943c7877b034230dc16d8b4f03ae204c26e84e110f2322a0d0d1a506d231e43058273181638dc19c841d18c502968d2836918f20db45ce834b0cfa0e248318c3705ce076c0e081cd04e6325c5f48bc51816034c0fb8039191638747c38c9280231e2c00891a506da0da41a58b9d18f2418c0e081cd17d201560c88bc48023307c0528b9d0276068401780410f16079c3b080bb00aa03fc0088b1905e609c464742f38db6182c30880cf019a30dc5f4828d1ed606940ad8e0a84e3004458c8035183e02945ce813b034200bc020878b03ce1d8407480ff0db21b6c369860d04e2324c8168c7119163e1c7df835718f2109461b80cb01822fa45a7804500ee06348284271983e02945ce813b034200bc020878b03ce1d8442986db0da618340af81f3193209c42a88c71191618bc2cd87050c8d09c60af80e9027619d409081b506ae31e421282f3186d079e5ce860d0c1e062c0f381f31932124c6458485090e13c42798551192e2d3c0ec867483e70a4438a911c83cf1b6c369860d03e6324a008cc1f014a2e7409d81a1008200bc36d86d30c1a079c008815f02b6324c5f480c50ec2062c0f9c491205a24020f3c77701761d840c580d701c22d3c5f481bf0141062e305860d0736323a008cc1f014a2e7409d81a101d20104017867d002230dc171818b169e031c3b0878b0db61b4c30681e7023e15443d48c71192e322c100848f08e611c464784f51305079e3218c97039e070c5e28be9031e10dc631418b818e1ddc05081d90c86325a008c0a5173a1ddc0088b4f017a106c05040118022036e16e8c788023307c0528b9d0276068402087b50f1600bc1ab825520c6086c0e681db18162f1464b8039031643b40088760814b1ddc1388c7903e630dc052828d02a2011c641806d036a079c0fd803517d22d3c58c838301410296306860f01aa038c06d8b4f191e2c6405284dd09c2)) (q (ReplayFast.packedGroup 6 0x137427a84f305560b1416e87470e423222162c6110196182c7b586b300ee011401a8e5301ce06ac26e84f509e60aac16381bd05890b1e16d800117722edc5e3847904361ff43dc8762858b1844065860b1ed6137427a84f30db60b6c028800108aa19f430682dd0e8e0f0405b8185058a300430b8c0d08f2302431787fd14be1ee41ff825a858b182c4ca42ab8db61b6414f80cb05b6013400080330cfa182c3068c2b18262f3c5d68ca31972086c15584430c2e18bc23c899f15b61fe40fd8753078205ac53342ab83760b7464241ab835606d40db81c31f3213d45e7427384e6047a0d5c0cb00ee011401a8e530db21b6c08b80fd05ba06ac07380cb05b6011402780bb206604742a8807905560d5c1aa8c47051a055c75a42ab81ce307461083511f7e305c614828d218106ae06582dd0356011416d86110c163dac028879105560b1460e841f18310b1601a80bb06ae0d54623828d1c4d0aae3dc82ab083e30248618c1c855730648618c0484e71e3c3f484768197032c1558272857706b407e42ab841e06c44ed8c30850b03147d18f5b215909e6137818b205d09d633e860d0c220a0c1348e1906d2038c7654071808e01c2139c0cb018a2c3a138c14b027a2ea2137c0430082308212bc0cd20cd093604589f6846b32dc8398ca684632f945e982db17aa086c0738b650db21b6c5c480fd06ae06647de8be10efe09ca0f2c6d9043207b40f2858084270ffc0c241f9942e06120fbcb69119107d626e91c683e3137449741e79636139c59241a582e223320d0c0e103a2072c58b8ea91605062e1b691a48003062c000418f879e1cd20c5c60b0c1e119c2e28dd082131c3c05940f38ce63c0435d40ef996603bc2a98557174103be64f855d1751036e02380f3025d015653c8a4702ce25ea001c7170e1602ca000c00116f2000c07785510212324c06d8577191612440cb81af034606b45e28c6317d22c640a5805520b61dbc526801082e71b640aac047009615f2084c0ef000615b406d40f18d6630d2077c00116f203bc42080db973a00045bc819703462f145f480db021103be001800116f200dc33d867d01e2011c0a680ef03ea07f472981ad010d03c65ce80f102aa2f12078c00300022de401b80f102e607e42148e5282ab00045bc81a3036a04245f4413b808a3c3a084c13d01da00045bc81af035a318c58c807300aa416c3b7876b0f1a1eb43ca811d02da0d2c1e2843112ca312c60f833d1eda302a06dc00116f206dc0df8bc5014a2d3a038c0ef1ca5000e64b800116f2000c6498197035e068c0d68bc518c62fa458c81bd029601c2052c0451f8d01e6306860f090d000e0018c9700022de436c81590a9216644a08a6b00022de42a481ad163205642cc8551032e2f142ce80370db606f40628e45173a03bc6528c5b035e3ad4631839118960d040a4828720860ac461b4003992e323c03c8be9019a000c5e280a5173a1ea472240a580f22fa40008b79014a06bc6318435083e036c61b40a580022de40778037008e000c0d68c5a80f300040d18b7880e3410c02ac2ab05660ac46058917186d00462c4808b0b15000e000819716f100060008011189603fc13c8275186e23bc605400180aa0044625814500022e740748071163201e408281a1000501e60088c4b0c16184418f8327064a302c63182c7049d01c60008b9d01d2015464780111896051407f80c90006041419380711815000e074803f191e00446258145005e1834307877f0f06203c73e8c15091e322c243855102420d2c1aa89ab183d000602a8c8f0022312c0a2802f008e01e405287830002000c5a7803d0ec21eac0848c0b064e0aec0828bc501ce002411a812f16320acc0ce8c62825f184430780351ea9042602a8c8f000201e40088c4b028a000c5a780a50f0603fc36d8109063e0d0c08280eb033a2f12084c01101fe23bc61b803d18960514017860b0c22093c15587c2800701546478001014a1e0c03c80470022312c0a2802f0c1618440848c370006302c01c8d7b178a03ac082831f064a38dc126824f18c6307c64c82ab058e0c8c58c8a8f0141000e0528783021230dc02a8c8f000201e40238011189605140178327057604145e28003001235ec3b080350f562c6415782348213011c0088c4b028a03fc4778c0b064e0aec0828bc501ce35ec0f88063204604ba000c0111896033c0618c37169e000408440a580aa0684052410985b6307a052c02f00aa323c03c80111896051473e804319161fec306860f090a137428540798936123c12b8c9280e323bc21e8c3680ab004407f86db00aa0d14477813b186d015602a807117d1015603c8bc501d60044625814500aa04143bf87950cf6183430780e1014a000460f8b9b206a053c8118219169e06d40f4812d233601d40b78c9713a62792052c109181601e45e280eb0022312c0a28055020a1e0c3b88c37014a2c6415780a0814b30dc0088c4b034a029209dc43d1895042603c8bc501d60044625814500aa04143c1877101fe182c30888ef049e30dc15580a116320b1c052c42f18c5028603980c7011d015603c8bc50022312c02a814501fe00bc36c86db0da6182c30686110c1e0c9c1928c0b18c600e4477824d16fe093c71b82c7186e32641558c1f1632031c02090590ede1d947d98381191640dc635407980e2) (ReplayFast.packedGroup 6 0x3458381eb00ef229458b4071801a2c1c0d1806f163601e4000845500de2c6c0388b252042465c5808b030aa203a40068b07009e3ea43bf880f023e01dc0c88b0480ef07340e58b1715fa08dc58f80cf05ba2c3a038c06f1636003458380bb0db2173403c90a50af501be58180010db211bc221804d160203a403785cd0aba16040388077014a2bf40ec84e704e502962ae800108860034583804f00a602ec6fc84dd04e611dc0ed87ff162e1e4c1708121161a0d547038b1280ef01c42ae8b05039e262a038c55d0b9a0004221846f001a2c1c36c86db036a09cc0f38afd03d607843a3829f03e20612037c04d001a2c1c592806f15fa07b40388b1f019e2c3c16d8b0d00ee2c04581800108aa1b6436d815b02ba23bc5899035232e153c5858345064e277a03bc00d160e02ec10c4071964a0034583806f15fa07b4026804f0176438425f90a516062c04074800108aa465c22e406f809a2c0c037800d160e030c58f80c1161e2c04027819103522c1458a81a11f3a0c7c1948f93161501be0618b1f01822c3c3598b27001a2c1c58080e90002110c02780530aa215642ad8b2302ba166429b8191160a068403a8fa908ba1dfc3c187950fe205bc22f86151001013600681a3160d00360298001018a02fc065807720962bf435982db164e2c3411b8b1b088618bc0068b0300e22c1407681b7009a01bc23d8fb9206501be11b8b1b0aa21564591815913cd013603b80c5001a2c0c029904b017e2bf406582db161a1acc5938237163618bc0388b05036e01340008443008a02ec36d860d160201bc2ac8b231d6223bc5898345206a2c2c193835513c501c600082371636110c05290ed16022c940e1855d00df42dc33a400d818a01dc065904b0d662c9c05f8afd05b62c3411b8b1b0c5e01340228d7b00190136000860b0c1a00e40268950801b01dc06280cb017e2bf416d8b0d20961acc5938237163618bc33e86db0c1a2c140068b15077e297c1d082dd162d013630b8b0a801b003401b807100ee031406580bf15fa0b6c586904b0d662c9c11b8b1b0c5e0004305860d057e2c2c30b804d03f608444cf404d960a182c3068b17037602c44cf400d818a01dc58280cb017e2bf416d8b0d20961acc5938237163618bc02280010cfa1b6c305860d019a0afc5858617001a254416e8e53162e0f040dd8a5f133e07f40948747042628ea006c077018a032c05f8afd05b62c34585821b0002412c3598b270c2e2c040758237163618bc221804d00a600cc305860d00de0b7458b81bb001a1d5c4cf87ff0f2e07f423c847b02de173c59240cd841e06ca03bc0cd00ee032c12b81b118d20b7420f8c7a80ef1844065860b1ed602fc00086b300ee2d8459c8617025e2d4c0a6825916b20b140248b9b05b20d2c5a582c701b6062c598871d16860aec0dd87111546268423a812d15910b1e5a58b5916a6083c00086d90c162cb42be855920620704594898d201e080a162c0bf00ee09645ac812f16a6000406586b316c218443058f6b1672185c3068b3d0c5e0b1438b8af2858b1acc3858b6085772d645b0860b0c1a1c745a1871115e5096605f8077025e2d4c00080cb0d662d84308860b1ed62ce430b80350176183412c8b2d05562cf431789531d6240d45a18355147509660a68001017e01dc0978b530886032c3598b610c22182c7b58b390c2e00d402980bb0c1a011c0a98eb100da2d0c1408b3d0c5e2a8412c87f308be14dc84687430ffa2d740c285db08f5096610d805300a21ee43d8883b04b241fc1bf8644829b000405f8077025e2d4c22180cb0d662d84308860b1ed62ce430b803500a602ec33d84dd0a060aec023814d211a054c29b806d08be0a043f68b3d0fee11e20a6c03500ee1844065860b1ed602fc59c812f0576011c26e8b5300021acc5b0861700a602ec22a86d90db62d641628b3d0502062c0368b43029a1f9c59442c58002110c30b84790ff21eac3f7907f08be0c7c29b853b194a2ca215dc4dd017e2d4c05f8b2d0002110c06586b316c2185c02980bb0c16183415d8b59205a156423b8ac712561fe431787ef167a117c5cd82810a7640d4036815716510aee05f8b2d0002185c06580510176182c30682ab167a11e431787fd12a61ee47588f9f16850aae0248b9b1d6240d2139c04f00a609ca097c00101961acc05f807716c218443058f6b1672185c05d804b00f221e4278812f017e032c03b80010d662d84308860b1ed62ce430b84550db215bc15581ad0a9d0aae5ac8001055614ec0d68b288557182c556412f96ba00d410786d90c162cb42bd81c31d6240d45a18b9b167a0d544b7820502e204ba11bc4f310f101de0cd807683571bf418483ac80ef011401a80771ca6032c308860b1ed60aac65a82dd046e409c0d58f2918261c8460442378db21b6c15d41ab800206ac30b80770556032c65a8045006a394c16d86d90db6182c3068071204e04ac14f8f2900f2061411b8b8116d60b145bd423780ee32d479481850db61b6414f80010c2e06d402280351ca6039c16d860b0c1a08dc19481b118e6306463282c5951a18bc56d4237809e014430581050efe1e0c3ca87af20fe08dc5dc8c2b000e2a340b741ab819601dc15582dd196a06ac3598bb11912409c794872119710aae0d58045006a01dc72980e701961acc308860b1ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x30c34588b1011a231439e83d1019a0a5c203900a819b180c41b87bb181d02361858e63011a0db40d4820a819702dc20880130b9a43cc174868313a639c43598fae81873dfc4944075816e104400985cd1e7a120c2438faf04ce01d2060c035019602fe029806d01d203042e6805300da004c01a841101d604b406680bf1c7e12143068faf018602f484c40ed82ee3252075c0e900a601b448685db124903a6029807700d90306060893281b71bb46f940cd86e60ddc36e8267090a1602065c5cd016e1b34208812d0322082a061cfaf04ce1c541bb40c18baa243205fc12d0af62f6436e8f4e81773c4c1e58de880eb1acc174403580a601b444f807500a601b401a80ba817b0c2c78240a988b6377201ac0350076173489a80a900ee177c57689250fba378c46286f10b8202f486a88f6817b25140b0868f030223942008305079a3a441d340bb80a601b42e69135129601d4029806d006e00ec2ef8925123641e42dd80b30e922512054c94b0bc22432052d16b15a621ec798407987d601e203ac05300da01d4499408d86162c4203ac05300da01d403b407985321a8c82e40778b9a44d44a540758bb2227a029c5cd226a014c4a7406f8092011434182ea80a71734029806f00ea10447fc8077121217440bb890a80ef176c493407580ea226c2ed889880eb177c2f0890880df012c02480470b9a160436e852b06f2104403785d90bc2242a037c8990baa2272029c04b009201142e68503096a439417584111142176449a405183060c6c886404f8d163fd2007c00f1b9a13846e5400f89ce13946e44009801a002400781a7171101362788878801f00240d680090336003c0048035001a013c05d800108aa1b6436d860b0c2203f4037804d16ca2cd407480c301822fc45eb8f6b0d660aac5e9819f17aa06c45f08329020a1e1483f404d834e0022007c009001e013402881a7001a013c0008bf716ca2cd45d9853b01d2030c0c9810717e21dfc8168079101e3efc5f640518c22182c7b586d9000211542a7800d0db606340cc8bf716ca2f4c59a8be1068e14ec19480c313f22fc4359819e809b1844004860b1ed6003402780510db21b6c03780fd031a0b74118400f801a003c5eb8bf716ca030406780e9166a2fc411b8bed0ab20132007c0090db21b6c0c680fd00de003c03a8b590ab2014a03ac551018230f403c85591871014e5a08b5300ea4152007c053001e030459480e9009a2d62037c0350c22183c09d404d80a6000429d8572801f000422a8c3d16da4114074857280130034027800108aa1b6433e8673009a031c007806f205a01e40048c3917ae2e3c61e85590c4e068c0d48b6d208a0b34074845d011a26fa004c06f001e013405e800d017601dc004834b173602a45c48b3517aa0d5c16e8be4801301dc037800f205a01e402680bd001a013c02980bb00120b6c59a8b2d16b22d4c2ac8e07036a048c3c9882d0021002603b806f0d66003c8168079001a013c02980510176000405280a917ee2f548e18bed0886156423d90b90ffa002484040a98d661b6c0ad8e070e2e448c1bc841503f1029603b806f0d66003c8168079009a02f400680bb0db618345c48b2d1e5a31fc703837903da03bc516407780de003c038c6b31d0101be007804d018e02f4064800d01762fc45aa8c3b00de313c654871b021101be16d8c2519522e9436c867d0db6056c63f821918f60de40f681e106ae32b42bd87470782155c50d83f50309003e02680c9001a02ec33d806f17e205740078071204239c410c4071801e013405e80c900de2d540068bf102ba031c61d867b09f607b474f400f80de013406480c7187602f45aa800d17e202ec16d8c25008a05745d280010c1618343078485001e3ac40368c4f206a0a1c1478355182232c48e886171475003e64d8ba50db219f436d800f017207bc79481e1195a16040c2829f0aba07c4483406f809a031c05e80bb00de01c45a0823700ee42440ae86d9043217140f680ca80ef0004038804d018e02f45a082371872110c5c7806f02ba014c36c84dd09ea160461f85990aba14dc23b87f91d5e3ea42a48b6c80e301bc0ae804d017a02ec000860b0d6601c40258237165a2d84052903516862e6c59e835500ee383c1438b390c2e28ca03bc0010c1600e403b88d8814b057405d80010c160a3475880391672185c768407182ba029405f828d043206d4038804917360b6c1558e2906962cb401c8b2916723d9c19481a9168d01c63598071015102fe05286b3206a2e6c06680a996c22d4c3178b3c814b1acc05280a9017e0336359815d0e32079476b40cb8b02166205fd0350002182c3068b2d16c22cf45a1835511ba28ec46d86171d9a0a1c59c40a58002182c30682db05562d8401c80a481531acc0ae860d00e22d8449f80010c1618347588ebf014b254403bc617167101c60ae8219051a19cc02290611d623afc7728395239a24f2037c04d018e02f400680bb00021154305860d166a2f5c02282370d660b6c5ea91c300de3ac401c819f12a101be5ff8b890c1a2f7481a871906aa1c3451f404d80de2c6c0068b0700e2013481081ed15fa030c58f8075a05a01e2026c071036a01bc58d8b03001a2c1c306860f00f215440268b01090a19d426e878f0ef6029457e807703c62c1403a80a880ef01dc59240a5964a) (q (ReplayFast.packedGroup 6 0x4841ae8f8d095a2b94129822d0e7908ee4a7823a8eef1db431985450b8a171c2de8af1129e2a0c56c8577080e2674662875d110a1dd411dc3d307aa283411d89d68eeb2bc42418ae50a1a2eaa3b6c6330a462b123b1c6330a462b1437a80b30dfe18cc2a080ef15d518ce3a5874d0b7a171c5fc85410a461b7428b85c50c65030e18280c28c6702cc5618ad715021dac2528763106a1d7474b87170c662754349876d0ca22ba2319c63d1126194457486a70b6e18cc1f7825321ad1dce3258a408edb224c30286a70b6e1e941f782971e92298a3b5c5d115ad1d8e56b8d5b15010c5613383148e93163c059473d845619e431547218d2e1ad2388c3bf1f6a1b6c18d86148cc7199c3318db48e1f42bc26087728b4b17642d2470b8c161b7a366c2371e82396a31dc30b0681152e0ac854b0b3111fe1038f8504090c5631d847f016e104417582a505420c5401481291e9d0cee19d888c8d4b13cc86f46a38ca22bfc7f891690e321c5c0af816e8abf18dc328846f0e2e160c2af46a18ca22bfc5908281175d16de35385b68cbf45448804647894e04bc880866121e10a0614782810c710cae393913e856b195435a403187f23752017c305005a00c401786cb0fc21f7c3df87c9056a10f419544e98a364582136c331168a0ae2063c3551ecd0286063826d0eea028213ac6ff08ea1aa42e784a70a3a20242744013802609d2322c0131429069600981a48c87004c75a464180262af2318c013152d18be0098af88c53004c414462580262a6a240c0130901188e00990fc8107004c041458d8026163230cc0131d49091e00982468c2b004c78b431580260c522edc0131cc9170e00991848b77004c776458980263bf22bdc0131d6115e600986a082f7004c0bd42d180260b422bbc0131d8115ce0098ebc8adf004c43e455d80263c522adc0131ee114be009852e8aaf004c6334553802631aa29fc01318b514260098b8a89cf004c42444e580263982270c0131ca912b60098e68893b004c7294493802621b2247c0131c31122e0098e0e8053004c014406d802601b2241c6e7169911ee391865e88f31bb47f042658e4e09921d6c6fb075911de345917688e71ba46d644718dd63c7222fc6e91b4902ee14b80ba88bb0f2c74e44438dd641c20c7c691031d07d639d81f488531d346e1442581a631fa20fc5e71b5d1076376853e88371aa440544158d1645321ecc68b1b290e862e98ef0858b0f2c162439b8d164492065c40501950e2613590c2870717ac24143818c1e12b21bfc5e914c109ce291827286db1ca488243258dda2162191c6f919810b4e3748ad2858f1c8c88742c58dde374a15fc013051e3b32062c4c1018908ee00990ff07b2044c0be8deb047639a215dc0130cfa4512155c67709f909ce02580470b1e15f212cc74b128d095e0e281c119b508de5368fdd174508c65ab850f0956183c306848709f613f416e87450b7e17ea109c0131cee2d5c147850f09562e9c27d91c101aa383c36c911d0b262ed42bd4211802638143288f390b1a32320a8c56d1dd503de0a880f71f4a4332105c30b1e4907e634c8637167618340538aff1fe20b4c2268ffa80ff313405c851500fe436a0f8c013215507ae291850883cf15e42be812d0bf90796318862309d1078e2ed85e11311031606290ac83c31bbc1e58297017624c4211839c83430a5c1e391ac833326744b683ff12e106360a890cc830b00c47b04183905e37b46fd417f802601b4758828f0e3105be00980e31d363ac438c414d8d2a1954312413b8026011c3b6412f8dd2388c88b41239fa208cc44541218dde3c8a007c00f1a0e342426f8d04823f1a5c35b41079b1a0acc65f40e98606030a03bc6e90d1e388c536406588b600da031c2a3080a4462030c651175d00de77d87811bb9004e01b8b1d0b9223dc074806300c2019403b80130fba213c8988107127222c446282330d3e170449940778b8203a434b87390786213c89880370e96041c46a8939116224cc1f180770dfa180c376851b052e2032084c6ed0939041e48d85c7163a00da082c6e71e0503be328871681d71bf440640e981661d3401b40cd852e0f1c1d240cb85463d5c1898e6d04ce43cc4374039a02e377201bc039006e252a061c603157500de86c8037113d03063478e30817f074c0e58d38811b33dc0e78cce806f00dc05985c70e9e2512029c6dd0a9d00de72f8036807735647b18d30806f1cb442e87430e8a0fbc2de893311ca00ec01b9079036a17e42e6808d017e059c0da85cd00c6018410c88b100a620e474c8f5914ae0f941e18eef117502fe2e18f510d4a22c2046c167007600dc83c8edd0fc61d7404685c3229e169428e892c811b00ec01b907900a716942d3851d094a23ca01cc0391296246c0298e5f11c901e60ce8de280a70e7c031806121b2014c10c885d0e8646cc3a28a570b320fbc1e18079128a23548b7892480f3018c03283e9072a1c6a03bc06511d62344898807907d223a44558baf1fde22f2029c74507de1d0c2e690d91cbe2174031806100a6086449988d511ca295c28d816706120f0c03ac17f0b49014e86c889e80732bb448d40358d222cba009c05300da01dc029806d006a02fc06080750e4a02dc2088013007200ec2e680cb04ce121c4e9850121ca128425582e711ee0bb442786b30c52) (ReplayFast.packedGroup 6 0x90c12240998b260f0c2c18af115b21ba428d80990fb72a0c34787351102205c29e845508b6143457240999bb2253c32c86250c46144c04c91548b031f6c1ccc6250d6d08162c985f10fb61adc35d86590c4a190c0238204811b163c397852b0bce16fc0bb8a7f177a06c488f84810a1a0fb441688bd16760e642c0808d0dbd176e2f38a7f0bb5238e09688dd882238b246dc07712ea25e4344845e916f376435d85130c49197e0b3865e866f029c34a833720fa22da461c689139d22c634681228f2727c453d8a7714fa0c143018792915f1a4c252851b06451e1e3c38a5a866f053428683371d5921b66169086805f252447188af005e230a3d0c04510d91cde2e083e907c61cac45884110e6e205446287a1097923662558dc491ab057474f48d186fa288a466c52b1779231616a8684901b164c0b7477583a633c2095cdc50b950236095812d17b64252005c08d00161dd40e1880c917b32341f28e36913b059c44e48ab80f2172a426cd0d225d053e0a7884c811b058404641ab87fe06aa2acc7272315124624885589003066c6f146a38d2e1a8a017c3d1005d0846024821083c717540f144d389a622aa32bc71510010aee36d82ba8487195c12141e58d5207922bcc7310af116ee34185ba917732145e781bb17f5097612e82e2916f195c38c4245848a0fb2458c2030ada08223a6c0b30e9a3452455c67b09fd22962f88500885f35f42178d8285ef2afc7bf8ae485eb0bdc17a806c913f0edc20c4287850e227a121c2431c35227e39e8250913b146c03a489b894a04ba44cc72d0dbe0edc07d46218fae1884342477790ba1dda257c4af1dd111ee374847a91171b6c36c85528327064c5c2436f9da6166218eccf91abe072c69e422986de0c7411482e4901f2d6c40781b9036e335a43ecdef21491f463e8887d037206dc668487d99d6072c695486d81aa05fa433c42d087e3672432c1c1038a334a19bc3371d2521662d885ca90a7368c6b881c31a791cf61a1873d069103f636d86d901f9213e02e8598909b07a474f428f851e1eaa269d02109a50b3e339867d059d212614b8c409087425c8498188907726941e28a691b1e26c21abcd3f1b4e0d5c6cb482d8cee459a1b2c029095a114a141c28306ca1ed2414c4bd004239aa387c3b70dbd0dbe113836f063912761a883571ad500ee387803a890b205424240fd81fa127240ac60f12b5204e0e68d56901f339c0df8d24901b071c66644b389fe02fe28084b3090d00ee01d80bf19ba075c68d480b869e34a2404c1b70382070c6b4480182be4262193c7a10311031e19380c68fff0e4c1c8806c8f5701143d5470f817e1c3c0e281c119990db6381836c8ffb0a9463b82e4843f012410f47e98a3a1fa210fc5890052087c1a347f9838e06fc687437586160dd23c4c789141919d633a8f651f511fde0a9859a8fe719cc33d84da8fe3054c24547ef8626155a3f6c0271ffd1fa625288648fcf33bc6ab81cb1a5d1c3e6918d59037e339205fc0bf03a206ec0e68cce817f00ec0dc81b719a9023600580bf036e06f466d400b801602fc046400b99ba346c0ec8d5c800b318429d800500161c3a2b4c569011d1f960d48caa8fbb059c4178ded1dce375a3ecc51d192106ae0b381aa8b17056c07081f08ab305042ac858a8c87011432147d784420922269c67b09f9037606e84d28c571b344e740bf837202fa111c60b0c563ffc01182231f051f4666f8d53037e34723e1c233181e213478f4383896a0e0c7ca844f13a5159628c87030ac91f062e88a6c8f43007c3d047b5844e09a23d8cde120bd1ebe34981228f5b080c10380b70bed1e5618287948f57035403643e187c2267456285d315b11ea618486fd0fa23bba3d2c6f90fc907d639d84dd03ea17f45b3420d9ff2083410380d300d91e8600e831c8f2b0c0c50e47938df209923c8c7430b9a1b323c6c6ed102a44a2091c3050796048a3c5d079088e07aa3c4ca030ba227f229cc6ed0de228421f0c3e10a7226421f0c5d907c100e61e5803888372abc5438aa71556106c4c347858242210c6ee46178566185c4e7478195ca11744eb43dd8f020f7451c47818f020ffc20189708f032874200896c877719e41dd439d8d1a38ba01cc305073a3f4431e87e10fbe1c7c1a687c906f600e23bdc9e5126d1de62a3846c8eef0094013831c8eeb349c0df8ce88edb01ac2cc46498d260caa16fc61709321922118c2df2179084e109823123811d8e7ba8c8d0f111cf6187824a8c670e2c38c4577860a0f141d24481897212022b9c067072915161fb83030e4e147408d88670f9e3d2a0f0c30503c1099e22d8df11e3d032e151840504ce3d5c065911300fa0baa2a0c51105fa02bc11dc2ab0d75060e2e3863315e2171c2e285170a4615142a085bd17f218cc3b1876d047615cc0c18a8314ca2b941e486030dce1dd478188810ba62794434899d0aee0c245068a391e662eaa0c1ca8314ca0f243ba888110f620bc6f681831b2226744f28577141a3b7c4eb88ad14723ccc3af45778792253c375830510ea44f41f88aeb062a28e22b9c6330b7a2b6211dc6330b7a2b642e28a83094a253c2bb85c715e21ddc51c876d0ec6151436e851704761dd4440887b0f9226ec4178461198a16a454f899d02c2391c2b98e3d078228340d889d707de1bac181837d1792))) (q (q (ReplayFast.packedGroup 6 0xf6c19b447797e62ba437c86a71c4a2a0434c8a910a1e12ac2b5908709f90cde505899b17fa146c5fc85930bfa2a7419b8a3707f6146c5908580866f0d2c37e837d10b6212c62c833a84870f0c4ce8ad915e2090c4eb851b0dd22a7c7008881102e14f422a850d15ca116c54186990a1e12ac0954325876a163c8d58325076a46ac2ea859300c60bd423b88e50b26018c17a84770e960ed42c9806307b6282c37882f508ee46a451b86fd13aa146c8d58bf907860cdc5f9858d15ea1b445714477876a46ac23b8ad8866f0ed48d48a9d0d561e4c0ba833688ef146c8d591a90786160c5788a3913ae1ba47008881102e1f2429e84550a1a2b941ed8a0d04663e321dac0630b1e0f0c23b85cd0ace1cdc3c3872b0dbe0c041da874507de1b1447388a10f1a24d21dac5670dbe0c042e6858f076a253c47388a1126a0fd43c6c89d123d1e1e39b847700c6164c2c783c30d921d142f783ef02fe251c47388a1126a247c48782d30cc211ca39bc78708ee159c39580630be2164c3d086df035206742e487368f0f11dc2f986c98baa1b1223bc06308ee23543628047008a005400b88a10312002a362c59302fe018a2edc0450096140223bc47700c5175645a89468b032ba456a8a9c88ef06a40ce9107076b164c0bfc2fd02fd0e8e18d83b50c29047e20585da811b0bec17e806c80c7018c72f80630b26163c3a287430cfe46cc2b3856d011a1f9434b811f11321aec38a86590c86160434b86bb023e196432187150fca42841d1899115a224d43e885d5087a11042368a7708b635e21d1c7e508ee428445089950baa11e44bb408d80c61d0c2b685670b9a1d1423591b3214219fc2c9858f0786023435b86bb0e2a19647e588990c860e8c2c0caab130e29443e88167087a11046aa43a38c7a0e8c568893515ae28947e1851314ed0e8e1d184778fa210f42208b2a8747266c45088db0a263f0a122cbe71b3e10fc6ba408d8e8615ac31b856721421cb42c9858f0cee19e434c869b08da0fb42298fd51c560ccc188830f186a1c644ae80290c4a02ac172406380c617040468244864b2b9c55a408d80c61704031852b011a163c19288ab07463b5423b874b13362a7450586f107860f7c0c089d51eae28dc42d830306fa223c3e48f8d024208b40a68ae288ef018c29583a31daa163c19288ab07862bc454f8a83141a1ba434787351106200c23b858107be275a2c0c06515ca1a5473a43a38b1e018c19288ab0e5e02342c083a307f61d2c2c78a8114c62a7435585e10d8a2ba430285b711220d3473d89d50d36421414c911f014a143480e8ae31db20b2a362ca810b1e18dc590856b216610642868dbf08b62b8a2c0c58f00c60c94455872f011a0f0c578899d153e2a0c53286e90d1e1cd4441880308ee42141f689d7017a3df451c44779506447c052850d0a0a11dc57243258b7e018a052c6770d75018e046858f014a0c9445b80a507c6163c04680a5064a23942c7808d014a0c941d185d907f6018c3a58a9d17e62d5c5748a810d4e1be47124063811a163c052832507460fec3a5851b0062375451b86f900c62ba2192cab507860f8c56c85830a362bc44ce86e904862a7c5ab87da84871ba428d85d71a32117c4198689102e2b9429e84550a190296046858f0786029412188190d2e2bfc5288aab130e1b145574243814a02342c9858f0786160c121869715fe1b2449a83250b022a4a364caff0a361e1c1fd86c91baa1e340b386cf1d4216923c6c8e70b02292a364c5d90d921be444e8a5e8f0f2bfc4b888a1132e0fd437c8dd50b022602362c6a70f49090e47287250b260f0c2c186c50f0e090a362c3a30e96298c6cd86ce87471d2c4cd40a58b1e2ad42c9858f014a1a5c1d1894f0f190e8e34b8aff14ca2b641d18aea814b02341e18af114ca267456c80998dd20fcc052408d811a1cc404c852b0bce061c53f856f0dbd026604680990d8a22de1f188198b1e2b9a3d7c6eb13ed1b1604683e30d8900c637e80308d8b026404686c50e96392c54e46c5813202348d484dd0d561b143a58793946e2f3456b8a810dfa0fe471246c5811a02640ba874b066f251c30c40998b1e2ad404683e30131048e32a8c26811b02342e08122840b02b47954123811a1a5c57f858f103208145288aab155e0fd409186f9047a40144488559052e0fac4e04205903202342c785830d8a048e34b858f07d20fac0ce81a90b920cdc1028a711532292c4f989b90d260fd409146c58d2e2bfc19245d58d2e22da192c3e907d6172419b832507ea17545018ad1139a1ebc53b45d58d56146c8ea8dd5106a20cc36286f90f2639ec4e8432594b227a452283250baa1bc468b4819811a1a5c57f858f0b26253c5328ad915d60e8c3c6c581153d0e8e253872907860fa41f585c9141a275c19b8a83060a0a5c57286930dc60e72046c08d048b163c573858f156902360468bf90b26160c04c82450f0e2394121c74b04850c968cc8a4484872a045318947153a2fcc57486050d4e1be41928ae3029a1a5432a82430d72144403643258a361bb422d868b0f1a0c9429e83a3065620623c3cb570e962a72122c0990786160c45e88e50d561754253824523aa1a1c34a869b0eba117c3c38ae31ce6275245ec8bd11cb1d2c56b48bd8d3209162ea91d50eba224c3a58aff14c62ba41fa85b68487) (ReplayFast.packedGroup 6 0x3142df851316ae04ec43c902d0db60d1c33e8673059a039c8e48c6e81cf22dc000860d127a18c40d283892276106a062c0010c161844307833702f6172a02cc5f9081e17da021c043000a1c1438b86b30882050400040438e0a10d4000400580b203140cd804308720012062c19d00b30164382867d0db6182c3398611018a0efc39c827109960d1c7b581b2818b01640628047176a0232062c059116e000422a867b0da6182c33981b11b8a010c19b842d11160b744a540598e0a01644ed827080b31c1400081b1008611040a0403f80b200fc08e80c5087209aa062c00904aa1c1400080330c1a183c73e80c510561544243843917ee2e242488bec800f1c5c19e815704aa329408a805901ce001c808411d97c22f045cb81b70239001e167800706d24724409811c800f0d2c00486db06f2001c135843909290476000845517c2426c58a89ff1781001e01f8009023a064c16e800713b6306208ec0010066002473e878f217e04745c4426b97a609ac5ea449597823acc5cb414b97c2052c637400584aa1c140008c6f18d22c540028b72886b2fdc5b2904717650e2636d83470cfa182c33982c9134a26a435c883b086a2542138c00118de2dcc8238bc082832eec61e40c584aa000401980c480b309c40a0404384aa1c140008bf717e201645b2403d808600f45a940c5a2ea03145fb42558002125424b8ca883171b4c02482db0316222a02cc005160d001e020800100661d8402c8a8f0f7209541c48007182242bc58540c5800200cc3b09175151e32a45e580c51645255616e888a92a3000422a902892971c140008c8116ee411c5e149458d661c6230bcbd317c22c1c30b8bfe927b000448f893d124d05065fb8141171100fe020803f171924f629d8b628c7f02cc49d863f127d24de33985150d7513de339903d0d6d04fe02f911c827b04f45ee813f171104f609e8149172513d627b84f5210e1aea386c70d04ed073639883b90d09070634a8ffe837706ec0e681c11aa906ee69681bb1a3d24ce34284ed0d75204e4998937102634ba1aacd7706aa35b21ccc399016524e669081bf19c524de0e081bb1a4124ce6bf8d47036e359a498ce4f1cba09240138464924b0a4449247a987fe1ea2497cab10ca2148c83c858f220524b639c892b80c61c6a1abc2a305cd0d3e1a783571a8e0d546cc49298cf21aea2b8d0e90d7512167ae80b286a315c4242434f86ae0d441a78d3a844b08948c744cf899e11222bfd03f0165156e2bf804b0ab5249609681270729246e2c9806c9017202c696424d849a02ca0f5d079194207aa2b9c0690ae5236e119868d0571061e0c388da8dc70a5c39486e2856b1a5415a49178a122e1c5f7806c921b01140258502921710b46ba4907a0221c5a074c70301d12406256830691ef3ccc7168583232923ce208915691d71bec1fa8f3b11aa2232329c30b0689098613086530c7123a63ff871a862b45a418a475b8dda116c02bc69b05f23ce435d863d0a0a015a320c75b09051866320840b0f3e01bc30c48e5894e390c23048ab8caa0534455871e91b71904028840b1cea3e8446d4265911e22348e9826491b712ec25c806f0051235628c88d483cb11d40f243ad860a0eb23d7c6e90f5d235637886c8919b1c0c184886888630be4885442f886210ba461c2a7063208aa40cccbd0982364a3d5c9ed09f910ee3d588191b0d10c62188da90876368a45ec86f1ab2076c68d48b78db245c400047f3800211543f942a98222044c1ca40878552021a1bbc28906ed22ae14482488fdb1b6c48b834689ff13fc44c81cd19b5088e3f6822289ff074444c40bf89fe43ac32880be913b038470347ab90321eaa44ccd031ad2072c6a64431886a10c46cf4575913206ec2ba48999ad2071467448199032202469381c91a4521be0e781d51a6120660dd81b71a9920360dc81b719a51f6e3fc8cca8fa3340c6a681bf1b0d0b065458ac5133a177454f428785820a1a3d5cd5d039a34e21b9c6d706e51e9637586e913f51e4e37486e70dd627e23c6c26310dd1e1e34888c28e6f180c3948305224e3772364c305078a46ba061c72901851b16185838b1c223cba35cc9c3078e294a1c8c65907221c7a217c42f1ae90b7e289806c84ef09dc16f45fd8e5e395a2c0c3d113b9159e3a58a64899712348e58a62891b0f241e989e888ef33dc0eb8d38825704ac7ac43b589961aea1d7d1c514b103ce33980f30d6901fe06b807e87331d3c4cd4285800212642468ca682ff00045928bfb17022f3c65684c1050904ae3ef87c92291018e2c780630c1600040bf812b0b920cde48f893b08b623ea0bfc0630b2606a40bf86730d6e0c9638a90148257163c0318dd1000219ec36c860b0ce60f0c0958947123e250449d85cd0d12116c47d8dc50a1e243c22f828f8b7e24d2095c0630cf61b6436d86d30ce6164c0d7819d036204ac46685bf0ada154c8708325051e1aea192d0e10d720bec3d5412b8b1e018c6e8867b0ce6164c2e5812b0a2620341cc4063864a1704031432580c646cc3644063876a0f8c031402b8056361a031c3b50b1e018c57382439cbe2ad2031c3b500c6251c72f88b480c7018c2c983b50e620bd412187450e860ebc7154243864a163c2c1824311ca160c2c7832504861d2c03183b5064a160c2c782430e62266c5fe83fb08ee)) (q (ReplayFast.packedGroup 6 0x1bb41334001800201740028009000e171c2ce40098002001402e80070b3616742e2800500b6025428a846b0909001e0008005027e012c023860b0c1a05cc493863f0469000600080070b8e1d0c002874c800f00040028743175500060208095001a068c0d48191034e010c7c488ef059e1b6c1a286730e723e24026800701c61acc0008033029e08647e591c9001204e462a8c0504ee31d2006c09d008202543598005001a415c719400d813a010447786db068a025402680070d660004019867300e21ce400982cf007e4724006811d180a31d43868c4280270274020867300e21ce404a86b3009a0a1400380050336004c078810c80e3027404a8041000a1b6436d86d30362067406285c90b8e01c487080a0818b06740d8809d008223bc36d8345012a001436c86d302120fb415d80fd018a1714079410985f2010207ec005008202543598e33013b010404e911502120cf407e41098082027408481151b8e1fb208acf9301f90426020809d0c1618447b580fc813b01040d781b1033a02741f48108813b001404e87451755043600286db11de0d0c5b488b7049904260c580050db61b4c1cb918911160b741bc410581c615ea07ec28d000a1b6c8448f7681e743842a980f18ada1fda062c0050da61e744aa40a18f3a154a020c0c5035e445406281a3018a001482b80c501422bec33e8673035a0b340cb80050db6182c3088fad207a06541a091c90081031633980f122b603c406280050b8e394480a40f195f60314002911d00d23edc77985c5000a24dc2358baa818b19cc35b80a1116e001436d84f7223a0d0c1458b69000a0932050c6730d6e06a40028f7a813b0a3400286d90db61b4c7b982dd0aa5025600280f2807b0a5c0844005812a19f401e800501e21c6201ac3cf0069001633e8005007a027404a80490db207cc57d8f890142171485881ef128102860028f89012a012433d867d212207bc486403d8ce600f439c803d0cfa1b6c0028191077e457c04a88e7034e1fcc0d1800108aa02841a188ef1f622da446088cb11520f3c84d40a18142027604a8717013a1acc33e8c34813b00140d386d90002115431380950c161fcc19b4095800a0254062815d02de0274002803d018a0574339873906e21c62062c71b013b001404a80e10ce6056c0f884e70d6d0256002809522be0afc38c84e70009025638d87170c520012021c6d303da07a4445403d83520012009c8ef16d21b6c1a280010066002409e903501fa2e6c049877d239239f45f08b7317821e0c17940058026043408286db0c16184438c86b3008600141a183411ed61fcc089803c800b010c0028017012a152488d4095821a3e4c0098043020a07da021c10d0026001408280430db60d0c1a081591d7d010e08680130e321acc08286730e72001400084550cf6010c7fe84db0c8a3f0c0a98095033603f2021c10d1f26004c0828005008616540ac8b690229010e046810c807b000430583368027004c0828673000a1ce4086828d02be15240cb80c501c605bc32190b50276064c45089470cfe22d2009c10d020a004c3f680050e2a3ce2009c10d051a001438a815f020a1b6c339884b008600f43d08141013a16f40d986b50c5e038c0098b5f08221a044214141800a043438a81050281010e086800502be212c08286730e72000422a867b0086136c0b7885d0ba9010e33980050e2a135c35a403d821a00140af884b020a19cc39c8715028202740d980430079027604e80150c5d05067c986730e720a340af800108aa1b6c30582cf10ee025c0cd848b04f20a140a18b6517c2067c0a08bd28287003421c842d16e6301463a8bc120d6050c0c2883d0f463eac5cb414193d60ca450741158002182c4fb864f13e1043657d8325000904160d78105022a2514086411d828605245b84115820a04740ce8114823b19cc47786ba822b0014082810d00c606c408e85c70b820f8c2cc884f022a054c16e903501fa02c43a285fb07c222ec0cc8c84823b000422a867b0ce637140d88005021a018c1e186d30c1604743a187450b9a05042ca85bd0f42134c2fc81ff01ce222a0a0c2dd022904760d8800500c60434082811d0a6e16542de87a109a617dc3bd817e823b1b6c1a2867d022a0be41f682dd078104563698599109e054c445410da02a0416002871502be0f0c33d860b018a018c85a85c70b8a16f457d816f01c6145448685cd01cf249c4a3893b126a041447d40c5800a028638a803d8ce61ad2002c0050e35001e01e82db04dd00160028197000a06b40738005067a0b3c33e86db077e001c0ab86730e2e1ce435980130082472408680a1128e0f2447340a183e2035c29f4041800200cc6378bc102962c546028c311832125c15780410141001e0028197000d00fe16780010c16185a003c00108aa19ec33980c509b6001419e80e7059e001c5f88bd3160e2f8426082b31369001e06280e70ce61ce4002833d059e000422a8705000e14dc08991c918de426c4358c68800f031407386db0ce61ce4002833d0002115433d84db0db2182c30686110b960cdc003829f07160434801853f007e07f438940e7835e0012062c1ad0009010e33d86110c1e172c42c817b121a016c28a4005808619cc002819d0e71001600280430e2e1844305819b0d6619f4339819d059a3eb4148863d116e) (ReplayFast.packedGroup 6 0xd7c10d8fa90efe1d440b284a90b4d047608a8ab500262944151840b077a2b9a08ac0131cbe294207fc01314a23fb455980fb802629443a5824280eb1f8c3ae865c802704541e480ff03262ad4166872d0e660e7c11e811d130e004c23587430e8a46cc54385cd1556129c0b380c114e643ec34c80fb177e21747378a2713820c2442486a9166e2aba009c11501fe1ccc03a89f70026289c87d80f59e8e3f147994013954e04744c38115079203fc0c98ab5059a1cb403a89f7123e0d2c08d80f5172a004c555814f0a2e12040c28f7d1381053e48f811521ea16345568703061203fc16687290fd645641a68b6f138104760c990d9156903fe12f811504ca43d43288aaf03262ad43a185cd144e0c24166872d00ea27dc39490d901fe053c19983390272047428b89c11df21f7c456414f950e261c557871b00c6053c2448aa72162046c23a8d35087e350a166c91f0dc21b9c059858d155909960c9885d1569097e08a873321f61c5c38c80632169064e3a58115956601d468989f680eb1ca411e811500ea2ad40c989c10d960a5c74c825f0d462abc30286a70b9217043388a73094a2aaa12fc11500ea1d320c9d075022b2acc3a58ab510ba2acc3a58ab5123e43ec2c68aad063e1ebc1e28305144e0df408a87df0f923e34090822d1382047634d87430b9a029c86c82f9053210c407f82cb04ca407208acab30e962ad487d874507de1d0c2e68f591fa2270486c82f90d36442c4c380ff15fe21cc0b3851503262aaa03ad0d9130e0fcc1e28305022a2a1c3a1846b236e17345538aab0a3a059c03a4115930e04543f1875d0fbe26ec42e8743144e3d4c55385e51556059c32e411587e63f4483a89c081ff30cc4c383f30792247c87a858d08d646dc5568aa715561b9c166887b047a1cd206ec033022902c63268ea30ad61c5a04fc2cf0166179c2f985cd15b203fc04f8cab0b8e17241f58063156a2a0c11c86cd15c9027e2f980ff141a17342f385f1059e2bc406e8a3901660f1456c8a9f023a275c54f8ad9094e253c2088b2100e2435c6578aeb04c6097c04f80b10d52246c29781e708de3284275850d100e1904572411d8d220a5c77d88830ab22c8457540ff8be617342f385f1059e037451c812d11ba02ca06ecad90166037457885c7156a03fc54f8b3310723a64456830681ff2ad428d8309153e1ca450686f1166620cc77c86a315d5037618483f1153e129c05983c9062e2ad43a480dd141a1bac1be811d1fb622b42bb816b0cc20c94441888110f6200c3e489bb105e0cbc07f90790b8a115454185a31326131c36385070ad20d7a192c6eb07921cd208ec6eb0fbe3a643e488871f1a08b40a6848315c9037654f8317156a0f2425385c515061a3c06e87e31d321d74443811d0b45037629185c51dee0c241f8894f115a0e944eb829307ca091c17c86f7088e025c06e90e70afa049c312431787922ccc22f88390cc23a64746430787ce275a167c2cf0be6171c214418f894e1a44371887b031d0bce325863920024322167c7050be62eaa15ec811148a344c4f882bd14ea171c83a82cf0fbe3c9a167c3050e761c943a68a730a321bc434b86a1227a29f215ec3f907ea0fec52283e32282464c4b540f5826e03d415e412586163ccc0928598859b14743ee404d809a0b34213842b1add0b360268d77087a35ca13bc92905c9078e1f88276818b3aac385407b8876031403d40f9931e03e44c781e30ba217644be42bf83ee1aea15ec7131fce0d0a021c6030dde010201fc3df053a1a6c39882f9030a371c87c819b1e3638f401f8dc705f21a6c7cc8043058638dc71087730f690aee1e483d313dd0ace1ea845e855f10c414fc185189a32ba14dce850b6d0a361ed8ee08517059c3748305079a1cd4097887b0cde0c5a142c6f107f20c0c28d80331c49088e395869d044509e63d885b6847319540a688ab047224c213bc3c922dd09c63288f3881f3078c07c40d781ae37e2137c1671c05000600084f4839b00040e6426b80023eea133c001112d099600083b484ab0004499424d8002240211ac00122c508c600085fc843f000483d420b80023f4a102c001074507de00088c483e7000484f41f1800218820f7c0010ff907b60008230831b00040c640f7800203da0f4c00104150746000879e836f000415e407f800201fa0d6c0011c1902f600080bc834f000456041a580023c1207dc00101f5067e00086148333000473a41958002385a0c9c0012371062e0008e14830b0004842417f8002387a0bdc00121b905ce0008a9082df000476a414f8002420a0a5c001213905260008f24828700047e041418002150a09fc001060d04f6000886082770004342413980021b7a08ec6c10e6904561328df4821b19bc0974109826e04d400e8067017103f6000872d0e1d03e654485df12fd03ce10f829a81e31f6c66440d58002035443640e381c633d40e381c319b1038e6a88d8a80f710ec03d88bd1012348a062c1c91179028605080c503aa07240ee8cdc818b02842ba8d5d03a233da050c0a1018a1dd46ac40c5837a071c67240a18aea361a04ec7ab0a0102560b084fe810b1bbc39b407b837a21ba038c2f9040901362208866808701ec26740418e06151201fc7310e2100ce332866280270ff41b6400d810a20a2004c0f9064d001e2ee8564800b)))) (q (q (q (ReplayFast.packedGroup 6 0x12741aa4019901634c200bc1d71a4d00560e18cf08007005c2e380130032000c00a80170b92170446b86fd0036119439d874d126a41d4655850d0a3622cc1f483371276021446440198096239a00ac09d00ba00540378fc9002e00640018045008e00fc1fd800b0b9a16dc4468e590b8e004c2e485c111f629b449a409da2d224fa037c4110032011402382030fca005a02fce591fed016e0ce8caa8097000c3a58811128d00660ce8cab002f0964001c0170096253c2c1815500be000c8b4893f0c0a171c4a38015124e1bfc00c8a3508fa23ec01f8cc50ba620d4419834d00b6308c3af405b924e14744a387270b3e24ec07386e70c360f0c434822d06020c8479f88c88007160c31e8002803345a449f86ff0a0a016c28a890f094e173c0f2863d0031012e00b804b00bf16f449a404b802e01bc4a78015013a171c4a3875f097e016c28a805d00be1d0c2768ed10d2a012a04ec0bb11f6017402d805f1da2118c286875e80df005c04e806f017717142e388fc80df01bc3af8273124d01be00a850500de45a44878275127d027600b894f002a12fc02d85150b8e0d0413986130b3e11f43a185cd124e00fc0738d911066207c1d088d710be0a6c2654017802e053a025c72d0e8a07dc8504017802a006c268894f002a1cb48b480170096167c39385cb0992135404e87450a1a04ec0c78293017646c433f840f0436251c49f86a9124e24ec34488e48177005c025809d002e005402d859f0b96132426a872d027607343a287430176135c02e8219036639fc206829b0b3e172c26484d50e5a04ec14987430b9a1d141f7814b1242146c0fa414b91ce0f240a541f5914623b443888de839b1d0c14985cd0e8a0fbc1e183b10296228c49089110cbe23b20a5c8e718fa00fa05dc1cd064d02762cf8a350b95005e00a805d00b6005c00d85c10b921454655846b07d2213c29a809c8097012c02280bb06fe24d205dc01500b60a3c28a409d8e5a1c6c38b874502964042024c2c9036220b200cd1691bb61c5c31f4015802a006402580450091006600c890e80df28d447d404980de13f200cc015013a00644a3874500ba016c0258045008e017c65585c103520674101803b03ea229a00cc06f0776066400c88ed05560fcc1f8895f065e228a00cc3bb0d6a18f4022804905d20bb403781990862171c62b8019058e1d1447888cf117202ec4ab42c78c7a1cfc2e380190b9217041a242ab87ea23b204ec0150e8a22d200ac015013a1d7a0c7c6030c0a254a04ec2ab056a45a400a809d127e24ec37386a90c0a0124022840d086209dc16a885d082e239c45988d7007e0a5c74a87e1031e0b1c49a818b11f50aae45a8015802a251c2e38697067900564a3809d09ba005214dc049008e0c9200ac6970d76029c00a801b0b92170425e81f6813b243c19982ab008a012c2ed809d0c7a195427e84b506be0da451a863707de0ca4452893f129e24d447d829b124d0da6022804b09fa12d404e8655146a176c2f7894701ce0f2472f88e686bf28d42e38345802624ec49a823711f50aae0258045121e0aac1a085c7067b006419e43418ebe251a19ec05f22d2196c3904333809601142e68501121d0cbe8d888de8033315c00c801b1bee0fac2e49120865317ec13985ca82ab148c0aa4327802e005450f432587160dd20c6c36b03190c1e0ff80f6859f33cc0e381c319ad0b362c4813885971bc48be415b82b60e5215dc2bb1d710ace15d8a1884e3152408889070e35048e34a8122837f362468481bf1a9d036606c821883df07bc05c40dd8de2146c37e830301b90456655865518461c64031838f0b3100fe1598971022a09c465586a307d20fac2e385c90b82265c4b38963002600fc4bb8991060a1bc414b88af133909c608a82658b8e053a08ac99b104e266c13280130dd20acc4b8885d022a25b41848271006a258a138c2b312e221744b6830904ca1d0c2e6899b0792004c13889970e0211ec4c891b303c6262a138c26504e2053a132c26510ba266c16685c512ee266c165896712da0acc4b883c9056625c4815888310f60d346f688ad12c60f945b742cb92da16f44cd82b312e20c2416783070dd60f344c885c512ee129439a8fdf006a220c440829312c60be440187c90d363e3411682cb01121314282910a862f1f2486743078d1e17144bb42cf85660fc44b842cd932a1ccc450858d07310ace72f881104cb209c4cd425f8d1e226a121c3df1cdd08f634882b2844b1e4c39a421b9222234c470890503c62422007c00f16fa14ec68541ad80c61c720c9c35f0e1215820a7c0b30116004a00fc2f905321cb40c290d90e8a1d0c35d81ed09da0b941348027003e089404d84bc82870f5c090411d828604da07fc523035903ee86c803f802603ec4b8803f07d20fac4b38963022a46d407f411587de1d1207fc2970b9225dc2bb87e30eba29b42e08990807f022c01f80b281f7022c059913707c600fe2e085c91bee26444bb87911329004e08e801314a203ec55985c1232603fc4fb891f022a0f4401f89c0822b03fc4fb801314a203ec55983e3022a1bbc87b411581f62acc08a814f155e1a8c3a6414f81fe27dc0098a5101f62acc8c98a2706fa04744c38115156a100c37e83030b822aac2ec8919123a3c342db851f0a42223c44687c9137639647c6832f1286) (ReplayFast.packedGroup 6 0xffc13c41b7829a1d9c11081b721dd0ace18282ca852b14c4229426f8d1e1294137428b861200d213ec7291199051e8d38146809319dc02442058dae081200ec3e5003909ee398831a84db164c0938bd883e307c4128425b8e7a195438c424f85821f42121c5fb00f701ec01f4237909a00fa117caf700222b7207bc5ef0e5a03dc497421d8e5a05243a283630e35073e2b590b0839b057c155859a82d70b6c1a74169913205960b281d3039e33520b2cce503b2348a0b1c73106e60f7207bc0f717bd02461fd83f307ee29947ab8a38811f090402240298a6600a2008c0110b9200440478091028a2ad401f8a0d15e22994344828a828f026c86b8e37025d0246008808f0122051634c814a8123184c0088ab5011e172429c8727039a28345788a650d121cd418288812036027c56281e3059628e418a8aea811f00442e48011156a024404786130a722bc43448735028a275c12181cc828b3bec506410182ea1862047caf10c26023c080412f85f20a644ec410385f20a6420889d91c6e435a080ca0d11021f2429c89d70486026c53283cd05f20a644ec822d1c6e3e3445f90d6811f28341eb86890c2614e4440881709d221ec6f6882f0f92220c3df851b153e4404506894d02c208cc01680370c32116422b8a6501860c1414b8fd102d2110c0b58331056e0d4c0a2808e81232ad428d86130a72004425f859f238e04bc0a3810113ea24544c28913154a059c0b281630d12293c12189bd07ae3bec119802d006e220c440887b08b2115c3df87c9105e168c33788db181e0adc048827b0ede1d943aa8103045d04060a38ab50b3e471c0088b330eba221408041478b920042097cab5002204bc02d8a0d0b3e471c790875d110a184c29c8af10d121cd477d83cd14ca090c4eb4101941a04040e6824307a61602097cab5002217240a38243025e073615d82b2828f172409783c3071a3ed40e681d0825f167c8e38f210eba2214080c48315e101ce7ab90d102c20f0c097404f83c20a5c1e283050a36180c39382ef05e208743c2812108b2115c3e587c502021efc6f687a70206236c45683ab028e01cc0b4876f0f6e013c3aa421d85e20bbc0f0868d08460e147e881010fc21164869416d83a20e041518f57080a12c40bc88210051004600890750b3e172a064c3cd167d023e13e83050ec21d643a987b3009f08dc30340118022283437786030e4e013c55a851b011e240c47f89b714921a34119830507960a5c064816d181e0adc15c827b020201cc04881030ede0cc416287b70f961f140b4834d1bda1e9c30e8fd108ae1d543038359046d05b61e583050466146c31e86ef0f7a1f24061832d06f61c1c38c8a8482030a5c1e5830504661a3428d86ef0eca1d643b787b3028e04040b682b90f7a1eec3fa87c9018637b419683ab1fa205ac1a982370c3a087422b8750846f18b412d416d80e602420a3c29707960c14119868d0dde0b14136816b0121032628d849f09320c9a039c3cb00e612a4199408f809e2ad450689d714ca02261e58336809f2a0c00989d708b61a2c2528a0d0dde184c032823301520f441cd83d9108a211c0b08089100a1f342618f8d009e3d5c521404f87c63ed412788191472112c09f4011956a0044541402da1c63bea008c51b141a1bbc3018727094a116c3458415046e2e8c06d804f107e211424d882f103644a420e814700e604044a6802d10561e5c00885d30aaa41bc0b6402d819200b43fd87710a16023c27184df106e111414a8756828f146c22d841d028e14f219bc297060a116c05487c30f0a20fc211887e8667146c14b830514260eaa18dc529063604e2194c5c70025052e255819881bb176406e40b18bb200fa02bc65112ba09da003c14b0e8617343a2885d0e5a12fc0038a55236611ac52c805704360cca02bc0b10651001e0a5821b0aa2052c3a1885d097e0cdc50e8a5d0e06046c19e91b71496128c2de80130a32116c376834114c6015c4d783d51c02019444089e9103e0bb40038a5e8683297400986ed0c06217450e90d90e5a1f9483a811d08da26bc6998b9f087235243689190867b29740a587430b9a296428e83330b8e298c6ad86e71e0620d41e183d5069a2dbc4d74337a1b200fa199ca5d0d9a004a197c51105550c1e1398511015e150431a8276816302c42918bdf0b1e0c1c2be844720f209c608982708653148c5ef858f02920c1c2be835119420cd483c414b8ebe099453140938d2e0b740f686ba803b008400e809302950c9e3768de50a790af615e8a8284ff09fc1bb432185320be420880b705cd0bd60c08f5685db18dc32880ef0e3215ac3b68def0726122a00fc69b1e721964328801e859b24a41688aee8007000c16642e98006245a082c00302090b7e00188e885a3000c2c542c78006246a126c00304990aae00187fe8537000c16f420580060812046c00301190a3e00182f484eb000c1b242738006189212cc0030901091e0018622847f000c11f40838006020a10dc0030b1907d60018246833f000c0cf41e580061fba0ebc0030b85073600185ba831f000c2c44155800615ea0a5c00305a1039e001856e8177000c2ae409d8006155a042c0030a1101be00184e680db000c272405d80061382025c0030959011e00184928053000c0144045800601b200dc6990316114409d40198032)) (q (ReplayFast.packedGroup 6 0x3c0c4da8699095e143c15f437b8e5a1d0c3a28699095e0afa1bcc74f01ee02ca1b9c9cd06e60dde8d9885d138e00fc07989ad07ee397c4d7916f0b7a004a1b9c823139903ce1b980f30786043a1b9c37307a60dd63a58a0c85ff0bfc2c243739cbe03ce3a5837307922992025c1130a4e14a4079804a86e70f541e489af07920dcc52291a709190dce1e4800686e306040d64131826202e213ec60304f90db66ec851485230a44772436b87b6043a1b4c74f064d098e397818505320be421882af097212ec62682e50832098c00143658caa1c72065c2a3080e032a1b1c30322d9058e1f7816286bf1d0c3bd4337866e0af21acca830e9608e21aac1d50b3500560ec801486a70754139884b0e3d0b3e33f803083a314ec00941bf859e06fa014c1d10831000e397802900050d462da825881bb03744d783d5050903761e480dc83871c8c785402f805e070a117c02f045d0d3e01784ca868f00bc42c4345805e1daa02ac02f00a90d0e0178bfc867f00bc566433d805e2fe219bc02f17c50cc60178ae2865b00bc5174329805e2b5a193c02f146d0c8e0178a0a85e300bc57442bd805e2bc2159c02f14850a160178a6284cb00bc5614239805e2a02111c02f153907860178a6e83a700bc1f641ad805e172a0c6c02f139105b601789d4822b15cc28a40fb86163cdc420914681eb0e2c198811301f60cfc07a40fb87160f9431d40dd805e46f2049c8811ebd022e5f7806384e60d0202dc10102d9013e0178af1005e177c561403d805e4722018cbab005f172401e802f04ca1f9401890750e561a5c3a280f700b6086c33f892d031a273c2368093136a004c01e803120ea170423c845b101e2582017c02f006241d44e3403d806200bc83a89c704ca00c483a85c1139a00f401885c71a26004c28d872520ea269c378881119561a8c19385c9135e018c38b89d1139e26d4182863d0c0a1be473c403d806244aa01cc3c506fa3b6c74640318652172457680310b82204434b8cab18ae0f0c11c8a7714b2280c19b8ad0806300e48c98030807300bc027803101f600f42e0803914ca022c4f480dd14ba08cc34f82f1016103760188537022a053a045c53701ba053a01cc537029e129428d8727226600fc4718537029e045429b814f067a0fd414b86930d4632ac03187170c7a00e45028a070c062e8c353876880730a5c3788039060a0c8c56f403d8a6e053c0458ac51246295408a8d13157e074c01e40fb809e14dc07d9133000d037683a872b04160e2c62b83e916a21a7436240318a6e053c68981ad00620c9c19e4031809e344c0d68223005e078465583e30a6e053c15982bd0fca016c519851b01ba1bf4018803f050a173454c832d08fd0af6193814e856714dc0a783271409088e29b80111022180c28d872719560f0c11189e9143a1bf413c42238dda180c19b829701d627820f0c537029e27f41e88811064e295419b8abe835b14dc02780fb226606b40f08df707c6001a0f0ce5f14b906b629b8791029d013e0278d1313e1013e408831f15da013c1938a7a809f23d447c8aed148a0a5c18286f107a200bc53a868d046607840278b490c7a0dec0d68caa818b0f1c14b8e8a805f154483a85c10b8e053c00987051a260314111833d102232ac2e4802f07860af401e82b3139a2b4419b8a58856715442e38013029e1c1468980c504460cf4408802f0b920af401e86a30e4a17443e086cd106629741598ade807b41d42e088c7134e280c5028789007a27a219ec5c115b20044572402fa0ea00ba111c5c7029e344c19340c59a26171c2a890750b821cac2e4833d1bee088c1f184650eee031219ec5c7029e46d42e4801320ea0d1419e862b13690cf61a285c7029e03ec8da874507de17246898013067a0f1c899834313e10d162e3814f0b821d141f78d1320ea27345018ad111620cf62e48e5f06790d0e2e0829711622b443f48a7a84f31bbc8a1402b84f200aa1a0c0850e310cf60038a4486770fdc51c433382a607ca13ec5190dda09f2073c587030216bc073433187ca3cda196ccab0d2e018c49689250e2d0cae096810a864f172411cd075195619542e3823900c61db4498431b8c0a1a9c19542f1a016020c1d742c58c0a1a9c324429b860a46ba0e9c3f5116106f61fd85d91c49034621880d082d310040b383ac812b060c77b4017812a05a400b8ce8837706ec6b18d411aed06e60dc8ce11aca071c6aa41b9837233b40de8cfc837306e40e98d7c84df057c38a859a843b0f2413740f78e86163c10e85f304e203da087c30d008a043c49483bf0d761a647f68731027238d40e1410f8536043c046429b861a38d418683431fda2eac1c9808c808b3fb48848044851331340cc40459756011405dc393021e3b82022c28907220a241868731008a027405d81a5027214b414d873102fa1c5c13582730a2212f2022c0450e860a6c655830d0e623b3c0c085cb030604e2022c045061a1cc42888059058316b409c40598bee01643a24289861a0b041a1834702be04141448643058a3d1c38a8aef0423084417242c5861a0b041a1815f0e6216740a4859a85830a8c0cb885083ab09cc35e416582ca076c0ee81d519990316062846c838716cc0c185ca81e333243fc8cc7038603c215dc69909b50ae6396813a856f1c9437e833b1be909e6215890a8443) (ReplayFast.packedGroup 6 0x3d147eb83a08157174c0b3851d0dea0c243ec811b07fa16ac3e7881d0325015601f8167000e015202bc2f90585000e3a185b10006015c38d80aa8007217400140ab8b7a053a001c5bf1cbe16f40a787430bca17b42f480570b7a1cb43a2821b01b60bb416f83510e2e11b424482fd03120a841358003084a09dc2d680b48007015c3a185e50bda17a43a280db0e2e0d4439685bd043611b4176848903120a84135818505be0bf47f3803f022a000c06e80e480070a8406882e1015606cc001818f067208aa072c2d30362039208ac3350581036e7f381150ae610c4703835302ae051a05ac72d05da055438d4015802a02d202bc5bf0b7a46cc2cb91b7104637bc396851510ba076c35e80db0a4a37e409c8277044e015a06dc5bd236637bc2cb91b70a2a076c35e863d06aa056485a874310461d1442e81510862103410d83ef214a1db42c1872d028e096c1e185ad02720c0406d8a7500262afc512826481b7217400980db148a29ec4da82390dda00d206dc519000e036c519916f0661051e01f834f03a6051c0d941db8e8a1d0c39682d503b616bc13341db8b7a46cc1b78596802f005c01f417186521d2c56c401780f605c400b41c9959e13ec6e7908e838f111c27d41718e8e034c8528e070e3600c20b2c07b03b60f020afc03f001601ec018841905c20c920a0cc4d014900560e4801519aa071c698401782ca005a099c03f07c217ec05ac0b50fa1043e17c812f21ae1d9c71b41058d360a24218407d9bf201f417084311bde0414099810f076e09440a0822b04e904ce03e8132820b0ecc09940b584ae11da042c1b50bfe093a023c2050a9d00be023803f08fa14440178085006100be023803f0816011c01f847d020a0b4423f86b31f0a143c05a8397014e05c4114802e820b011c01f8105016a1c5c1cb41058a22057c082848f15de40e205ac047007e11f41978030808f011c1978206808f08940da850f113a0e5c3a180a7008e002c44f802f0015011e11281b5072e1d0c20c82e1014e08d485082a309de087c7f988c3016a143c0ee84f3045e011c0d6827b0e2e09363bc8274845f0e5c053889f005f00bc09c42258a220214103c743006108160c181ac83db33fc4328fe91a5d077635681ec839300540e481dd199d072e69f8d61039633ea0f7c22d029a2b9201bc2bd141a275c01b8ae483d70a4c11841e78a562a547f240e78d36039c0cc41e187ca3d1a0efc72f055d052e34c814b00b5076e1898fea805b0c04238917900590706194832704ca070419141d986fe05b20e2c1370e2607aa0e0c0430661067e0da8da31a7a214c0ec90a6830f059c0c34039860a00e20cdc3f30439058e1ff8162802b076c00a404b87ca012a024c683009101468d4805081770f6c05d418989720a520c3cdfd07521984335401b8daa006a0c0c0d503dd05d6301827882c71f3c4dd8ddf111e39043348854813303cc04c40fb871603ea0a3cf9905a5050e37d83051b6d017e2ef81df0f361e64333805e8123050c0488d01038a36e20a1cd7f19de07746c141338b7a062208fcfe303cd02460e48c5280f7081c03d408182b2122a038c19b233e06b2032c06500e20fec01f407184de1d1401f83f307ee02440f082b300e20c4c10d8f19030205f4040822e812309bc3a2803f07ee0fcc0488a6514720c4c10d8ec91e3206040be8ad9002202060d3878d049901c60f08f570565019613780650856109c3a2808102021d2c53283f11472086c0388ec9057e047c22e8374823f38b4096876302260492080c28507ea0af2040cf5700a101960ba80650e960fd41424071886201c40a383210a2901963a28427085609bc53283f11472086c0cb819b033a371c7a3878100c30dd4191405182ea014420591410d6204040308065035206bc3a28031035a02043d68bb5026502064958ab1125e2ed480840658d6205d42058fa105460144398900d033e392c35782fb175e00c2030d14122a61ac40808175221a102c7d0808106020f0c73385bd030e047c3438061044a22040a18a750e96280455489cb00ca2b2a0a1c74b0f921c8c0a18519147228340748ae4828728a44e289fb156e0df40a14061823e399c13280610579020620582a303820bcc34a8857030e0664102808105d501862a883270e7605d4886830122820f0c358915300c2222450b832302da086c1ce833080c309941fc8175221a1b743588f3b142e058c11185b71c960bc4140806082c7099419b8367068903860b18c8681bf19e412e406f82ba01bc06f80e1020a123c16682e282ab0a0c09c40df85221af406f815485231c54037826f8e8a00c2037c15d00de00c4396836d07021674148865703d209ba1c0c6bd0d6a3a7c7c58e8f22450db60378031070a0384168810506d901be0ae838d00de123c1668380871b1c5407080df0d790e2608d87030faa158a1bbc0e106ed0e162358ed687030b8c21282e486f70dec216838106f610ac6b8438188420dee1bd8381087236821c0c44106f735cc21b8d7e86ef037c069857086e7146443a42a58a1e0dea150c2a1054a000a169c7e7101a24e215fc74b021a43644eb410d86ee00fc15f8e5f06e603cc009814f135e086c1f9816705a61e1c086437f857e0dde3a589d6857f00fc079872d06e60ddc1bc874f138e02cc2e9874304361d142fc89cf0dce))) (q (q (ReplayFast.packedGroup 6 0x625f81ad216a165c3b680050d2a053425f850d223e152c00a859902a63aac003803f009e21f43978021041610640118001068e00ea011c72f21663aac88f90b52196140c5de8235085d0086397818503e10056398806f02fe0a343eb813a800b12fc2368331002a06b40bf8331097e06b42c1826502da14640028233231a0c8a00ac4bf0b2e21f485a81ad096a0a1422d872f0dda001c01f804f07e6005421f8d891b0a16b420c818504160d3c0e98d80802b00fc1f987290e5e001c0278dab1b6210642d68185057a099410580dd02da14640a18322800f1d1420b8006801f1f8c74c875d110e356c360851d1e0e0992003c7430436104c001803f0bf2039406d8043081a007c00380c106522b444e686e71ef9002e01081ad028a016c00a802700162104010806f0e8606b40a283e1002600fc0828731193a04dc0458feb1fce04d478d8ecf0372009401183b1005201ac124844d029a11a43a181b3001e23440304027804206b40a286990e62035414486ba802b00840098f35007e04142e685f90bf6217c10d80db01ca0dac021803d03823d7c03b872311022b4455c80e91405002e010803f00de002c071819701e200540e881be802b1d0c01f800b002a0ecc01081ad032e213408284cd00523d1c01e402180560164023802f00f63a2431b85c500ce00fc010800b02fa11240cc8695007e002c1d985c5046e01a4013846680d3066434a800b07660edc0828f910079019e09f81c5004a31440c481988043011c082802b00b21d0c07c802f027e0b74398807b00fe1d9c2a685c508ce008401380b900d2019c125807d076e0ecc705842e80fb011c082802b00b21d0c017813f05ba1cc403d807f0ece115478d803f006e1d2c0e0407b80560164037802f027e09c42a74047805601bc04380590e86011c7448637007e04fc045801500f608ac1518dff00d20b8c03e8268811700fc0848c9d0141021e0158059005f1d0c0c1402b80de397c2fd802f0056011e0c1813f0116153a015c02f0056397c2fd8047010d022e389819700f5021e39885c5010e0dac045408782ca05f4043408b8d0606dc0e3408780fa05940bc806d0af213ea03ec2a706323c42023ce5f030500be0158e5f0bf600bc05782fd017d00be202802b1cbe17ec39882a302f601bc1b582b501de0d4c0e48111008d00ae72f8511007e01bc2fd802b00fa1acc38f83411fce00bc00a407d80560f842fd8511007e0d5c03e800b005e0ecc217407d8e623c24045811c80570f842fd851100de1cc414482350d5a1c7c1a08fe7005e00aa037c73100fa01bc3a28051014a165419985fb0426005c0bc817d010e04cc04680d10512190c3528c4d2142037c12640d1815e0752052c05110fa0144037807d014a1d1439885fb04260dc2052c05100de02947ab8eea814b1d14121406f80a201ba043cfcb1d3e42a405f406f810e01f4052874307c2143c0378731035a1654199808d005e0912052c07d0e62021c3a18213035a08142ca813f01a20602043ce5f0bf501be01f83ef00fa160c082873102ba01bc7e581a3056a0a3404385cd0bf6431c74f80d92152064c128811504763bac2378487089e31c407e81a9060202940e58107135a0e24079818c814b10f401f84330639021e03e8377214901f608280510262165402c813900fa035c74f80d91f9642a435e80a50ca21224043827b0352151c7da827481af0414028805906be04e403e8731066600fc1b5800b05ba01fc35e8657048901f63988179077208bc16e8df901ae0b840a0876700d22cec244807c845f0ecc3988333007e06441b5803d1099060604686bc827301640288731066600fc00b81390322005209cc0510e620ccc02c801706be37046ff802a8263014401f81390e8a18046f7887d04563d340a98131014104e60288139080a3baa09cc1ad00a2016443e8def0e6206040bc83b9076e1cc400d8138830300fc0d6800b0d320b840c0422b80f637e4099410580a20412114c3230aee0a12113c09914c9089629580ed04b20c8a10fc32312860c9a108c3f5074d081e2e28012812b0254089917b0716187c32941db8bae0ca2021c043047105de0bb85eb062a0e0a05ac3e503b5010e1ac875f008605448d88a208087436410380030e8603dc2fc803f14ea086c53b8a7b016a010c522836b13e1081e00181ac84031a6c88582550a29041617c83df0e62061426c90d1053a3e6c082821083bb05dc20f41db85321a6c17c82c904823adc00e82ff058e076c13490d705ca106410081fb0ab5076e32882ab0e39041e08382b1055a32ea029c46700a506ce34c84c9027506c61fd833a8327428c20485fa831f3cbc1c5871d06ca3eb41c5830b1c9203d20c4c69508cd05661a182bc82af1d2c51c40e581ca0da4059415182a203943af415587e63f42072c21b10ba28cc07280030e8617e401f815101e61a241bc8a23146211cc009415190ba0c9a0a3cbeb05d1039642e8327043628cc3a185ef0b9a036c00180e4822b194431b84f10d79039607986e7144228ac7818a3081b71d0c2fa85ef0549030606d80b508fa11ac15287430b9a46dc193821b146600fc0b386e701ca030451040e5879e007c4d640db88fa11ac15287430b9a29d4132819b007d03460468306816b147423e803f02ce1d0c2e6874507de0c242d587cf103a) (ReplayFast.packedGroup 6 0xcaa015c0030b7a0562014c2650b7a0d12013c0030061007e0ce85b103220242007c0bd01e9003659d82f080130d140124005800600140288a64800b000c0048537057a003415f80f315b2380456281e314720cf43748881001e007c43d882f08c22a7c0d688f3082238b4094806d016e1a64002850f1412063c5678dc4803f1944319400f800614745068011060a2b9489e82f315d500360018ad9057a14dc562810514ca078c51c80f50022002e10d8ae48013000c56c8ac50a3a0af4079801300120414532800b14721c0c18483f110ea000c15e86eb0dce28340fa8ae48017000c0048013057a03cc5628ad901ea2834375814713ca3c0c0218fcf0136040a004c00315b22b1428e82bd01e60afc00485cd13ca406c02184a500a202dc532800b15d618140068a390822003c43d882f0b5205841048215042e018a007c0030906086c17b400d80060a5c07988ad22b21f8437382f70d2a14340a6865508aa08b435f400b8006014453282970a3a0af40798b3b164209841298a39048e1c0c45683f106c21f8c08b875d22ca11fa004c003057a0afc0098ad9158a14740288a6500123f3c57286030dce456451c84110016283403288b08017044c3b1400980062b6456282bd01e6010c781800f0d8603341f78064800f000c059800707c217ec004810500de002c006894d057a2b644a48ac5057e03cc00f8a0d0dd63c0c021820700060af411e8145153d007e0798731007e02cc1ed80bb008a07cc6dd8d4b1b7a3a7c0cf80cf093604641778825047a3b12006c0b3000e1d2c0018009001617ec1f0803f0652099437d851d07f600341ed80bb008a086474f80d3017e3754111400d803e004c01f8323004e003459082f0803f000c132820f003e009c0c1813e804f0c8c13290c7007e0c9c0ad8f6902360df46a2401f807e2fd418683db07163b3c193816100bd002601f80090026007c013832904ca0a141fd81ab02d2059c19383230b7203d406281d8804f1d2c00fc00307c200fc15e8ad914ca03cc1f981868013000c01f8009057a089c56c40098e96000c1f0803f0652099414283fb004e06ac0b4816705e20c9c19185b901f60f0c3674007800600fc0598007002600243a5832902b2007c142802705e22fcc111912d0c122c841934027850a059c1fd851b0b6e223472c85a4803f000c3a58159065200fc1b5851b064600341788bf30436088c19886ab0c060adc0658326801b146c30286a70df20adc0de83270296010a004c003002600fc15e8ad9013203cc5328731020a04343488473153e2fcc5758009061a075c04e816102f6097c021400980060af400980f31c02220434887310a36283400881c315ca28e434a81e5027612840394007800600fc0598749000e007c004834f004e299415e8ad9141a3f643758e99110e3c1c0064009803e17140148327143a002451840298006044c0f08094804f000c01f8007003e0d3c3a583fb06520a140ac86cf1d32225407780258b6e0bc2011c00300c1007e00181a702ae0c9a003c523000e1cc4082816f0292076418c88ab003e1d2c19183311d4e256200fc003057a28340168ae4800f000c0038a65003b1d2c1424007800600fc0038167003a0af40ac86090b8a3124021401d800600fc0038167069606c4004834f1dde1f7c4dd801d0b9a473c058810b17e6283408b8aeb0e023d2a00ec003069606c410e800d8b8a010a004c5c50086044c0cd85cd18461e2a003c1710007007c00180070165000e86c8003001a0392001c00300121d3c19440098e9e436401f8009003a1c141a583970afe046c2a8872d06461b94020811d1721007686c803f0012000c3a7832902a202ac8d18284801b436400485510006104c851874280130034235800d0e0a0b3c3a78223001a007c00483230a4605bc142803f00460a4c14b816d0d360f9417f82f90e5a007c0a4830f06220ae402e801d05921644047402380060ca400f852302de0a140b3872d03d20c9c1fe8149060201d4431400d8e9e0992004c74f04ca0024021800d044619fc01f80231cbe0a12011c00306523f640b38074801b17bc011400988d612fc18f8705004a0d2c1cb867f007e0fdc0068e5f063e1c1401e867f003e0e5c1c38003065201540e98d61001203fa006c003044600fc0ed838706521c143968f9b05f20a640c2828500aa00340958d65045a04bc04b8200804b0c9c6368150800f03dc003401d8d36007c001872d05f2061400e844900963bda011c72d08fa084a00fc0250006053c0098329000e146c011867f0446054401f834b003e05b472f80dd233a0a1200fc003003d0096001814f004a217400f402590ba1d14206814f000e19fc07280230e861734009800301ba00944d78a59047a292a012c14f000e19fc01f874507de1d0c2e68187029e001c33f803f00261ba40018f7d1399008e3a185ef000d008642a84b70659005601f816b03d9000600080150bd616648588153016e414a00ac597000206b4002c50f056a12ac2878e710eda37bc00284ab16ae143c34c81b5216a00540e784f9200e020415d88d900e20a1c04d8349040600f416c81f716ea2e646038c45018e306a00ac4ab0a1e001c05140058956143c3f88dcf03fa13f2000c5971bde1db400390b5007e013c000804316ae16fc2fd8dcf0fe22e9c0b982dd01c1)) (q (ReplayFast.packedGroup 6 0x61402184a11ebe289422d88830c7a200c8ae9012802305546f680c88017000c013874b00150036001874b001a283400480270e0a001400382f514ca0c1401f83f30dd62b145908aeb0dfe03cc2de837300250036001874b01e6009c0048705000a001c397830b041604f428b85330a62004c15086e90036010c7af8881102e00345729183144900363978695047e04ea004c0030022055c001801101e6003400480270e0a0014003803f002a283456286eb1ea61f3c3e3801d1f1a043411680e705f20a64097841905ce08c47cc40158e960046001800d0012001401f81b1004e1c1400382bd009e099419383231ea61f4c3e789bb069a377c44780210b6e19a4178822903f2048c2de80e700860cc400980a902d900360018011001a004c0138705000a001c8c68009007e098c07780dd002a04340ab8003000a00fc3a58a65158a2bac74a83092115005600182bd009e0c9c01782848023000c0068013000a009c3828007231a1064004803f03621cbc85a83331bde21f400b8001009a0044079801502ad005e001803f0bfe02146fc8016802300340028009004e1c14003872f0666004c8c6819d0006106443e90b5009a00fc0af81bb007617fc21f82db000200640ab400d800a009c38285bd000d00260138705000a001c2de8005007e002400880270e0a001c1cf800d021a069418081a11d32221c0798e010025003600184190e5e0a6405a800c8023000c00480270e0a0014003801101ce159a008c0030012159c0018009000a043434880f3004e1c14003918d002228e450686eb062e0076001837d0606009c09081ef1f1900463a580098006009c3828005000e00fc15e832700120a148c680e71bce16fc01e832302da088c181837d10b6223c3e4812106621a54286865503321c5c25c858f08c9002600180270e0a0014003839f0832077c004400d853e32bc1188f99021d00260018005073e10641938309057a009c01f81b10e0a001c06e816d03423a6444a885b0446178c2df8de3100201e42de804303ce007c85984f319850016001802700a2001418f800911c602d4006832701ba05b415e82850202089437e829720be0ca43f08e99112a401411185f117e6406c17882c50085003600180510ace1d2c001800d00261ba40048027000a014447180b514720afc1f8828a8013001400680270012000c00880510ace0074008c003001a004c0288027057a04041328011064e009479d8223000203bc011402580a20a14002800d0026223c446827d1bbe0cc44568fcd02d9008e001801104ca0c9c17886050046381415e8051050a00140068013004e02dc000805701ba05b411085cd09660cbc38d4023801a004c28c8051050a0014013814d06621bb48ac816d0d360be414c83e505910046002800d004e00262088124800b000c006801300a2009c1a78011000a0af414281010646099437888eb0df6146446a82230f9e22340118b2102ee0022011c003057a009c193821f04a62cec17886050b6e4564075834503d605b2002c00300a2159c0028011003b1d2c001800d002628e40f18ac4800b000c391801100a20d3c0068013004e2c8400e874b000a28345628aeb060a16fc16580930085007600180510acd00460018051001a004c013801d1642020c0ee80250046159c001800d00260144013801d1642020c0ee8025025a10441a783050e96027c0088a9f15b209b40a6864704fe0584106402580060af4142810106460bc41118329060a1bc430286f92222401200ec051069e0034009801d004a0a141938323005216fc07680430942009c10d833101121d6c0b640298006003400986f10dfa014408082850e4a009c194851b0d922234802821b04460cc42f8860302ea406c075816d008619bc3ad40258e96007601381230023000c15e800d0f4a01441a7801315ca00443448ad90b7e03b40218f5f08b600dc44182f900920d34418400d8b8a000c01380310b7a060c0068113004a007400240258006003408981830086009c01680310b7a0fbc3a58329064e1bf400e8265005214746ad88330eba207c449855f004900762c78bd118461e2c22381ff0af900360288035003a000c01a8051005a009c01885bd00461e541a78043067a0fbc29b81b50e960ca419380330dde0104198816d029a1a4c7e8829720021f8418d800c80671bf4019836300721f14334866d111237b43d387410b420842020c2f9004e1bbc850833080671bf402086750ba2147401991af111a2152020c37d0dfa1ea47a587cf02c6168414d4035800601440168027006216f40118795069e010c1f782bd14ca001451c809f0d1e1bac7438fdf06fa042c01a87cf0526045c0fd812713ae0d6c147825305c900c60168027006201140208595011a011c71c80ad20122bfa023c1cd04e61c62022c58f008303bc16f82fd1c7100c601380a7005a0144018858f0a462ac45ef81490246205432c82a90b8a014a018c5bd000601441a7806500c200b401380050e9600741328029064e1bec0b1835d04a62cec86b802f85e208840b6402d800601440138411164216f4016802f0e96086c1328029050a0404178832906620cfc28e85b7111e207c06188f7064500be00185bd164210442c785230106047c65090790c4e06bc088808d06f500b600180270b7a01445328005013e) (ReplayFast.packedGroup 3 0x9c005800104360cc2000c00300160af4013800916420bc43538605000a00fc1fd87250e0a001c397800d231a0c2c1c580bd001e082c142813d009e05b429880130b6e0a5c15088910316010c38d8d370002088a006c00300160af400480270e0a0014003872f007e0bd41918285001a17840158223002612d42df8185008602240b6400d8006002c00480270e0a001400382f5050a0c8c15e8b2105e200fc1fd85b711221bcc1a6816d0b7e16f479c804305ae004a005c74b0006002c3448009004e1c140028007001a02f417a80f30e5e00fc5068a650b7a004c008810d032a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28246 : (runProg 6 (evenMask 217) (s28246,get4 s28246 0) p28246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28246 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z751,Z5389,Z751,Z751⟩,⟨Z1569,Z6350,Z1569,Z1569⟩,Z2453⟩,⟨⟨(R u65 Z214 65),Z3876,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1002 68),(R (R Z5691 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,Z6582,Z1808,Z1808⟩,(R u117 Z2750 117)⟩,⟨⟨Z450,Z4510,Z450,Z450⟩,⟨Z1235,Z5958,Z1235,Z1235⟩,⟨(R Z2028 u119 119),Z6998,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z635 78),(R (R Z5005 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1400 32),Z6158,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2241 u123 123),Z7445,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R Z5447 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6422,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,Z2605⟩,⟨⟨(R Z302 u23 23),(R (R Z4096 u48 48) u112 112),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5738,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1871,Z6636,Z1871,Z1871⟩,(R u117 Z2786 117)⟩,⟨⟨Z517,Z4584,Z517,Z517⟩,⟨Z1293,Z6008,Z1293,Z1293⟩,⟨(R u57 Z2102 57),Z7178,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3105⟩,⟨⟨(R u78 Z690 78),Z5044,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1450,Z6206,Z1450,Z1450⟩,⟨Z2308,Z7643,Z2308,Z2308⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z901,Z5507,Z901,Z901⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6484,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,Z2669⟩,⟨⟨(R u4 Z340 4),Z4268,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1114,(R (R Z5799 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1937,Z6834,Z1937,Z1937⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z4662 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1336 u122 122),Z6054,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u110 Z2163 110),Z7239,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3237⟩,⟨⟨Z711,(R (R Z5150 u48 48) u112 112),Z711,Z711⟩,⟨Z1499,Z6254,Z1499,Z1499⟩,⟨(R u110 (R u78 Z2384 78) 110),Z7779,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z950 87),(R (R Z5569 u48 48) u112 112),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1746,Z6536,Z1746,Z1746⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z378 68),Z4380,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u87 Z1172 87),(R (R Z5840 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1984,Z6921,Z1984,Z1984⟩,(R u57 Z2947 57)⟩,⟨⟨Z599,Z4913,Z599,Z599⟩,⟨Z1367,Z6094,Z1367,Z1367⟩,⟨Z2212,Z7343,Z2212,Z2212⟩,Z3351⟩,⟨⟨Z733,(R (R Z5320 u48 48) u112 112),Z733,Z733⟩,⟨Z1535,Z6310,Z1535,Z1535⟩,Z2421,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z755,(R (R Z5400 u48 48) u112 112),Z755,Z755⟩,⟨Z1592,Z6366,Z1592,Z1592⟩,(R u57 (R u53 Z2525 53) 57)⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨(R u68 Z1010 68),Z5717,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1816 u100 100),Z6594,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u53 Z2758 53)⟩,⟨⟨(R Z465 u14 14),Z4520,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1248 57),Z5972,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7013,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3068⟩,⟨⟨Z651,Z5021,Z651,Z651⟩,⟨Z1418,Z6174,Z1418,Z1418⟩,⟨(R Z2264 u48 48),Z7465,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z5472,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1614 32),Z6430,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2610 u122 122)⟩,⟨⟨(R Z307 u23 23),Z4128,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨(R u117 Z1069 117),Z5760,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z6654,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2818 53)⟩,⟨⟨Z531,Z4598,Z531,Z531⟩,⟨Z1305,Z6030,Z1305,Z1305⟩,⟨(R u121 Z2119 121),Z7189,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5086,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1471,Z6214,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z7694,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z911,Z5531,Z911,Z911⟩,⟨(R u65 Z1692 65),Z6500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2692 u56 56)⟩,⟨⟨(R u4 Z347 4),(R (R Z4288 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1124,Z5804,Z1124,Z1124⟩,⟨(R u110 Z1952 110),Z6886,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4669 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1340 u122 122),Z6064,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u110 Z2175 110),Z7249,(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u64 Z3265 64)⟩,⟨⟨Z715,Z5163,Z715,Z715⟩,⟨(R u32 Z1504 32),Z6272,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z7797,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z967,Z5575,Z967,Z967⟩,⟨(R Z1762 u100 100),Z6546,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u87 Z1180 87) u119 119),(R (R Z5845 u48 48) u112 112),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z1998,Z6929,Z1998,Z1998⟩,(R u57 Z2952 57)⟩,⟨⟨Z618,Z4951,Z618,Z618⟩,⟨Z1372,Z6114,Z1372,Z1372⟩,⟨Z2219,Z7367,Z2219,Z2219⟩,Z3357⟩,⟨⟨Z738,(R (R Z5333 u48 48) u112 112),Z738,Z738⟩,⟨(R u78 Z1545 78),Z6318,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2441,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z766 32),Z5407,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u87 Z1596 87),Z6378,(R u87 Z1596 87),(R u87 Z1596 87)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R Z250 u14 14),Z3884,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u68 Z1016 68),Z5724,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z6608,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u78 Z479 78),Z4548,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1271 121),Z5985,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2066 120),Z7079,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3072⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5029 u48 48) u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1435,Z6189,Z1435,Z1435⟩,⟨Z2272,Z7512,Z2272,Z2272⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z875,(R (R Z5481 u48 48) u112 112),Z875,Z875⟩,⟨(R u32 Z1618 32),Z6454,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2634⟩,⟨⟨(R u87 Z321 87),(R (R Z4162 u48 48) u112 112),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1090,(R (R Z5771 u48 48) u112 112),Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z6666,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 Z2901 120)⟩,⟨⟨Z541,Z4620,Z541,Z541⟩,⟨Z1313,Z6038,Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z7193,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5113,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1475,Z6226,Z1475,Z1475⟩,⟨(R u110 Z2325 110),Z7709,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3791,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z916,(R (R Z5544 u48 48) u112 112),Z916,Z916⟩,⟨(R u65 Z1703 65),Z6512,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2697 120)⟩,⟨⟨(R u68 Z361 68),Z4314,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1128,(R (R Z5817 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u110 Z1961 110),Z6905,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,Z6072,Z1347,Z1347⟩,⟨Z2189,Z7284,Z2189,Z2189⟩,Z3317⟩,⟨⟨Z719,(R (R Z5173 u48 48) u112 112),Z719,Z719⟩,⟨(R u32 Z1511 32),Z6284,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2413,Z7834,Z2413,Z2413⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z980 4),(R (R Z5656 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,Z6552,Z1770,Z1770⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1196 32),(R (R Z5852 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2008,Z6937,Z2008,Z2008⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z626 78),(R (R Z4972 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1389 u123 123),Z6126,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2226,Z7424,Z2226,Z2226⟩,Z3376⟩,⟨⟨Z742,(R (R Z5356 u48 48) u112 112),Z742,Z742⟩,⟨(R u32 Z1554 32),Z6326,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2445,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5417,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1602 u96 96),Z6410,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2581⟩,⟨⟨(R u78 Z269 78),Z4080,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5732 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1834 4),Z6622,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z500,(R (R Z4561 u48 48) u112 112),Z500,Z500⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z7160,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z686 78),(R (R Z5039 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1443 u96 96),Z6196,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7588,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z894,(R (R Z5493 u48 48) u112 112),Z894,Z894⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6466,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R (R Z2661 u119 119) u123 123)⟩,⟨⟨Z329,Z4188,Z329,Z329⟩,⟨Z1101,(R (R Z5789 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z6702,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨Z546,(R (R Z4650 u48 48) u112 112),Z546,Z546⟩,⟨Z1325,Z6046,Z1325,Z1325⟩,⟨Z2140,Z7199,Z2140,Z2140⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z707,(R (R Z5141 u48 48) u112 112),Z707,Z707⟩,⟨Z1487,Z6242,Z1487,Z1487⟩,⟨Z2347,Z7738,Z2347,Z2347⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3805,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z941,(R (R Z5559 u48 48) u112 112),Z941,Z941⟩,⟨Z1726,Z6521,Z1726,Z1726⟩,(R u120 Z2710 120)⟩,⟨⟨(R u68 Z371 68),Z4346,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1160 87),(R (R Z5822 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1966,Z6912,Z1966,Z1966⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z587 68),Z4704,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1359,Z6082,Z1359,Z1359⟩,⟨Z2198,Z7298,Z2198,Z2198⟩,Z3327⟩,⟨⟨Z723,Z5185,Z723,Z723⟩,⟨Z1531,Z6304,Z1531,Z1531⟩,Z2417,Z3585⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z987 4),Z5685,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z6570,Z1788,Z1788⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z430 65),(R (R Z4487 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z5868,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2021,Z6972,Z2021,Z2021⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z631 78),Z4996,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1393 u123 123),Z6138,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2236 u123 123),Z7436,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3385⟩,⟨⟨Z747,Z5376,Z747,Z747⟩,⟨(R u32 Z1560 32),Z6332,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2449 u112 112),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z752,(R (R Z5390 u48 48) u112 112),Z752,Z752⟩,⟨Z1572,Z6358,Z1572,Z1572⟩,(R u57 (R u53 Z2512 53) 57)⟩,⟨⟨(R u65 Z218 65),Z3877,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1004 68),(R (R Z5692 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1813 u100 100),Z6584,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u117 Z2751 117)⟩,⟨⟨Z456,Z4511,Z456,Z456⟩,⟨(R u57 Z1239 57),Z5962,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2029 u119 119),Z7006,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u57 Z3015 57)⟩,⟨⟨Z637,Z5007,Z637,Z637⟩,⟨(R u32 Z1401 32),Z6162,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2242,Z7450,Z2242,Z2242⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z5457 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),Z6424,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2607 u122 122)⟩,⟨⟨Z303,Z4116,Z303,Z303⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5740,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1874 53),Z6642,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2788 117)⟩,⟨⟨Z518,(R (R Z4593 u48 48) u112 112),Z518,Z518⟩,⟨Z1299,Z6010,Z1299,Z1299⟩,⟨(R u121 Z2112 121),Z7179,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5046,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1464,Z6208,Z1464,Z1464⟩,⟨(R Z2316 u46 46),Z7649,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z903,Z5508,Z903,Z903⟩,⟨(R u1 Z1663 1),Z6494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2680⟩,⟨⟨(R u4 Z341 4),(R (R Z4285 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1115,(R (R Z5800 u48 48) u112 112),Z1115,Z1115⟩,⟨(R Z1945 u46 46),Z6839,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4664 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1337 u122 122),Z6058,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2164,Z7241,Z2164,Z2164⟩,(R (R (R Z3258 u119 119) u123 123) u128 128)⟩,⟨⟨Z712,Z5155,Z712,Z712⟩,⟨Z1500,Z6258,Z1500,Z1500⟩,⟨(R u110 Z2391 110),Z7784,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z954 87),(R (R Z5570 u48 48) u112 112),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1755,Z6538,Z1755,Z1755⟩,(R u53 Z2726 53)⟩,⟨⟨(R u68 Z379 68),(R (R Z4393 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u87 Z1177 87) u119 119),(R (R Z5841 u48 48) u112 112),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z1985,Z6922,Z1985,Z1985⟩,(R u57 Z2949 57)⟩,⟨⟨Z612,(R (R Z4914 u48 48) u112 112),Z612,Z612⟩,⟨Z1368,Z6102,Z1368,Z1368⟩,⟨Z2214,Z7344,Z2214,Z2214⟩,Z3352⟩,⟨⟨Z734,Z5322,Z734,Z734⟩,⟨(R u78 Z1536 78),Z6312,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2438,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z756,(R (R Z5401 u48 48) u112 112),Z756,Z756⟩,⟨(R u87 Z1593 87),Z6370,(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨Z238,Z3881,Z238,Z238⟩,⟨(R u68 Z1012 68),(R (R Z5718 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1817,Z6602,Z1817,Z1817⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z466 u14 14),Z4524,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1265 121),Z5974,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7028,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u78 Z679 78),(R (R Z5022 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1424,Z6176,Z1424,Z1424⟩,⟨(R Z2267 u48 48),Z7480,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3424⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z859,(R (R Z5474 u48 48) u112 112),Z859,Z859⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6438,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R Z2611 u122 122)⟩,⟨⟨(R u87 Z310 87),Z4134,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1076,(R (R Z5761 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u117 Z1900 117),Z6656,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2820 53)⟩,⟨⟨Z532,Z4600,Z532,Z532⟩,⟨Z1309,Z6032,Z1309,Z1309⟩,⟨(R u121 Z2121 121),Z7190,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z695 78),Z5087,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1472,Z6216,Z1472,Z1472⟩,⟨Z2321,Z7697,Z2321,Z2321⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z913,(R (R Z5535 u48 48) u112 112),Z913,Z913⟩,⟨(R u65 Z1694 65),Z6502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2693 120)⟩,⟨⟨(R u4 Z351 4),Z4308,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1125,Z5806,Z1125,Z1125⟩,⟨Z1954,Z6898,Z1954,Z1954⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4670 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1341,Z6066,Z1341,Z1341⟩,⟨Z2177,Z7254,Z2177,Z2177⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z716,Z5164,Z716,Z716⟩,⟨Z1505,Z6274,Z1505,Z1505⟩,⟨(R (R u110 Z2395 110) u112 112),Z7800,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z973 4),Z5576,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1763,Z6548,Z1763,Z1763⟩,(R u53 Z2731 53)⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u87 Z1181 87) u119 119),(R (R Z5846 u48 48) u112 112),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2003,Z6934,Z2003,Z2003⟩,(R u57 Z2953 57)⟩,⟨⟨Z619,Z4954,Z619,Z619⟩,⟨Z1373,Z6118,Z1373,Z1373⟩,⟨Z2220,Z7412,Z2220,Z2220⟩,Z3372⟩,⟨⟨Z739,Z5334,Z739,Z739⟩,⟨(R u78 Z1546 78),Z6320,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2442,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z5410,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u87 Z1597 87),Z6390,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2560⟩,⟨⟨(R u78 Z262 78),Z3885,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1023,(R (R Z5725 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z6610,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u78 Z485 78),Z4549,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1274 121),Z5986,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2072 120),Z7123,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3076⟩,⟨⟨(R u78 Z683 78),Z5035,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,Z6190,Z1436,Z1436⟩,⟨Z2278,Z7523,Z2278,Z2278⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z882,(R (R Z5488 u48 48) u112 112),Z882,Z882⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6456,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,Z2635⟩,⟨⟨Z322,(R (R Z4164 u48 48) u112 112),Z322,Z322⟩,⟨Z1093,(R (R Z5772 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u117 Z1909 117),Z6678,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2904 120)⟩,⟨⟨Z543,(R (R Z4622 u48 48) u112 112),Z543,Z543⟩,⟨Z1315,Z6040,Z1315,Z1315⟩,⟨(R u121 Z2128 121),Z7194,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3158⟩,⟨⟨(R u78 Z699 78),Z5114,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1476,Z6234,Z1476,Z1476⟩,⟨(R u110 Z2328 110),Z7733,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z917,Z5549,Z917,Z917⟩,⟨Z1706,Z6513,Z1706,Z1706⟩,Z2701⟩,⟨⟨(R u68 Z365 68),Z4328,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1156 87),(R (R Z5818 u48 48) u112 112),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1963,Z6907,Z1963,Z1963⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z581 68),Z4676,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1348,Z6074,Z1348,Z1348⟩,⟨Z2194,Z7295,Z2194,Z2194⟩,Z3319⟩,⟨⟨Z720,(R (R Z5175 u48 48) u112 112),Z720,Z720⟩,⟨(R u32 Z1513 32),Z6294,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2414,Z3577⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z982 4),(R (R Z5665 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,Z6558,Z1773,Z1773⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5854,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2010,Z6938,Z2010,Z2010⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z627 78),Z4978,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1390 u123 123),Z6130,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2228,Z7425,Z2228,Z2228⟩,Z3380⟩,⟨⟨Z743,(R (R Z5366 u48 48) u112 112),Z743,Z743⟩,⟨(R u32 Z1556 32),Z6328,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2446,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5422,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1607 32),Z6412,(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2582⟩,⟨⟨(R u78 Z274 78),Z4088,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u117 Z1056 117),(R (R Z5735 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z6630,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z512,(R (R Z4562 u48 48) u112 112),Z512,Z512⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z7173,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5040 u48 48) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1445 u96 96),Z6198,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2293 u100 100) u112 112),Z7602,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z895,Z5494,Z895,Z895⟩,⟨(R u32 Z1623 32),Z6470,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R (R Z2665 u119 119) u123 123)⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨Z1102,Z5794,Z1102,Z1102⟩,⟨(R u117 Z1917 117),Z6795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z4652 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,Z6048,Z1326,Z1326⟩,⟨Z2151,Z7217,Z2151,Z2151⟩,Z3211⟩,⟨⟨Z708,Z5146,Z708,Z708⟩,⟨Z1495,Z6246,Z1495,Z1495⟩,⟨(R u110 Z2380 110),Z7756,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z942 u23 23),Z5564,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1729,Z6524,Z1729,Z1729⟩,(R Z2716 u100 100)⟩,⟨⟨(R u68 Z372 68),Z4350,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1161 87),Z5823,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1973,Z6914,Z1973,Z1973⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z589 68),Z4708,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1362,Z6084,Z1362,Z1362⟩,⟨Z2204,Z7299,Z2204,Z2204⟩,Z3331⟩,⟨⟨Z724,Z5191,Z724,Z724⟩,⟨(R u78 Z1532 78),Z6305,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2418,Z3589⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3873,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z989 4),(R (R Z5687 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z6578,Z1789,Z1789⟩,(R u117 Z2747 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z4488 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z5872,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R Z2024 u119 119),Z6982,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z632 78),Z5000,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,Z6142,Z1394,Z1394⟩,⟨(R Z2238 u123 123),Z7439,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3386⟩,⟨⟨Z748,Z5381,Z748,Z748⟩,⟨(R u32 Z1563 32),Z6338,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R Z2450 u112 112),Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z753,(R (R Z5397 u48 48) u112 112),Z753,Z753⟩,⟨(R u87 Z1590 87),Z6362,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R u65 Z219 65),Z3878,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1006 68),Z5706,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u100 100),Z6590,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u117 Z2752 117) u119 119)⟩,⟨⟨(R Z461 u14 14),Z4516,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1242 57),Z5966,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z7009,Z2030,Z2030⟩,Z3052⟩,⟨⟨Z639,Z5011,Z639,Z639⟩,⟨(R u32 Z1406 32),Z6170,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2244,Z7453,Z2244,Z2244⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1612 32),Z6426,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2608 u122 122)⟩,⟨⟨(R Z304 u23 23),Z4118,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5752,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1879 53),Z6644,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2789 117)⟩,⟨⟨Z525,(R (R Z4594 u48 48) u112 112),Z525,Z525⟩,⟨Z1300,Z6018,Z1300,Z1300⟩,⟨(R u121 Z2115 121),Z7180,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z692 78),Z5074,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1469,Z6210,Z1469,Z1469⟩,⟨(R Z2318 u46 46),Z7657,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3477⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z905,(R (R Z5525 u48 48) u112 112),Z905,Z905⟩,⟨Z1680,Z6496,Z1680,Z1680⟩,Z2690⟩,⟨⟨(R u4 Z345 4),(R (R Z4286 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1116,(R (R Z5801 u48 48) u112 112),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6853,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4666 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1338 u122 122),Z6060,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u110 Z2167 110),Z7245,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,⟨⟨Z713,Z5156,Z713,Z713⟩,⟨(R u32 Z1501 32),Z6262,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u110 (R u78 Z2392 78) 110),Z7788,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z958,(R (R Z5571 u48 48) u112 112),Z958,Z958⟩,⟨(R Z1760 u100 100),Z6542,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u53 Z2727 53)⟩,⟨⟨Z384,(R (R Z4394 u48 48) u112 112),Z384,Z384⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R Z5842 u48 48) u112 112),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1986,Z6923,Z1986,Z1986⟩,(R u57 Z2950 57)⟩,⟨⟨Z614,Z4920,Z614,Z614⟩,⟨Z1369,Z6110,Z1369,Z1369⟩,⟨Z2215,Z7350,Z2215,Z2215⟩,Z3353⟩,⟨⟨Z736,Z5325,Z736,Z736⟩,⟨(R u78 Z1543 78),Z6314,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2439,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z757,(R (R Z5402 u48 48) u112 112),Z757,Z757⟩,⟨(R u87 Z1594 87),Z6374,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R u68 Z1013 68),Z5719,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z6604,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u78 Z472 78),(R (R Z4526 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2056 u48 48) u56 56),Z7038,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z680 78),Z5023,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1429,Z6182,Z1429,Z1429⟩,⟨(R Z2268 u48 48),Z7501,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,Z5476,Z864,Z864⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6442,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,Z2622⟩,⟨⟨(R u87 Z315 87),Z4136,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1087,(R (R Z5768 u48 48) u112 112),Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z6662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2897 120)⟩,⟨⟨Z538,Z4614,Z538,Z538⟩,⟨Z1310,Z6034,Z1310,Z1310⟩,⟨(R u121 Z2123 121),Z7191,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5095 u48 48) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1473,Z6222,Z1473,Z1473⟩,⟨(R u110 Z2322 110),Z7700,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z914,Z5540,Z914,Z914⟩,⟨(R u65 Z1698 65),Z6508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2694⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1126,Z5809,Z1126,Z1126⟩,⟨(R u110 Z1955 110),Z6901,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4671 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1344,Z6068,Z1344,Z1344⟩,⟨(R u110 Z2180 110),Z7262,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z717,(R (R Z5165 u48 48) u112 112),Z717,Z717⟩,⟨Z1507,Z6276,Z1507,Z1507⟩,⟨Z2401,Z7805,Z2401,Z2401⟩,Z3570⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3840,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u4 Z976 4),Z5579,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u100 100),Z6549,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5850 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2005,Z6935,Z2005,Z2005⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z620 u14 14),(R (R Z4959 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1375,Z6122,Z1375,Z1375⟩,⟨Z2222,Z7414,Z2222,Z2222⟩,Z3373⟩,⟨⟨Z740,Z5338,Z740,Z740⟩,⟨(R Z1548 u96 96),Z6322,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2443,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z785 78),Z5411,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1598,Z6394,Z1598,Z1598⟩,Z2572⟩,⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u53 Z1030 53),Z5730,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1831 4),Z6612,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z490,Z4551,Z490,Z490⟩,⟨(R u121 Z1276 121),Z5990,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7142,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3098⟩,⟨⟨(R u78 Z684 78),(R (R Z5036 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1441 u96 96),Z6193,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2284,Z7536,Z2284,Z2284⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,(R (R Z5491 u48 48) u112 112),Z885,Z885⟩,⟨(R u32 Z1620 32),Z6460,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2649⟩,⟨⟨(R u87 Z323 87),Z4184,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1097,(R (R Z5773 u48 48) u112 112),Z1097,Z1097⟩,⟨(R u117 Z1911 117),Z6680,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z544,(R (R Z4624 u48 48) u112 112),Z544,Z544⟩,⟨Z1317,Z6042,Z1317,Z1317⟩,⟨Z2131,Z7195,Z2131,Z2131⟩,(R Z3183 u46 46)⟩,⟨⟨Z705,(R (R Z5131 u48 48) u112 112),Z705,Z705⟩,⟨Z1478,Z6236,Z1478,Z1478⟩,⟨Z2332,Z7735,Z2332,Z2332⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z938 u23 23),(R (R Z5552 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,(R u120 Z2703 120)⟩,⟨⟨(R u68 Z366 68),(R (R Z4342 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1157 87),(R (R Z5820 u48 48) u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u110 Z1964 110),Z6908,(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z583 68),Z4690,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,Z6078,Z1349,Z1349⟩,⟨Z2195,Z7296,Z2195,Z2195⟩,Z3321⟩,⟨⟨Z721,(R (R Z5176 u48 48) u112 112),Z721,Z721⟩,⟨(R u32 Z1515 32),Z6298,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2415,Z3579⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z984 4),(R (R Z5673 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z6562,Z1782,Z1782⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4485 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1209 87),Z5855,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2012,Z6941,Z2012,Z2012⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z628 78),Z4991,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1391 u123 123),Z6132,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2230,Z7431,Z2230,Z2230⟩,Z3382⟩,⟨⟨Z744,Z5372,Z744,Z744⟩,⟨(R u32 Z1557 32),Z6329,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2447,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z833,(R (R Z5424 u48 48) u112 112),Z833,Z833⟩,⟨(R u32 Z1608 32),Z6414,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2585⟩,⟨⟨Z277,Z4092,Z277,Z277⟩,⟨(R u117 Z1058 117),(R (R Z5736 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z6632,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2784 117)⟩,⟨⟨Z514,(R (R Z4563 u48 48) u112 112),Z514,Z514⟩,⟨Z1282,Z6004,Z1282,Z1282⟩,⟨(R u57 Z2095 57),Z7176,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5041 u48 48) u112 112),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1446 u96 96),Z6202,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2294 u100 100) u112 112),Z7634,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,Z5496,Z897,Z897⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6474,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,Z2666⟩,⟨⟨(R u4 Z335 4),Z4258,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1103,Z5795,Z1103,Z1103⟩,⟨Z1919,Z6796,Z1919,Z1919⟩,(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R Z4654 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,Z6050,Z1328,Z1328⟩,⟨(R Z2157 u46 46),Z7228,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u64 Z3219 64)⟩,⟨⟨Z709,Z5147,Z709,Z709⟩,⟨Z1497,Z6249,Z1497,Z1497⟩,⟨(R u110 (R u78 Z2381 78) 110),Z7760,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z944 87),(R (R Z5566 u48 48) u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1734,Z6526,Z1734,Z1734⟩,(R u53 Z2722 53)⟩,⟨⟨(R u68 Z373 68),Z4352,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1163 87),Z5837,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1977,Z6917,Z1977,Z1977⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z590 68),Z4730,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1363,Z6090,Z1363,Z1363⟩,⟨Z2207,Z7304,Z2207,Z2207⟩,Z3337⟩,⟨⟨Z725,Z5192,Z725,Z725⟩,⟨Z1533,Z6306,Z1533,Z1533⟩,Z2419,Z3591⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3874,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z990 4),(R (R Z5688 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,Z6580,Z1802,Z1802⟩,(R u117 Z2748 117)⟩,⟨⟨Z436,Z4508,Z436,Z436⟩,⟨(R u120 (R u87 Z1218 87) 120),Z5954,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R Z2026 u119 119),Z6989,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z633 78),Z5003,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1395 32),Z6144,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2239 u123 123),Z7441,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3390⟩,⟨⟨Z749,(R (R Z5383 u48 48) u112 112),Z749,Z749⟩,⟨Z1565,Z6340,Z1565,Z1565⟩,(R Z2451 u112 112),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3682,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z754,(R (R Z5398 u48 48) u112 112),Z754,Z754⟩,⟨Z1591,Z6364,Z1591,Z1591⟩,(R u57 (R u53 Z2524 53) 57)⟩,⟨⟨Z225,Z3879,Z225,Z225⟩,⟨(R u68 Z1008 68),(R (R Z5710 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1815 u100 100),Z6592,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2753⟩,⟨⟨(R Z462 u14 14),Z4518,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1244 57),Z5970,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2034,Z7010,Z2034,Z2034⟩,Z3061⟩,⟨⟨Z641,(R (R Z5014 u48 48) u112 112),Z641,Z641⟩,⟨(R u32 Z1407 32),Z6172,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2245,Z7458,Z2245,Z2245⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5466 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6428,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,Z2609⟩,⟨⟨(R Z306 u23 23),Z4120,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u117 Z1067 117),(R (R Z5754 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z6646,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2817 53)⟩,⟨⟨Z526,(R (R Z4596 u48 48) u112 112),Z526,Z526⟩,⟨Z1302,Z6022,Z1302,Z1302⟩,⟨(R u121 Z2117 121),Z7185,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5081 u48 48) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1470,Z6212,Z1470,Z1470⟩,⟨(R Z2319 u46 46),Z7688,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3481⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z908,Z5530,Z908,Z908⟩,⟨(R u65 Z1689 65),Z6498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2691 u56 56)⟩,⟨⟨(R u4 Z346 4),(R (R Z4287 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1119,Z5802,Z1119,Z1119⟩,⟨(R Z1949 u46 46),Z6884,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4668 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1339 u122 122),Z6062,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u110 Z2173 110),Z7248,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z714,(R (R Z5158 u48 48) u112 112),Z714,Z714⟩,⟨(R u32 Z1502 32),Z6266,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u110 (R u78 Z2393 78) 110),Z7794,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z961 87),Z5572,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1761 u100 100),Z6544,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u53 Z2728 53)⟩,⟨⟨Z387,(R (R Z4396 u48 48) u112 112),Z387,Z387⟩,⟨(R (R u87 Z1179 87) u119 119),(R (R Z5844 u48 48) u112 112),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z1995,Z6924,Z1995,Z1995⟩,(R u57 Z2951 57)⟩,⟨⟨Z615,(R (R Z4945 u48 48) u112 112),Z615,Z615⟩,⟨Z1370,Z6112,Z1370,Z1370⟩,⟨Z2216,Z7353,Z2216,Z2216⟩,Z3355⟩,⟨⟨Z737,Z5326,Z737,Z737⟩,⟨Z1544,Z6316,Z1544,Z1544⟩,Z2440,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z5406,Z758,Z758⟩,⟨Z1595,Z6376,Z1595,Z1595⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R Z249 u14 14),Z3883,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u68 Z1015 68),Z5723,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z6606,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z478 78),(R (R Z4528 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),Z5982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2059 120),Z7050,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u78 Z681 78),Z5028,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1430,Z6186,Z1430,Z1430⟩,⟨Z2271,Z7502,Z2271,Z2271⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z869,Z5479,Z869,Z869⟩,⟨(R u32 Z1617 32),Z6450,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2623⟩,⟨⟨(R u87 Z317 87),(R (R Z4161 u48 48) u112 112),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1088,(R (R Z5769 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z6664,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 Z2898 120)⟩,⟨⟨Z540,Z4616,Z540,Z540⟩,⟨Z1311,Z6036,Z1311,Z1311⟩,⟨(R u121 Z2125 121),Z7192,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5108 u48 48) u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1474,Z6224,Z1474,Z1474⟩,⟨(R u110 Z2323 110),Z7702,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z915,Z5541,Z915,Z915⟩,⟨(R u65 Z1700 65),Z6510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2696⟩,⟨⟨(R u4 Z353 4),Z4312,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1127,Z5816,Z1127,Z1127⟩,⟨Z1957,Z6902,Z1957,Z1957⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4672 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,Z6070,Z1346,Z1346⟩,⟨(R Z2186 u122 122),Z7269,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z718,(R (R Z5172 u48 48) u112 112),Z718,Z718⟩,⟨Z1509,Z6282,Z1509,Z1509⟩,⟨Z2412,Z7824,Z2412,Z2412⟩,Z3574⟩⟩,⟨⟨⟨Z175,Z3841,Z175,Z175⟩,⟨(R u4 Z978 4),Z5586,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z6550,Z1765,Z1765⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z415 65),Z4418,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),(R (R Z5851 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2007,Z6936,Z2007,Z2007⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z621 u14 14),Z4960,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1378,Z6125,Z1378,Z1378⟩,⟨Z2224,Z7423,Z2224,Z2224⟩,Z3375⟩,⟨⟨Z741,Z5339,Z741,Z741⟩,⟨Z1553,Z6324,Z1553,Z1553⟩,Z2444,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z786 78),Z5416,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u87 Z1599 87),Z6406,(R u87 Z1599 87),(R u87 Z1599 87)⟩,Z2576⟩,⟨⟨(R u78 Z268 78),Z3951,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u53 Z1032 53),Z5731,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),Z6618,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z493,Z4552,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5994,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z7155,Z2083,Z2083⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5037 u48 48) u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1442 u96 96),Z6194,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7578,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z888,(R (R Z5492 u48 48) u112 112),Z888,Z888⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6462,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R (R Z2660 u119 119) u123 123)⟩,⟨⟨(R u87 Z327 87),Z4186,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1098,Z5778,Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z6682,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z545,Z4644,Z545,Z545⟩,⟨Z1319,Z6044,Z1319,Z1319⟩,⟨Z2136,Z7197,Z2136,Z2136⟩,(R u110 Z3204 110)⟩,⟨⟨Z706,Z5137,Z706,Z706⟩,⟨Z1485,Z6238,Z1485,Z1485⟩,⟨Z2334,Z7736,Z2334,Z2334⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z940 u23 23),Z5557,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1720,Z6515,Z1720,Z1720⟩,Z2707⟩,⟨⟨(R u68 Z367 68),(R (R Z4344 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1158 87),(R (R Z5821 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u110 Z1965 110),Z6909,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z586 68),Z4692,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,Z6080,Z1358,Z1358⟩,⟨Z2196,Z7297,Z2196,Z2196⟩,Z3323⟩,⟨⟨Z722,(R (R Z5177 u48 48) u112 112),Z722,Z722⟩,⟨Z1518,Z6302,Z1518,Z1518⟩,Z2416,Z3581⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z986 4),(R (R Z5680 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z6564,Z1787,Z1787⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z4486 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1211 87),Z5862,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2018,Z6943,Z2018,Z2018⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z629 78),(R (R Z4995 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1392 u123 123),Z6134,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2233,Z7435,Z2233,Z2233⟩,Z3384⟩,⟨⟨Z746,(R (R Z5375 u48 48) u112 112),Z746,Z746⟩,⟨(R u32 Z1559 32),Z6330,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R Z2448 u112 112),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5429,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1609 32),Z6418,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2602⟩,⟨⟨Z281,(R (R Z4094 u48 48) u112 112),Z281,Z281⟩,⟨(R u117 Z1059 117),(R (R Z5737 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z6634,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2785 117)⟩,⟨⟨Z515,(R (R Z4564 u48 48) u112 112),Z515,Z515⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z7177,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u78 Z689 78),Z5042,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,Z6203,Z1447,Z1447⟩,⟨Z2295,Z7640,Z2295,Z2295⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,Z5500,Z899,Z899⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6482,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,Z2668⟩,⟨⟨(R u4 Z339 4),Z4260,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1113,(R (R Z5796 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1924,Z6818,Z1924,Z1924⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4656 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,Z6052,Z1331,Z1331⟩,⟨(R Z2161 u46 46),Z7238,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u64 Z3221 64)⟩,⟨⟨Z710,Z5148,Z710,Z710⟩,⟨Z1498,Z6253,Z1498,Z1498⟩,⟨(R u110 (R u78 Z2383 78) 110),Z7773,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z948 87),(R (R Z5567 u48 48) u112 112),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1736,Z6534,Z1736,Z1736⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z377 68),Z4364,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u87 Z1169 87),(R (R Z5838 u48 48) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1982,Z6920,Z1982,Z1982⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u68 Z592 68),Z4732,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1364,Z6092,Z1364,Z1364⟩,⟨Z2210,Z7333,Z2210,Z2210⟩,Z3341⟩,⟨⟨Z728,Z5317,Z728,Z728⟩,⟨(R u78 Z1534 78),Z6308,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2420,Z3593⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3875,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z999 68),(R (R Z5690 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,Z6581,Z1803,Z1803⟩,(R u117 Z2749 117)⟩,⟨⟨Z440,Z4509,Z440,Z440⟩,⟨(R u120 Z1224 120),Z5956,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2027 u119 119),Z6992,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z634 78),Z5004,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,Z6148,Z1398,Z1398⟩,⟨(R Z2240 u123 123),Z7444,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3412⟩,⟨⟨Z750,Z5388,Z750,Z750⟩,⟨Z1566,Z6342,Z1566,Z1566⟩,(R Z2452 u112 112),Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28246 ok28246)
