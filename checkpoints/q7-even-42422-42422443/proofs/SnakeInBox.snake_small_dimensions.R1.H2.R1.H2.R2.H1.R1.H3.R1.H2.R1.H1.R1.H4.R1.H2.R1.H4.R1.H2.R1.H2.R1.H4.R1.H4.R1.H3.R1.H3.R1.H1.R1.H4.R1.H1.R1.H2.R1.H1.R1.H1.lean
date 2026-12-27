import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s21073 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1035945568885194759) (lf 90119) (lf 90119)) (node (lf 11611234467) (lf 8412724206189379584058) (lf 11611234467) (lf 11611234467)) (lf 132506252353743) (lf 2023655)) (node (node (lf 13624254603) (lf 1144050653250650140) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (lf 190221619118106) (lf 3277089)) (node (node (lf 810731505810817156) (lf 9371783754641110941742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515681) (lf 9371972933313251541088) (lf 1515681) (lf 1515681)) (lf 132506789404841) (lf 3375461)) (node (node (lf 1297089471455658000) (lf 9371873829932193398836) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 6107553867) (lf 96767089967126) (lf 6107553867) (lf 6107553867)) (lf 16040911055) (lf 1135001673023848492))) (node (node (node (lf 1597579) (lf 1144046255673950320) (lf 1597579) (lf 1597579)) (node (lf 11611234445) (lf 131955086458956) (lf 11611234445) (lf 11611234445)) (lf 5839151123) (lf 1121531562716496056)) (node (node (lf 918813498284261508) (lf 9150422824656682041388) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716797751741530132) (lf 138553498501216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 53332287299617) (lf 3424565)) (node (node (lf 2214797333) (lf 123156980039726) (lf 2214797333) (lf 2214797333)) (node (lf 125907840311491) (lf 78074720927756) (lf 125907840311491) (lf 125907840311491)) (lf 909387) (lf 3285391)) (node (node (lf 29140078338083) (lf 9150566944242804670516) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388872717) (lf 7674638256163890004000) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919587536) (lf 1080962874132037639))) (node (node (node (lf 319495) (lf 1080966172666970140) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 117661569302606) (lf 97318524510375) (lf 97318524510375)) (lf 119311441748119) (lf 3162371)) (node (node (lf 3288473615) (lf 8486466138791496826924) (lf 3288473615) (lf 3288473615)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (lf 1062977070777794724) (lf 3547567)) (node (node (lf 1269787) (lf 9298140893534214635566) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 8560117989505461846028) (lf 127007486173379) (lf 127007486173379)) (lf 8389501029) (lf 3449251)) (node (node (lf 11745435815) (lf 7896125300132025040954) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 107763951239216) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 13825515598))) (node (node (node (lf 1646725) (lf 14630469660) (lf 1646725) (lf 1646725)) (node (lf 62125695672337) (lf 9150566958536455831630) (lf 62125695672337) (lf 62125695672337)) (lf 123709622509769) (lf 3211535)) (node (node (lf 14027071633) (lf 9298276000423524368428) (lf 14027071633) (lf 14027071633)) (node (lf 1414162721943142426) (lf 9372026971011221946454) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66527500755045) (lf 3342673)) (node (node (lf 10805797015) (lf 7527109350565335220276) (lf 10805797015) (lf 10805797015)) (node (lf 5973352521) (lf 7674539170375017906196) (lf 5973352521) (lf 5973352521)) (lf 1957999) (lf 3473791)) (node (node (lf 7046897705) (lf 123157785346106) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 127557845188696) (lf 1712209) (lf 1712209)) (lf 16443547829) (lf 15301910628)))) (node (node (node (node (lf 548883) (lf 1135024762163740677) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 9298239979323086733370) (lf 12550791339) (lf 12550791339)) (lf 132506252353741) (lf 13872496543863466164312)) (node (node (lf 11476885643) (lf 98967589650476) (lf 11476885643) (lf 11476885643)) (node (lf 1482931) (lf 139652339056726) (lf 1482931) (lf 1482931)) (lf 14698504347) (lf 3309863)) (node (node (lf 1252013892092182534) (lf 8486421103894734667822) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4765294659) (lf 9372081019704308629600) (lf 4765294659) (lf 4765294659)) (lf 132506789388489) (lf 3539301)) (node (node (lf 1319057) (lf 125356405981236) (lf 1319057) (lf 1319057)) (node (lf 13893214411) (lf 118757322850326) (lf 13893214411) (lf 13893214411)) (lf 16040714415) (lf 11678048302))) (node (node (node (lf 7158066364012550996100) (lf 1144052852877934716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 8043744298613848326220) (lf 11611185293) (lf 11611185293)) (lf 14430134419) (lf 208915598835820)) (node (node (lf 9961448974183116652550) (lf 8855364991469339918380) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16443187381) (lf 136354743648356) (lf 16443187381) (lf 16443187381)) (lf 193520556703776) (lf 3227961)) (node (node (lf 5972959257) (lf 136351119769646) (lf 5972959257) (lf 5972959257)) (node (lf 1026930679425286276) (lf 81373255860236) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958125) (lf 3457393)) (node (node (lf 88253503491431971867082756) (lf 9371954894725486215220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386380) (lf 107762877497376) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1085498367650955440) (lf 1144013269854748679))) (node (node (node (lf 1368199) (lf 981896874993221660) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 126457662455886) (lf 131403519221903) (lf 131403519221903)) (lf 972895731106496662) (lf 3416479)) (node (node (lf 5435957261) (lf 9371909854331165917228) (lf 5435957261) (lf 5435957261)) (node (lf 1405189058262794264) (lf 9150566962934502342742) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 13208400242012188368934) (lf 3211591)) (node (node (lf 50029725442059) (lf 9371954891426951331886) (lf 50029725442059) (lf 50029725442059)) (node (lf 8486430125394151096454) (lf 114358605185036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389500973) (lf 3219847)) (node (node (lf 15503515811) (lf 9150503897146556252218) (lf 15503515811) (lf 15503515811)) (node (lf 12322920481182758518798) (lf 108863999754296) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2007157) (lf 1080977167783411719))) (node (node (node (lf 1384601) (lf 16107044892) (lf 1384601) (lf 1384601)) (node (lf 11879702701) (lf 9150611994532729618510) (lf 11879702701) (lf 11879702701)) (lf 136903762043033) (lf 3195157)) (node (node (lf 1812111379) (lf 98967723868206) (lf 1812111379) (lf 1812111379)) (node (lf 1532085) (lf 8855446081551400173658) (lf 1532085) (lf 1532085)) (lf 66528037642341) (lf 3359067)) (node (node (lf 87971266216078) (lf 8855274923874838855732) (lf 87971266216078) (lf 87971266216078)) (node (lf 14027399367) (lf 90169885884436) (lf 14027399367) (lf 14027399367)) (lf 7584210991) (lf 98964972404764)) (node (node (lf 15637749927) (lf 136351925076026) (lf 15637749927) (lf 15637749927)) (lf 62128917192781) (lf 8121147479) (lf 16107233392)))) (node (node (node (node (lf 1204357) (lf 1144031962157006934) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 9372080998813587701818) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8855446076609906966728) (lf 136905775456473)) (node (node (lf 24740957888523) (lf 9150395803058917769260) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466531) (lf 131956025983066) (lf 1466531) (lf 1466531)) (lf 16980336845) (lf 3457325)) (node (node (lf 1237139) (lf 8043708253324154880046) (lf 1237139) (lf 1237139)) (node (lf 13624729795) (lf 9298276031209849946212) (lf 13624729795) (lf 13624729795)) (lf 136905372803241) (lf 3457383)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (node (lf 13893198019) (lf 87971265249306) (lf 13893198019) (lf 13893198019)) (lf 13577312605488510992464) (lf 1116988373152940037))) (node (node (node (lf 303109) (lf 963864884028997660) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 8486484170782192386124) (lf 26941189349391) (lf 26941189349391)) (lf 1761367) (lf 2072821)) (node (node (lf 13892722831) (lf 119858310889516) (lf 13892722831) (lf 13892722831)) (node (lf 16577405079) (lf 136354877866086) (lf 16577405079) (lf 16577405079)) (lf 123709622460577) (lf 3391803)) (node (node (lf 12416393367) (lf 8412679163596036030510) (lf 12416393367) (lf 12416393367)) (node (lf 56630687899719) (lf 6493974566855176880140) (lf 56630687899719) (lf 56630687899719)) (lf 1958059) (lf 3359091)) (node (node (lf 125906229469349) (lf 9371981916323250487348) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980293) (lf 127554087092256) (lf 13758980293) (lf 13758980293)) (lf 958515) (lf 1080966174076698682))) (node (node (node (lf 204817) (lf 1135019264605519900) (lf 204817) (lf 204817)) (node (lf 1071953480082866318) (lf 139651802185806) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1777753) (lf 3211529)) (node (node (lf 9731956877) (lf 9371927868729675431980) (lf 9731956877) (lf 9731956877)) (node (lf 1515673) (lf 8855446079352376918102) (lf 1515673) (lf 1515673)) (lf 131407277777063) (lf 3457357)) (node (node (lf 12550627467) (lf 9298194936729743179822) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 127552744914956) (lf 1646665) (lf 1646665)) (lf 16175177933) (lf 3441021)) (node (node (lf 3288670247) (lf 7896134307331279798330) (lf 3288670247) (lf 3288670247)) (node (lf 113813078204559) (lf 127556503011396) (lf 113813078204559) (lf 113813078204559)) (lf 8389566565) (lf 14362001413))) (node (node (node (lf 1006739467) (lf 1035945568885194780) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 9371981930616901648462) (lf 16174686383) (lf 16174686383)) (lf 1008925627905540248) (lf 3211543)) (node (node (lf 12013707411) (lf 9150395804158429397038) (lf 12013707411) (lf 12013707411)) (node (lf 2072757) (lf 9150621008329054142554) (lf 2072757) (lf 2072757)) (lf 66528037642281) (lf 3490139)) (node (node (lf 10738647182) (lf 112162266251316) (lf 10738647182) (lf 10738647182)) (node (lf 14564270277) (lf 101165002326036) (lf 14564270277) (lf 14564270277)) (lf 8523735119) (lf 229383)) (node (node (lf 12416589993) (lf 8855401027962940342330) (lf 12416589993) (lf 12416589993)) (lf 101553901350691461298454544) (lf 17114800375) (lf 16912449541)))) (node (node (node (node (lf 1204359) (lf 1144039658604183652) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 119860458373196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 8855446076609772716176) (lf 1121531563521933528)) (node (node (lf 81000833945388945089052676) (lf 102266124582956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (lf 138553499271372) (lf 3309873)) (node (node (lf 1253401) (lf 9298086850338686091310) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 9298276032309361573990) (lf 55530505183301) (lf 55530505183301)) (lf 9150666052578913616040) (lf 3391851)) (node (node (lf 12013838499) (lf 9150548929844295155764) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 118757591285786) (lf 14698504331) (lf 14698504331)) (lf 13577312604388730732592) (lf 12080685108))) (node (node (node (lf 1351813) (lf 12080021532) (lf 1351813) (lf 1351813)) (node (lf 3154468903) (lf 9372026965513663807564) (lf 3154468903) (lf 3154468903)) (lf 12618104419557713788950) (lf 17114775790)) (node (node (lf 13892968591) (lf 136350985551916) (lf 13892968591) (lf 13892968591)) (node (lf 135252279705750) (lf 138554572243056) (lf 135252279705750) (lf 135252279705750)) (lf 13134604257418583777316) (lf 3162431)) (node (node (lf 14563877013) (lf 9298122879135705120814) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821732469624815622) (lf 90169349013516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194661) (lf 3252619)) (node (node (lf 8412526040113757855876) (lf 9372062981116543303732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027432077) (lf 96768163708966) (lf 14027432077) (lf 14027432077)) (lf 1666396741098422322) (lf 13691297868))) (node (node (node (lf 1646727) (lf 1035941170838618140) (lf 1646727) (lf 1646727)) (node (lf 62125695688749) (lf 9298122896727891165262) (lf 62125695688749) (lf 62125695688749)) (lf 66526426882073) (lf 3326217)) (node (node (lf 10805715085) (lf 9150620983040286703660) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 9150621006130030886998) (lf 16711622837) (lf 16711622837)) (lf 1108016365787996326) (lf 3440975)) (node (node (lf 18143888236565) (lf 9372026949020989390894) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028807) (lf 96766553096206) (lf 7047028807) (lf 7047028807)) (lf 15906676909) (lf 3359103)) (node (node (lf 3825541157) (lf 9298086856935755857978) (lf 3825541157) (lf 3825541157)) (node (lf 8781587041621250719886) (lf 118761215164496) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712114405) (lf 14630821978))) (node (node (node (lf 2885804043) (lf 1080983764853276700) (lf 2885804043) (lf 2885804043)) (node (lf 16174686377) (lf 9372081009808703979598) (lf 16174686377) (lf 16174686377)) (lf 1117015867454455960) (lf 3326231)) (node (node (lf 83417800140907063963435012) (lf 102266258800686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 21341093934) (lf 9372026973210245202010) (lf 21341093934) (lf 21341093934)) (lf 128108608659657) (lf 3408225)) (node (node (lf 53328528777233) (lf 9150503893848021368884) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143177) (lf 118757188632596) (lf 15638143177) (lf 15638143177)) (lf 17114734831) (lf 11543814188)) (node (node (lf 3154485291) (lf 8855419042361449857082) (lf 3154485291) (lf 3154485291)) (lf 132505178595533) (lf 17114783975) (lf 17046741118))))) (node (node (node (node (node (lf 548871) (lf 1080981567239487574) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 8855446063959214129210) (lf 12550774955) (lf 12550774955)) (lf 123709085573265) (lf 2023639)) (node (node (lf 10403045515) (lf 95669054717996) (lf 10403045515) (lf 10403045515)) (node (lf 3557187619) (lf 131955757547606) (lf 3557187619) (lf 3557187619)) (lf 1558295504352788506) (lf 3178789)) (node (node (lf 98966046916740) (lf 112161863598126) (lf 98966046916740) (lf 98966046916740)) (node (lf 1450145) (lf 9150621011627589025888) (lf 1450145) (lf 1450145)) (lf 136904835915977) (lf 3391845)) (node (node (lf 1297089471455625232) (lf 117659824472116) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302214667) (lf 107762206408726) (lf 5302214667) (lf 5302214667)) (lf 16040911023) (lf 1144008872278605868))) (node (node (node (lf 1335443) (lf 1144050653720461432) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 136353133035596) (lf 11879686309) (lf 11879686309)) (lf 6107586627) (lf 1121530463204868280)) (node (node (lf 918828891447050372) (lf 112161729380396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716796102272647188) (lf 139653010145376) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 193520556769360) (lf 3473717)) (node (node (lf 3825410069) (lf 125356003328046) (lf 3825410069) (lf 3825410069)) (node (lf 125907840344261) (lf 5903624713299868942348) (lf 125907840344261) (lf 125907840344261)) (lf 909355) (lf 3375473)) (node (node (lf 55528894275619) (lf 9298140896832749518900) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124497688531386436) (lf 96767761055776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1085498367919587504) (lf 1135006071070359604))) (node (node (node (lf 581639) (lf 927853678659469340) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 119860592590926) (lf 97318524510351) (lf 97318524510351)) (lf 119311441649815) (lf 3195139)) (node (node (lf 5435957263) (lf 8855401020266358947884) (lf 5435957263) (lf 5435957263)) (node (lf 66524279119897) (lf 8412697199984778100822) (lf 66524279119897) (lf 66524279119897)) (lf 1099005867796758692) (lf 3195205)) (node (node (lf 32437539397651) (lf 9371927869829187059758) (lf 32437539397651) (lf 32437539397651)) (node (lf 127008023044291) (lf 101164465455116) (lf 127008023044291) (lf 127008023044291)) (lf 7315693645) (lf 3473785)) (node (node (lf 15503532199) (lf 8043699252721969889338) (lf 15503532199) (lf 15503532199)) (node (lf 44535523106831) (lf 118759067680816) (lf 44535523106831) (lf 44535523106831)) (lf 2023603) (lf 13825531982))) (node (node (node (lf 1253521) (lf 15033171996) (lf 1253521) (lf 1253521)) (node (lf 11215841098488869093392) (lf 9298140911126400680014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136904298930391) (lf 3244303)) (node (node (lf 14027202705) (lf 9372062976718496792620) (lf 14027202705) (lf 14027202705)) (node (lf 12550824091) (lf 9298276023513268551766) (lf 12550824091) (lf 12550824091)) (lf 66528037642343) (lf 3408215)) (node (node (lf 10805797007) (lf 102266661453876) (lf 10805797007) (lf 10805797007)) (node (lf 7047094345) (lf 84672327663636) (lf 7047094345) (lf 7047094345)) (lf 7584211047) (lf 3506559)) (node (node (lf 11342766245) (lf 125356808634426) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 1900648) (lf 53331750412365) (lf 53331750412365)) (lf 1135043461982748852) (lf 15435874309)))) (node (node (node (node (lf 548899) (lf 1135024762163740679) (lf 548899) (lf 548899)) (node (lf 11745452171) (lf 9372026955618059157562) (lf 11745452171) (lf 11745452171)) (lf 132505178579089) (lf 13872496543863466164280)) (node (node (lf 13624369291) (lf 7896017206044386557996) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 123159932829786) (lf 12148170915) (lf 12148170915)) (lf 120410617757850) (lf 3375405)) (node (node (lf 10256777027746147745798) (lf 9298077843139431333934) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 9298194966416557129828) (lf 13356277955) (lf 13356277955)) (lf 136904835899593) (lf 3359079)) (node (node (lf 15100813457) (lf 131953475846196) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 1228822) (lf 13758980291) (lf 13758980291)) (lf 9372026984762097385646) (lf 963865983540641797))) (node (node (node (lf 1089541) (lf 837764092583575580) (lf 1089541) (lf 1089541)) (node (lf 15906218125) (lf 9150548943038434689100) (lf 15906218125) (lf 15906218125)) (lf 14698569923) (lf 25502392436)) (node (node (lf 9961593089371192508422) (lf 9150512896649229615148) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002839869819446395028) (lf 138553766936676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101272273) (lf 3277113)) (node (node (lf 5973155865) (lf 138550143057966) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878448541828) (lf 82472767504396) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941707) (lf 3482023)) (node (node (lf 95119098552483) (lf 9298185932829023305780) (lf 95119098552483) (lf 95119098552483)) (node (lf 12249124496039062568972) (lf 114359947362336) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1085497268139327664) (lf 12482723845))) (node (node (node (lf 1630343) (lf 1035940071326973980) (lf 1630343) (lf 1630343)) (node (lf 792729753094504590) (lf 131955220676686) (lf 792729753094504590) (lf 792729753094504590)) (lf 1108004270019068054) (lf 3514795)) (node (node (lf 3288604689) (lf 8855419034664868462636) (lf 3288604689) (lf 3288604689)) (node (lf 1515701) (lf 9298140915524447191126) (lf 1515701) (lf 1515701)) (lf 13208400238713586106406) (lf 3342663)) (node (node (lf 50031738724379) (lf 9298185929530488422446) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 114358605185036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005) (lf 3375485)) (node (node (lf 15503581351) (lf 9298077849736501100602) (lf 15503581351) (lf 15503581351)) (node (lf 12322920480632667160590) (lf 1507384) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8389599349) (lf 1144027563506122757))) (node (node (node (lf 1646745) (lf 16643981340) (lf 1646745) (lf 1646745)) (node (lf 132503030849709) (lf 8855473096552094679118) (lf 132503030849709) (lf 132503030849709)) (lf 136904298930377) (lf 3277077)) (node (node (lf 3422773267) (lf 7896017207143898185774) (lf 3422773267) (lf 3422773267)) (node (lf 1532077) (lf 8855464095949909688410) (lf 1532077) (lf 1532077)) (lf 66527500738633) (lf 3391835)) (node (node (lf 87971266216078) (lf 9150422829054728552500) (lf 87971266216078) (lf 87971266216078)) (node (lf 14564270279) (lf 91269397528596) (lf 14564270279) (lf 14564270279)) (lf 8523735143) (lf 98965106622492)) (node (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (lf 62127843418129) (lf 8523800679) (lf 16643981317)))) (node (node (node (node (lf 1335429) (lf 1117012563415990362) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 113263388508236) (lf 1417261) (lf 1417261)) (lf 8265082710607389065360) (lf 136905641238745)) (node (node (lf 24740957921293) (lf 9297969755648862617644) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466515) (lf 136354072559706) (lf 1466515) (lf 1466515)) (lf 16980385997) (lf 3522861)) (node (node (lf 14429642899) (lf 8486430111093989425198) (lf 14429642899) (lf 14429642899)) (node (lf 945866985711370435) (lf 9372081021903331885156) (lf 945866985711370435) (lf 945866985711370435)) (lf 8855486620552901755048) (lf 3228009)) (node (node (lf 3422855203) (lf 8043744285419708792884) (lf 3422855203) (lf 3422855203)) (node (lf 14698537163) (lf 90170288537626) (lf 14698537163) (lf 14698537163)) (lf 13577312605488510992432) (lf 1144009971319816197))) (node (node (node (lf 565253) (lf 1080958476085461020) (lf 565253) (lf 565253)) (node (lf 3288719399) (lf 9150566957436944203852) (lf 3288719399) (lf 3288719399)) (lf 48934106587207) (lf 2072813)) (node (node (lf 11745222795) (lf 123156845821996) (lf 11745222795) (lf 11745222795)) (node (lf 16577257623) (lf 138553901154406) (lf 16577257623) (lf 16577257623)) (lf 123709555343520) (lf 3473723)) (node (node (lf 14563877015) (lf 8486466139891008454702) (lf 14563877015) (lf 14563877015)) (node (lf 56630687948871) (lf 7674566187574735667212) (lf 56630687948871) (lf 56630687948871)) (lf 1663147) (lf 3391859)) (node (node (lf 6641602578041397330052) (lf 9298239976024551850036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980237) (lf 96768029491236) (lf 13758980237) (lf 13758980237)) (lf 974931) (lf 1080966172666970119))) (node (node (node (lf 598041) (lf 13825064988) (lf 598041) (lf 598041)) (node (lf 1071953480082833550) (lf 8486466157483194499150) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 53332287348809) (lf 3227913)) (node (node (lf 10805715087) (lf 8855446056262632734764) (lf 10805715087) (lf 10805715087)) (node (lf 2039993) (lf 9371954913417183887446) (lf 2039993) (lf 2039993)) (lf 128108608413863) (lf 3490125)) (node (node (lf 14698111115) (lf 9371981913024715604014) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 82472901722126) (lf 4899528773) (lf 4899528773)) (lf 16175177901) (lf 3473789)) (node (node (lf 3825541159) (lf 8043708259921224646714) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 114362497499206) (lf 131405532684431) (lf 131405532684431)) (lf 8389566517) (lf 14362386518))) (node (node (node (lf 1812045835) (lf 1117010363385823260) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 9298239990318203011150) (lf 11879686313) (lf 11879686313)) (lf 1117015867454570648) (lf 3227927)) (node (node (lf 14161191059) (lf 9297969756748374245422) (lf 14161191059) (lf 14161191059)) (node (lf 2072749) (lf 9298194960918998990938) (lf 2072749) (lf 2072749)) (lf 108807456308923179341512744) (lf 3539291)) (node (node (lf 10335993998) (lf 7896125296833490157620) (lf 10335993998) (lf 10335993998)) (node (lf 15638012101) (lf 107762072190996) (lf 15638012101) (lf 15638012101)) (lf 8523735087) (lf 1105948)) (node (node (lf 15637815465) (lf 9150548933142830039098) (lf 15637815465) (lf 15637815465)) (lf 101553901350691461164236816) (lf 16712130791) (lf 16912523388)))) (node (node (node (node (lf 1597575) (lf 1144040758115811430) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292748) (lf 123158993305676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1728595) (lf 1121531563521933496)) (node (node (lf 81000834017446539126980612) (lf 7896044227642150830124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 126458870415456) (lf 31339638579237) (lf 31339638579237)) (lf 16913219788) (lf 3326257)) (node (node (lf 1677910037) (lf 9371873826633658515502) (lf 1677910037) (lf 1677910037)) (node (lf 11953832472922519257092) (lf 9372081023002843512934) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 909421) (lf 3457387)) (node (node (lf 11476983971) (lf 9298122882434240004148) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1261594) (lf 1679437) (lf 1679437)) (lf 132507191877809) (lf 12080701492))) (node (node (node (lf 1613957) (lf 12482723868) (lf 1613957) (lf 1613957)) (node (lf 3154468879) (lf 9298276018015710412876) (lf 3154468879) (lf 3154468879)) (lf 103367511405016791359471638) (lf 2089206)) (node (node (lf 7600842263877932630150) (lf 138550008840236) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252279607446) (lf 139654083887216) (lf 135252279607446) (lf 135252279607446)) (lf 13134604257418382180388) (lf 3244351)) (node (node (lf 12416458905) (lf 9371909855430677545006) (lf 12416458905) (lf 12416458905)) (node (lf 118211393167559) (lf 91268860657676) (lf 118211393167559) (lf 118211393167559)) (lf 8389533805) (lf 3375481)) (node (node (lf 1368103) (lf 9372080995515052818484) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 96768163708966) (lf 130306155323533) (lf 130306155323533)) (lf 2023669) (lf 13690830855))) (node (node (node (lf 1187973) (lf 1080977167783411740) (lf 1187973) (lf 1187973)) (node (lf 62125695688745) (lf 9371909873022863589454) (lf 62125695688745) (lf 62125695688745)) (lf 66526963769417) (lf 3195149)) (node (node (lf 11879456909) (lf 9298194935630231552044) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 9298194958719975735382) (lf 16711622825) (lf 16711622825)) (lf 1108016365720617126) (lf 3457359)) (node (node (lf 18143888236557) (lf 9298276001523035996206) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416069) (lf 1163278) (lf 5436416069) (lf 5436416069)) (lf 16980484301) (lf 3383707)) (node (node (lf 7046766629) (lf 9371873833230728282170) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656526) (lf 1704016) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712114357) (lf 14630838362))) (node (node (node (lf 9597722763) (lf 1080990361923141660) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 119861129461846) (lf 16174686353) (lf 16174686353)) (lf 1794139) (lf 3178785)) (node (node (lf 10182728842672787832836) (lf 7896044228741662457902) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 21341651002) (lf 9298276025712291807322) (lf 21341651002) (lf 21341651002)) (lf 128108608659625) (lf 3473761)) (node (node (lf 1297054836503805968) (lf 113261777895476) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1663051) (lf 1212436) (lf 1663051) (lf 1663051)) (lf 16175194319) (lf 1026915281966759980)) (node (node (lf 3959791659) (lf 9150566947541339553850) (lf 3959791659) (lf 3959791659)) (lf 114912858316945) (lf 17114783959) (lf 17046683655))))) (node (node (node (node (node (lf 155659) (lf 1117010363385823237) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 9150593969139103825978) (lf 11611234443) (lf 11611234443)) (lf 132505178595473) (lf 2039929)) (node (node (lf 11476787339) (lf 7895990184446622285868) (lf 11476787339) (lf 11476787339)) (node (lf 3557187603) (lf 136353804124246) (lf 3557187603) (lf 3557187603)) (lf 1558295504352788506) (lf 3195173)) (node (node (lf 98966248267908) (lf 7896125293534955274286) (lf 98966248267908) (lf 98966248267908)) (node (lf 12349472928) (lf 9298240000213807661152) (lf 12349472928) (lf 12349472928)) (lf 136904835915945) (lf 3424613)) (node (node (lf 1319065) (lf 119858847760436) (lf 1319065) (lf 1319065)) (node (lf 6107521091) (lf 108861718052886) (lf 6107521091) (lf 6107521091)) (lf 17114718415) (lf 927837185984806919))) (node (node (node (lf 1597587) (lf 1144050653250650119) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 138552156323916) (lf 11879686285) (lf 11879686285)) (lf 14698602707) (lf 2072701)) (node (node (lf 918828891648401540) (lf 7896125292435443646508) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170917) (lf 126459138850916) (lf 12148170917) (lf 12148170917)) (lf 1585320401054597152) (lf 3522869)) (node (node (lf 5972893717) (lf 126455514972206) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 7231790286609372577804) (lf 918844288368394372) (lf 918844288368394372)) (lf 614443) (lf 3408241)) (node (node (lf 29140078370853) (lf 9371927873127721943092) (lf 29140078370853) (lf 29140078370853)) (node (lf 12248998395249496195084) (lf 8560118000500578123808) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8892402629997261095088) (lf 1144013269854748677))) (node (node (node (lf 1171591) (lf 13690830876) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 123159127523406) (lf 97318524477583) (lf 97318524477583)) (lf 135804250415255) (lf 3227907)) (node (node (lf 2214731789) (lf 9150548925446248644652) (lf 2214731789) (lf 2214731789)) (node (lf 1405154423310975000) (lf 8486484176279750525014) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1099008066820014244) (lf 3227973)) (node (node (lf 50029725442067) (lf 8855446057362144362542) (lf 50029725442067) (lf 50029725442067)) (node (lf 127008023109831) (lf 107761535320076) (lf 127008023109831) (lf 127008023109831)) (lf 7315693613) (lf 3506553)) (node (node (lf 11745419427) (lf 8265060181606887161914) (lf 11745419427) (lf 11745419427)) (node (lf 12322920481182758551622) (lf 1441840) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1728691) (lf 963883579015348302))) (node (node (node (lf 1384593) (lf 15301640220) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 8855446074954330406990) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 123709622509721) (lf 3260687)) (node (node (lf 7674638256168252850316) (lf 9372080991117006307372) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550758555) (lf 9372062999808240975958) (lf 12550758555) (lf 12550758555)) (lf 66527500755017) (lf 3424599)) (node (node (lf 10805764239) (lf 7896044232040197341236) (lf 10805764239) (lf 10805764239)) (node (lf 7047159881) (lf 7674566191972782178324) (lf 7047159881) (lf 7047159881)) (lf 8523751535) (lf 1105925)) (node (node (lf 11879653543) (lf 126456320278586) (lf 11879653543) (lf 11879653543)) (lf 62127843434573) (lf 8523817079) (lf 15436128358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144031961552699397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 9298276008120105762874) (lf 12550758563) (lf 12550758563)) (lf 132506252353737) (lf 13872496543863466033208)) (node (node (lf 7453250302387237781643) (lf 8043591158634331406380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (lf 15101288653) (lf 3391789)) (node (node (lf 1252047977019793414) (lf 113261375242286) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 13624713411) (lf 9298240002412830916708) (lf 13624713411) (lf 13624713411)) (lf 136904835899561) (lf 3408231)) (node (node (lf 1843361) (lf 136351522422836) (lf 1843361) (lf 1843361)) (node (lf 14698520779) (lf 127553416003606) (lf 14698520779) (lf 14698520779)) (lf 1974385) (lf 963865983540641799))) (node (node (node (lf 106501) (lf 927836086473162780) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 9298122895628379537484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698569875) (lf 25502392428)) (node (node (lf 81605370723237347941498886) (lf 9371873825534146887724) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416606359) (lf 139653278580836) (lf 12416606359) (lf 12416606359)) (lf 15101272225) (lf 3309881)) (node (node (lf 10268893333) (lf 139649654702126) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878649892996) (lf 7674539165976971395084) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941675) (lf 3506545)) (node (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 118757993938976) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974965) (lf 12483338298))) (node (node (node (lf 204807) (lf 1080976068271767580) (lf 204807) (lf 204807)) (node (lf 1071953480082866342) (lf 136353267253326) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1108004270018969750) (lf 3383707)) (node (node (lf 5436088337) (lf 9150566939844758159404) (lf 5436088337) (lf 5436088337)) (node (lf 16711622837) (lf 9371927891819419615318) (lf 16711622837) (lf 16711622837)) (lf 13208400242012120989734) (lf 3375437)) (node (node (lf 12550627475) (lf 8855473078959908634670) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093574) (lf 118756651761676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177957) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 9371864826031473524794) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 108864805060676) (lf 114912858267791) (lf 114912858267791)) (lf 8121131109) (lf 1144027563976278094))) (node (node (node (lf 1646761) (lf 16912449564) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 9150621001731984375886) (lf 11879702697) (lf 11879702697)) (lf 136904298930329) (lf 3293461)) (node (node (lf 10134659219) (lf 8043591159733843034158) (lf 10134659219) (lf 10134659219)) (node (lf 2072763) (lf 9150612001129799385178) (lf 2072763) (lf 2072763)) (lf 66527500738601) (lf 3440987)) (node (node (lf 10738679958) (lf 9297996781644673400884) (lf 10738679958) (lf 10738679958)) (node (lf 15638012103) (lf 96766955749396) (lf 15638012103) (lf 15638012103)) (lf 7449927759) (lf 229381)) (node (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (lf 101553310987325458780586000) (lf 8523800663) (lf 16644087928)))) (node (node (node (node (lf 1597573) (lf 1117018060839911524) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 9150512914241415659596) (lf 26941055131685) (lf 26941055131685)) (lf 8855446076609906966672) (lf 136905641107641)) (node (node (lf 42334217805837) (lf 9371756731943835041836) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (lf 15034171596) (lf 3457327)) (node (node (lf 14429642899) (lf 8855364992568851546158) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 9150666050922397696102) (lf 1613893) (lf 1613893)) (lf 9150634525732254580904) (lf 3342697)) (node (node (lf 11208532131) (lf 8486466143189543338036) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 8560117997202043240474) (lf 13893197963) (lf 13893197963)) (lf 111225344864161882050265136) (lf 1144009971319816199))) (node (node (node (lf 1155205) (lf 11677319196) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 9298140910026889052236) (lf 26941189316623) (lf 26941189316623)) (lf 48934106488855) (lf 8523800687)) (node (node (lf 13892706443) (lf 125355869110316) (lf 13892706443) (lf 13892706443)) (node (lf 101167016493206) (lf 139653412798566) (lf 101167016493206) (lf 101167016493206)) (lf 1876069) (lf 3506491)) (node (node (lf 10805780629) (lf 8855401021365870575662) (lf 10805780629) (lf 10805780629)) (node (lf 98530627489893313900199942) (lf 87970325725196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130857723052202) (lf 3424627)) (node (node (lf 8412490009117514285188) (lf 9372026952319524274228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027432133) (lf 118758262374436) (lf 14027432133) (lf 14027432133)) (lf 974899) (lf 1135009369000722437))) (node (node (node (lf 79791760605869320014184452) (lf 963883575726948380) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071952929991475342) (lf 8855401038958056620110) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 66526963769431) (lf 3260681)) (node (node (lf 11879456911) (lf 9371954890327439704108) (lf 11879456911) (lf 11879456911)) (node (lf 16711622825) (lf 9150611998930776129622) (lf 16711622825) (lf 16711622825)) (lf 131407143297191) (lf 3359055)) (node (node (lf 14698373275) (lf 9150666020136072118318) (lf 14698373275) (lf 14698373275)) (node (lf 5436416071) (lf 87970459942926) (lf 5436416071) (lf 5436416071)) (lf 16980484325) (lf 3506557)) (node (node (lf 7046766631) (lf 8265069188806141919290) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074416656582) (lf 1622086) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7852564533) (lf 14362402902))) (node (node (node (lf 5033271307) (lf 1144031961552699420) (lf 5033271307) (lf 5033271307)) (node (lf 11879686289) (lf 9372026966613175435342) (lf 11879686289) (lf 11879686289)) (lf 1117012018962432152) (lf 3277079)) (node (node (lf 10403111059) (lf 9371756733043346669614) (lf 10403111059) (lf 10403111059)) (node (lf 138550948823212) (lf 9371981937213971415130) (lf 138550948823212) (lf 138550948823212)) (lf 132506789404901) (lf 3318163)) (node (node (lf 1318945) (lf 8043699249423435006004) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 108861583835156) (lf 14564335817) (lf 14564335817)) (lf 7449731119) (lf 810742499852582956)) (node (node (lf 15637881001) (lf 9298122885732774887482) (lf 15637881001) (lf 15637881001)) (lf 114912858317001) (lf 16712130775) (lf 16912449543)))) (node (node (node (node (lf 1204363) (lf 1135039055815114757) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 125358016593996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6107619411) (lf 1121531563521802424)) (node (node (lf 81000834017453136398098436) (lf 8264979109117012951084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638464533) (lf 131956428636256) (lf 31339638464533) (lf 31339638464533)) (lf 16913268940) (lf 3309875)) (node (node (lf 2214797335) (lf 117659421818926) (lf 2214797335) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 9372081028500401651824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 893003) (lf 3506539)) (node (node (lf 801734203301724323) (lf 9371909858729212428340) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 44535388921925) (lf 90170691190816) (lf 44535388921925) (lf 44535388921925)) (lf 132507057660081) (lf 1080962874132037637))) (node (node (node (lf 122887) (lf 963872580610506780) (lf 122887) (lf 122887)) (node (lf 3154436111) (lf 9372062994310682837068) (lf 3154436111) (lf 3154436111)) (lf 12618104419557713690646) (lf 2089198)) (node (node (lf 1140973581) (lf 139649520484396) (lf 1140973581) (lf 1140973581)) (node (lf 135251876954262) (lf 138555109113976) (lf 135251876954262) (lf 135251876954262)) (lf 1099008067021611204) (lf 3277119)) (node (node (lf 14563942553) (lf 8855419035764380090414) (lf 14563942553) (lf 14563942553)) (node (lf 127007486189767) (lf 7674638245168773726220) (lf 127007486189767) (lf 127007486189767)) (lf 7584194637) (lf 3408249)) (node (node (lf 10846892702916925472774) (lf 7600977394952135344186) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15906480269) (lf 108862791794726) (lf 15906480269) (lf 15906480269)) (lf 2007251) (lf 1135019265209892940))) (node (node (node (lf 1253509) (lf 1135020364117164060) (lf 1253509) (lf 1253509)) (node (lf 62125695688721) (lf 8486484171881704013902) (lf 62125695688721) (lf 62125695688721)) (lf 66526963769369) (lf 3260685)) (node (node (lf 14026940557) (lf 9298239971626505338924) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 9371981935014948159574) (lf 16711622809) (lf 16711622809)) (lf 1908841) (lf 3244369)) (node (node (lf 15944730714125) (lf 9372062977818008420398) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 127552879132686) (lf 5973286981) (lf 5973286981)) (lf 16980484269) (lf 3408255)) (node (node (lf 3825606697) (lf 117660227125306) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416623758) (lf 127557308317776) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16980549861) (lf 15033491552))) (node (node (node (lf 10403029131) (lf 1135033558256893980) (lf 10403029131) (lf 10403029131)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 190221619183690) (lf 3211553)) (node (node (lf 810731505810817156) (lf 8855274920576303972398) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 21341650990) (lf 9372063002007264231514) (lf 21341650990) (lf 21341650990)) (lf 136905372803303) (lf 3490145)) (node (node (lf 10625756950164750401552) (lf 8043708256622689763380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5302231115) (lf 127553281785876) (lf 5302231115) (lf 5302231115)) (lf 16175194287) (lf 1035922481221517356)) (node (node (lf 3959808043) (lf 9298140900131284402234) (lf 3959808043) (lf 3959808043)) (lf 123709085573321) (lf 2089207) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 1117010363385823239) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 9298167921729048674362) (lf 11745452195) (lf 11745452195)) (lf 132505178579145) (lf 66527500640313)) (node (node (lf 13624270987) (lf 6862999537914772619308) (lf 13624270987) (lf 13624270987)) (node (lf 11289668610479358230546) (lf 138552827412566) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14698569883) (lf 3162407)) (node (node (lf 1237015) (lf 8043699246124900122670) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 9372026976508780085344) (lf 1597507) (lf 1597507)) (lf 136905372803301) (lf 3457381)) (node (node (lf 15100813465) (lf 123157382692916) (lf 15100813465) (lf 15100813465)) (node (lf 6107521035) (lf 114359276273686) (lf 6107521035) (lf 6107521035)) (lf 17114718383) (lf 11678031918))) (node (node (node (lf 1597603) (lf 1144052852743716988) (lf 1597603) (lf 1597603)) (node (lf 15906250925) (lf 139651667968076) (lf 15906250925) (lf 15906250925)) (lf 14430134467) (lf 208915598835820)) (node (node (lf 1171471) (lf 9371864818334892130348) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 131956697071716) (lf 12416622741) (lf 12416622741)) (lf 193520556769312) (lf 3211577)) (node (node (lf 3825475609) (lf 131953073193006) (lf 3825475609) (lf 3825475609)) (node (lf 8412634141899923931268) (lf 7674512144379207122956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630363545496010794) (lf 3441009)) (node (node (lf 55528894341157) (lf 8855446060660679245876) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827885064449117683724) (lf 101165807632416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1085498367919390896) (lf 1144013270325116980))) (node (node (node (lf 1237127) (lf 963882476215304220) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 125358150811726) (lf 131403519221927) (lf 131403519221927)) (lf 1108004270019068102) (lf 3293443)) (node (node (lf 3288473613) (lf 9298122878036193493036) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 8855419057754612645974) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 13208400242012188368966) (lf 3162439)) (node (node (lf 32437539397643) (lf 9150593962542034059310) (lf 32437539397643) (lf 32437539397643)) (node (lf 7896134315035445444742) (lf 108861046964236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501005) (lf 3187075)) (node (node (lf 127005338427555) (lf 8855355991966666555450) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322920481182758551566) (lf 127555160834096) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 135256306499762) (lf 1035941170838618119))) (node (node (node (lf 1646737) (lf 15435874332) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 8855464089352839921742) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 136903762043081) (lf 3326223)) (node (node (lf 1543675923) (lf 6862999539014284247086) (lf 1543675923) (lf 1543675923)) (node (lf 102816283967642) (lf 9372081014206750490710) (lf 102816283967642) (lf 102816283967642)) (lf 66527500754985) (lf 3277145)) (node (node (lf 10403111055) (lf 8264979113515059462196) (lf 10403111055) (lf 10403111055)) (node (lf 13490512069) (lf 87970862596116) (lf 13490512069) (lf 13490512069)) (lf 7584211023) (lf 1089543)) (node (node (lf 12416524455) (lf 131953878499386) (lf 12416524455) (lf 12416524455)) (lf 62128917192783) (lf 8121147495) (lf 16107217008)))) (node (node (node (node (lf 1138821) (lf 1144031961552699399) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 9372062984415078187066) (lf 12550758539) (lf 12550758539)) (lf 132506252353681) (lf 113643491687329514818043960)) (node (node (lf 1155085) (lf 8855247897879028072492) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 126458467762266) (lf 1532083) (lf 1532083)) (lf 16980386011) (lf 3440941)) (node (node (lf 1253527) (lf 7896134300734210031662) (lf 1253527) (lf 1253527)) (node (lf 14161584323) (lf 9372026978707803340900) (lf 14161584323) (lf 14161584323)) (lf 136905372803273) (lf 3424615)) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 7674566195271317061658) (lf 13758980235) (lf 13758980235)) (lf 62129454063665) (lf 1080959577006932014))) (node (node (node (lf 172037) (lf 11543085084) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 9371909871923351961676) (lf 1433647) (lf 1433647)) (lf 981902380672499858) (lf 208915598835820)) (node (node (lf 11745239183) (lf 117659287601196) (lf 11745239183) (lf 11745239183)) (node (lf 12416508055) (lf 131956831289446) (lf 12416508055) (lf 12416508055)) (lf 15101206689) (lf 3359035)) (node (node (lf 10805780631) (lf 8043744282121173909550) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 84671790792716) (lf 1630279) (lf 1630279)) (lf 1958091) (lf 3539313)) (node (node (lf 125905692598437) (lf 9298194940028278063156) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082829) (lf 1310752) (lf 114912724082829) (lf 114912724082829)) (lf 958547) (lf 1080966172666970117))) (node (node (node (lf 204805) (lf 1117004865827602460) (lf 204805) (lf 204805)) (node (lf 8781442908838841073806) (lf 138552290541646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1108003719927611542) (lf 3178761)) (node (node (lf 5436219409) (lf 9298140892434703007788) (lf 5436219409) (lf 5436219409)) (node (lf 1515689) (lf 8486511197877514797142) (lf 1515689) (lf 1515689)) (lf 131407277777095) (lf 3391821)) (node (node (lf 14698111123) (lf 9150620984139798331438) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 1146892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980517101) (lf 3416479)) (node (node (lf 1384489) (lf 113262180548666) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 118760409858116) (lf 131405666967695) (lf 131405666967695)) (lf 8121131061) (lf 1144027563506122759))) (node (node (node (lf 7379454317793767374980) (lf 17046683676) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 9298194954321929224270) (lf 11879702673) (lf 11879702673)) (lf 1117015867454570696) (lf 3162391)) (node (node (lf 10403094675) (lf 8855247898978539700270) (lf 10403094675) (lf 10403094675)) (node (lf 1482925) (lf 8855473103149164445786) (lf 1482925) (lf 1482925)) (lf 66528037642313) (lf 3473755)) (node (node (lf 10738679950) (lf 9371783757939645825076) (lf 10738679950) (lf 10738679950)) (node (lf 14027399365) (lf 8560117993903508357140) (lf 14027399365) (lf 14027399365)) (lf 7449927727) (lf 1089564)) (node (node (lf 15637749925) (lf 8043744288718243676218) (lf 15637749925) (lf 15637749925)) (lf 101553901283135817486237712) (lf 7986798679) (lf 16644104312)))) (node (node (node (node (lf 1138823) (lf 1135032459349426276) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 117661435084876) (lf 26941055082509) (lf 26941055082509)) (lf 8855446076609906933904) (lf 136904835801273)) (node (node (lf 80999653353768227677749252) (lf 7600896322462261133356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (lf 16913268954) (lf 3244337)) (node (node (lf 1761431) (lf 9150512897748741242926) (lf 1761431) (lf 1761431)) (node (lf 55530505150531) (lf 9298240003512342544486) (lf 55530505150531) (lf 55530505150531)) (lf 9150666052579047833768) (lf 3359083)) (node (node (lf 11476967587) (lf 8855401024664405458996) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 101165404979226) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510795824) (lf 927840488210939956))) (node (node (node (lf 1220741) (lf 963865983540641820) (lf 1220741) (lf 1220741)) (node (lf 3288719375) (lf 9298194953222417596492) (lf 3288719375) (lf 3288719375)) (lf 12618104419557713788998) (lf 210015244697710)) (node (node (lf 113811198697611) (lf 131952938975276) (lf 113811198697611) (lf 113811198697611)) (node (lf 135252279705766) (lf 136355548954736) (lf 135252279705766) (lf 135252279705766)) (lf 13134604257418583777348) (lf 3522875)) (node (node (lf 12416393365) (lf 9150548926545760272430) (lf 12416393365) (lf 12416393365)) (node (lf 98531217785703672605851654) (lf 90169349013516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613) (lf 3473779)) (node (node (lf 8412526037914533249156) (lf 9298276004821570879540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906513101) (lf 1343524) (lf 15906513101) (lf 15906513101)) (lf 679987) (lf 13690830853))) (node (node (node (lf 1253511) (lf 981897974504865820) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 9150548944137946316878) (lf 1450033) (lf 1450033)) (lf 53332287348761) (lf 3293449)) (node (node (lf 14026940559) (lf 8855464070661142249516) (lf 14026940559) (lf 14026940559)) (node (lf 16711622809) (lf 8855473100950141190230) (lf 16711622809) (lf 16711622809)) (lf 1108016365787996358) (lf 3408207)) (node (node (lf 981886983751221386) (lf 9298239972726016966702) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286983) (lf 91268994875406) (lf 5973286983) (lf 5973286983)) (lf 15906676941) (lf 3539325)) (node (node (lf 3288670245) (lf 9150512904345811009594) (lf 3288670245) (lf 3288670245)) (node (lf 936862535504150670) (lf 127556637229126) (lf 936862535504150670) (lf 936862535504150670)) (lf 16980582645) (lf 14630469637))) (node (node (node (lf 1812062219) (lf 1035947767908483100) (lf 1812062219) (lf 1812062219)) (node (lf 16174686381) (lf 9372062995410194464846) (lf 16174686381) (lf 16174686381)) (lf 9150593986187843141784) (lf 3293463)) (node (node (lf 14161240211) (lf 7600896323561772761134) (lf 14161240211) (lf 14161240211)) (node (lf 8523309103) (lf 9298239996915272777818) (lf 8523309103) (lf 8523309103)) (lf 136904835916005) (lf 3375457)) (node (node (lf 53328528777241) (lf 8855355988668131672116) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638077641) (lf 114359142055956) (lf 15638077641) (lf 15638077641)) (lf 16175194343) (lf 11543085061)) (node (node (lf 1400875) (lf 9371909862027747311674) (lf 1400875) (lf 1400875)) (lf 123709085573325) (lf 2040055) (lf 17046683653)))) (node (node (node (node (lf 1335435) (lf 1135039055815114759) (lf 1335435) (lf 1335435)) (node (lf 11879686315) (lf 126457528238156) (lf 11879686315) (lf 11879686315)) (lf 5839151171) (lf 9187586568371679461560)) (node (node (lf 774698310208405636) (lf 8855274919476792344620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716797751741530148) (lf 136354475212896) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1843297) (lf 3375413)) (node (node (lf 3825410071) (lf 119858445107246) (lf 3825410071) (lf 3825410071)) (node (lf 112713432342723) (lf 9372081032898448162936) (lf 112713432342723) (lf 112713432342723)) (lf 892971) (lf 3539307)) (node (node (lf 1351717) (lf 8855419039062914973748) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 90170691190816) (lf 42336231399437) (lf 42336231399437)) (lf 132506789224625) (lf 1080962875541815348))) (node (node (node (lf 188423) (lf 981886979388424220) (lf 188423) (lf 188423)) (node (lf 91277957880799342247591950) (lf 9372081008709192351820) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12618104419007622332438) (lf 17114775790)) (node (node (lf 2214731791) (lf 8043744281021662281772) (lf 2214731791) (lf 2214731791)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (lf 1099008067021611172) (lf 3350935)) (node (node (lf 14564139161) (lf 9150566940944269787182) (lf 14564139161) (lf 14564139161)) (node (lf 118211393151171) (lf 96766418878476) (lf 118211393151171) (lf 118211393151171)) (lf 7584194605) (lf 3424633)) (node (node (lf 88859811084653856798556166) (lf 112162668904506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 1359910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007219) (lf 13825064965))) (node (node (node (lf 1384581) (lf 14362001436) (lf 1384581) (lf 1384581)) (node (lf 62125695672361) (lf 8855419053356566134862) (lf 62125695672361) (lf 62125695672361)) (lf 12691900403601495359512) (lf 3162383)) (node (node (lf 11879587985) (lf 9372026947921477763116) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 9298239994716249522262) (lf 1531963) (lf 1531963)) (lf 62129454243941) (lf 3260753)) (node (node (lf 18143888187405) (lf 9372080992216517935150) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028805) (lf 82473304375316) (lf 7047028805) (lf 7047028805)) (lf 15906480301) (lf 3441023)) (node (node (lf 7046832169) (lf 119859250413626) (lf 7046832169) (lf 7046832169)) (node (lf 1071970524325265550) (lf 1769560) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980549813) (lf 15301640197))) (node (node (node (lf 11476770955) (lf 1135039055815114780) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (lf 190221619183642) (lf 3244321)) (node (node (lf 83572884127876) (lf 9150422825756193669166) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515697) (lf 9372081016405773746266) (lf 1515697) (lf 1515697)) (lf 132506789404873) (lf 3514795)) (node (node (lf 1297089471455658008) (lf 8855364995867386429492) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 6107537483) (lf 87970996813846) (lf 6107537483) (lf 6107537483)) (lf 17114718439) (lf 1116987274514333740)) (node (node (lf 11745468587) (lf 9371927876426256826426) (lf 11745468587) (lf 11745468587)) (lf 132505178595529) (lf 16577781975) (lf 981902375571374166))))))
set_option maxRecDepth 524288 in
private def p21073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a050c0350141040e01b810281ff00dc07f40bb808a02ea611c0371845029601a80a4820300dc0804105806e04120d9c039036506e601c81b8864f00ec193432580760c92195c03b06550ca601d8328865b00ec1964cfd8a9a33f2686c5531a191906320800c9a73021c29a4d37884e10a40144d358ad61322188c3110691093e0228049049d34ce2ec85070c3134c62a281a7043134be1478ca29a5b0df41f183c69a5717ac2f68ada980f176460384bc972f2dc40ac8b969a5317d422585bd0c39188e2b9856b12a1188631085bb0c45349e1b58371062533962358ce4826304cc098861c9a4b11b42594d238af60e241ed42d58bee144416a861a9a4315ec1fc85a69a3f15ec20285a685af17dc16b810f057134762bd850f07fe1682683c5f71a0d333610982f48e9b33343a64d1b8246313a34fc7010d3e12e414f84dd057e186a68cc5d10a82189a101c277040608b2348c72b0d21345e27e85f31a05345610f853497232d9c59a815d1721344e2bd84010b4d344627e85770b4530c620e847e8db71cac36d46af98621aba687c2711a091c1e14f86a38e0e1cac3514d0d806a00e413581ff04591c1638287410d1d33e62ed803700720a2467c4d0b8af610042d04d0987f21682683c2d3056d341616983049a0715dc26c4d018afa09c42d1470f85a617dc30d46d98e1e1d0436c4cff85a60a3c15b4cfd8bb2141c25e4cfb8e561c1a67cc2d3055533de2b584c68ca71ce4329805499c3338402a4cf5888605c2337c7470cdd3396236806e827704ec67247338e9e1ccc2dc46698e9219a2679c127189d312e073810a8cb7312c32d4cf188da33be207806e99db011c02482bc99d7175439ac7410e6a16e232fc7470cbd33a6169861c99cf1d2432d4ce581be01ba671c0e100dd338632987390db9337e06b806e99bb04fc0374cdb84f609e40374cd984d615f412846b7852e0a5464346398d6e1b0437945f98bf215fc31c46e58e821b9266bc13f03e23356071806e984f052c6134cd38d821ada388c72b0e2133462c982570499333e20e847c8d9f1b3c666c74f0df1332e3a586d58eb61b52664c5eb0ad618da663c20918fd320619984c68dfb1bf46404cc58a9602546074cc387f20f62660c6810cab195402a4cbf8cfe1aa639c86a88d5b1bd43564cbd883a10e265dc10f00dd32e62b286e88c9b193431b4cb78aca18da65ac57d0b4d1c6e38d85269967154c1c98ca099130ccc5ea4c618b8a0a5414b8c8909151926324874c8eb30f942cb46eb851e31aa326c7590eba1934324874b0dd6318428e862c9963082429a4c9f81720f6a374c6fd0dd23202617cc9f0dc91ba637486370c9a16b46174caf8eb61ba2640c48108fe14846404cad868a2fa2615c5790c791bf63ac875d0c9a19243a586eb1855192e32586fc9957083c0a88c7e88e7152464c863688df11bc03584729953045c0b64ca782aa2faa652c15517e1328e30181170579113608b8449889a17042244ca18af614d264fc7410ebd32761ca83910051326e2c083450bfe136a621c38918853266629862c992f07a40f184be8e2f193438b85268c5f18bc64ac5270e961d6c38b46f18c961bc2649cc8f0c4e32463a5864d0dd21d646044c8f870215c42d685af0c6e323620a847c99171d3c3754c89872e00a2643c38f071600a220ac4150dd5321626f84c8990731943af4c818b6618da63fc28f05cd31f62f686368da31cac3684c7b8a7e0f941be8095075131e62c98c778e9a1d3c3924c7597da1c8a621c55f188531ce2ee8555097d31c605c8c6f84120942636c18d060931ae30181170571314e629875898d30ae4633c5c5089d31963a0870e8e331c642934c6386661332630c47d0b5e18aa118c51f0a4a165c11883c698bf14ec3134c5d884a180c08b844e98b70f842c84c5788fa0ea462b86e898b31d6462bc75b0d9931563748c538eb61d2a34ac72b0d2931462fb82d30c3d313e16480550d5619563908654989b01242688247039906de01c81e3032a06da04fc035044a027a625c7490cf903ce062817a81e303cc07885c698930a2415c4be98c022fa2623c037026e01ba26ac4d50a6906d60ca81b4988b012c1888389068d310e1018534988316041c4853481fb03bc07e4c3f83ba0b1261ec0ef026e03f261dc1ff0abe30e61c68534986f012c1b6806e986b2ec42c78baa986700d404f46858e921a12363c7470d8d30c63268c2f8e9618ba616c6af0d6a1934325874b0de230ae23f84810b5e14743174c298b0e18e2613c2e10b6e120a16dc2db05ba01ba612c37700dd308e07681029843018c2384c1f8b120f7a60ec14f02a600a260dc42517e6122c1cb834898331d6c3574c17830a043c0b84c1582ce0af2609cc0509451056324875c8823104403384149823045c0b94c0f87c60df41d44beb97d6122a358c6b10d6a1924325875d0de218dc290848097ff152c5ff4bfd8baa15145fe4c0d822e112a605c6030b8d30262b883810c6e16cc23e4c0786e21862602cbed0ded300e2e986298a9218a2600c74f0d612ffe04a821c97fb069c25d4bfb87c6128a5fcc3730a2d2fde37486eb0c9a19243a5875d17eb189c28d863697e70e4c5f8c42509151c663a7871897df151c3144bed8eb61d625f5c42b085a00a25f4c5830396136a5f3c311069d2f961be83330789) (ReplayFast.packedGroup 6 0x14cc106820f17d538ae16d806f0a221882714c5f7057135be2f6841d1add16ae66d85a98b5614a42d44e278aa210242d04e258c4e35366a686089aab159c2718d548dff1bfc3a54e238ea61bd42c84c6189160e646304447868a17fc2234e2186fa0f1270fcca502aa14cc1734e1d89d218226b2c53b1ac9386e14782d318d538661c983d49c2f37ec25c4e158512180c15c442f8c161b8439340f781ee10ba709c3e10b41384627a85770b4133d667a83d69c1f061c23284b28b73069c2dc8cfb0971352e2fd863a8317062c6a54e0d89ee187a705c3331a761d8436d83c49c131d2437887550c591cb6369872c9c0f159429e83e90b21381626e82570b25380e30085c69c030b6431047038e061c926decdbd0ebd37fe27484b91bf6182a6fec4e9096d37ee381873c9bf3172c313472f8d261cba6fbc6f50b2537d629d862c9be717dc1668c489be30b4c6f7c28918d51c6e1a58347188a1c6a6f6c6010522072415b46678d86199a6f5c1c71bd3160c126466d8a5214bc1df43b3877a0ecc29a40f981f20b14356866c9bcf008c00f81571bcb124417a46798c2e0de428a84c50c2e37542a6851487bb1b0c33c43d787ae0f72250c4a117bd378e07184189bc3018c23b4ddf877210626eec8b908aa22ba6edc13d08ed37662c78be29baf137c18e4dd58c2e145a6e9c53b18f137461ac86529b9f0a246df4c678bfa18ea1ddc603022e319c65143af8c02160c0e584d885770ebc1dd8534856b0aec2e182b49b9b0a242e34dcb879a0d326e4c0ef01fd0ac615882ad0b8d371e074815d01f5371623785070831198667386608ce303e4338810a9b870a4c01440ad80e202b26e0c393091531e663c86269b7f17dc15b4dbd8dc2182a6ddc5e908aa10da6dcc60109b536de20e8a969b6b2afc2e789909b6734dc2254db18b8a112a395c3670e5536be370875e887f0cbc21f4dad8a9218b2605c28f181536ae09c810483430a0c0d082a29b53314c31540d981b202926d3c5810392136a338c6690ce11c6e2c0853485431a8415046d587c6331438d86d50d99076e0ed86549b3f172c31546e7851e367c31e43ab86fe0eaa22fc6550dce117a6d2ca8308aa2ada6d1c5f71b0536860e582bc9b3f14c41734d9d833e0c542624d9b834e175425c4d9985a6175c30e4d978bce1cd26cac2910399364e0ff82509b2307fc29a48d78a82152446b42e385c6171a6c7c4150901363664e85349b170fdc1c48d718b0235c22f8c5f10c75362622a860c929b15cc4a64d878ba6189a6c2c5490431360e2ed82d90c3936062e98bf70df91cde2ba87369aff174c3154d7d8b962ada32cc6590e953306660817a9af701b403484789af30d040144d7783f60a041704ce186c6078467083ee9aeb17942e58d6e9ae701fc6194d71868a0f52187c30f064935be5fb847d0a3a14846b6c62718a618da5fac6f90dee19245f68bf49ad72fb423e85210c6d35a626e8d67865e135a6b2cc530c4d358e2c184d6833306640d94d6186160d1a6afc37909ad357626d84d703d214626adc541192535660eb82649aaf322c23e4d558e3e18246a9c6ff0e75301e2858c068647155c19184bc8e671ccc3ae4d518412095269ec5551a79353e2eb874f06f218726a6c6490e7918be1be862e9a97100c2594d498b9a13843054d4783ea145a34cc6990ca1040609b81009a8b069c34f42658ca21a641324d438e622f8a6a0c1e103a634d269fc66f0c8d34f62ee84bc99e30fdc1c483d4990317bc3b08c810ebd09be137826d00dd320638886e519ee10dc627c4dd08a218822c3c5870c79312e62a862a984f0f8c38d4c1b88aa2f7a606c64b09452f961bf847c8c5f07f4317475b83ba313a3a7c5d70c351d261c0847c8e8f09d4139806e8e83194434c82668e7f1154304473983e6145a31fc5850c7d1cde0fc871487af14bc1eb47319796181c5ef472b86160d2a34fc5d50d3d08c62ba82308e531034678472186fe309a38fc5ef19011c760258c1a8e3715b45f247138c063032385c03f1895080e2a98202827707c409d40f9805e03e20d4c03103510c76019831c863700cc18d409b805a026a04bc02d012d02660168098813b00b404e410b807e042a086c03f0219042601f8108815300f405440ad807a02b2055c03d015506fe02081be837b01040de40fb805e03ea19bc043066d0ce60218338866b010c19a468d8e9e1a32381c74f0e0519663ad86588dff1d6c385465d8e421972332c7210cc91b7e39086de8c8b1ce432246c58e721c4a360c7390d8919ce39c86728d4b1b0435246938d821a4a369c6ff0da51c56395871a8deb1cac39446e18e821cfa350c7410d411afe35f87148d971afc37046c38d7e1b2a143c6f5050d1a6637a86988d131bd434446438e92190a35cc7490d8519063a386408d3b1d1c35c46878e8e1a1a2dcc7370b71196639885b88a4f1c7c29346578e3a149a143c69d050d015632c80548ca3195c02a464f8ca20152323c64f00a90036323800c8c8b191400646438c860032642c56319090c4602583109a470fe46914d218aa2348266cc1ff19b131360f28c4c813f036c04f4c718b1231c269dc57118f906d60f181b4987b00dc61e40fd806e03f20e6c04903990d2e025834a869f012c1a7434980960d221a3c04b068d0d36025834c97cf012c5f340a3806a)) (q (ReplayFast.packedGroup 6 0x38d41488ca29e2314941704f0f8b120e4c29a4f0d83960ada785c6430126193a769c3af1da62fa2397c72f0b2d3c26348821a9bff14fc0d384e91bfe12e42da87069e0f14e427485909e0b0f942c847038e061642781c0ed02d93c062f787349def06ec15f82b686e70e2477b432586e60c9261cc55118713bfe04a854b04353bf62a587149df70e0424247598ace1d6277cc4e30b253bde1fb83da9bff14e46ff4ef586fe120a195c389193d036e06d80a4861b0c341954ef38ad2164a778c0550d960fb225fc4bf09860d9c185855706493bbe025834300513bb60f381cc9abf11d471d8d5e9dd714bc2454de9839637a26d0c6011b413ba6023804502e138c673984bd06da38c2773c517097d38c6718851709793b9623a8133027e0ad2771cedd00da0dcc0d984be9dc3179c2b184e30992354c3054bf9897e2fe42624edf817205ba76ec4c51c6206ca76dc5e50bda2a1276cc5510af60e2469183d500f6325c1df4c9f8b12327a76bc20905cd149e1bf85270e2a334c3778720991b31f420e8c8c9dab01f40514ed383ea0db428c4ed184ee3b3e2a985a69d9b072c30083af056e137415f860a9c0b160c1268e0509b13b2e05883d69d93081c0e2819c9d8f21ac511809511713b162a085d109713b0e0e4819c9d8315ec1ed4ebf93ce21a40a58a909d7b07e46984cd18b060ebc0e584dd19a11c4e21287129d7707fc2a985349d732fa41d7836d068d3aa62b4857315753a762a1854511453a162a18539144110be21785929cb707e412c8c031a623966349875699df103467742c789d20b1a6e2c3791b8903e609180f89aab17bc6aa4c5786fe315a705c5e51d09338e2b88e0a8cf307d433c40c3808e338a03bc0c300ed393e0638e589bab07d46ea4d498bce352271cc37108e938461b68ea8863f0e2c18f4dfd8a7237f26e7c2cd1b9d1c7e2b6871e9b9315347084da78c02369a056c0bd015935062f58d4091af14ec46b4d358bd634d2385c11b0e1533de2f58cf699ff17dc67f407b80f6396a09ac1351b91021606a80849ac300f45ad4c9786ce38e22bcc0d11c9d14de1b38d60836b00e40da45098b1202e412a428d851a3a72191c5090645146e0a584808763147428f83b1116615242a58aa11436124417882ed1516261c4f088630502052c17086b50de212021d8c2f3154214ec54e8ebb05e62a8429d8a9d04ee0ec417589e105ee24842be81ff04990ec675c8aa107622a642a28ebc87633ae455082f31d722a842ee83b1154606ec28d85370a3e22cc2a5853f14362a74178849105da261c71a8a8b13c2218c14084bf0296137427a82e115361acc2f5871109910ec675c8aa10a6e0bc475f8a9d05e615e44598e350a96151450d8a990bba131464b84bf076a0ec427a85a70a6a09040cd81cc9d7f14fc75ec2f311653ae629d8a9d1d723aee6158aa29d73150454c853b153a146c75b8a9f0bca172c6d486369d6f141c75ac5d90e1d3ace1bc847899bb07c466e4eb183d606ca757c3770b3e39f60f9851886530c9473e832886c30d8406786469d5b03740524eab8bb212fa69cc0d50176021469c4ea989a60d22753c52b07b53a962a985a49d17036c7454c4d803e313403f4ea38a6214cc1ef4c2583e63092750c08b011214d274fc0e108313a7614580289d37035c2094e998af60e242a8853499c704bc6714de186fa0e8a63bcc770b2d094e0338de08497094c298824a9d2f158c38b4e9589ee0eba744c5f71d113a4e3a98cfb09753a461478e889d1f0b2c6244e8d8b7e0ae2745c07d18653a2616982b89d0f14ec6c34e858b9635b2741c3d70e5639cc622858107b53a061928e73061a0f5273fc3471cc20d2a73ec557097d39be1848e6e9cf70d7c32a4e79831e06f20bec17d0131397e1b5806e80ef01dc72f46c38d860152256c4ad027a11e273bc2990589380e01181cd0526380a73ac373065139ce1858367064939c61b884709cdf0d5419a46778d5a19da055c071017a02aa736c5070a9a168a65fc17b197e0b22735c07b01a20282728c0ef1ca137460218dd08033004400c806e802f003c00b806e81ff03c407f4e6980c6019c23c4e67800a0262732c5f50be60d2a731c40319c939862c084d8987b0a9c61e407f80fe020429a4e3583c638d272fc3c30155397611a80a881f700bc07d4125805e04941b080fa9cb7034461946c986a60c2419a831b0d721b221e9c3d107a614d2121c243049214d272cc2170135395e013834103993956034806b09a6145a729c6510d5a0b12728c13901fd30860338c208cff032c33f4085810a090c05d4c2581c63092335c07701510b1e2718aa481f7195433580fa825b195430382c681db04b407680fe858f1aac1634e4f80f602ea726c6dd07d9392e09f8e4986d611e2723c7150d660b82722c86b1526052c4f44ddf9552137c558417d8cb605f23b5c0b107b51da63b4876b00dd04de09b81048d3303746ef467f8ca619fa131c69904c5390e1c084809c83038c20b45858b0a18f271fc6510d5a30fa71ec5290a5a094271dc36b08e938e618583289c6f0e4c1ed467f8cfe060a71ac195036538ce06d8c329b7710746dd4e31898a07bc25e4dfd8b9a37f2717c0db01c60efa18fc551080e0c7c1df4e2d8b3a166c29a4c61808e01140b9420f82aa31840aa820f05cd31862e28c60841f) (q (ReplayFast.packedGroup 6 0x2a9c54c8a470afe0b1c7f14c298bc22a9449190230a76152455388b518560bac55682f713c513263a886e10ea61c442f385c90b7e16ec2648ef70c152a962f08aa5155a16ec6144aa58bc2408c28c8aa5205e152417788b4a05f15ac7054c398afa30e228cc2cb1e1907be1b681ef0a3140b61c6848a9e1b16fc2dd8f0c9bbf0b2c2bb85db0b7e16ec0c68c6b060a304413c8cdb19de13fc6ef84b2867f0cfc227502b894e128c09380cd1ca540a61548fd2a04f16fc7b745a58afa09c42d24e258bce14ec2718e24a04b14ec36e86ff0c4d408e2f085df155540862b88636a03b0e0480e4dbd8bca36f47d4501f8ace15a448d4ddf9c76135a163c2c71bbd39b655c8abd09d22aaa699c4631b31304e7d483e91825335e1b5834a980f15342838e6d1a66301c2d08cd70c3540762b88c8ca0371594646501987263f9262bc54b012a315a80bc46f17bd40561f3853b09461d34313501385a617dc30e501184ae31b2787c1ad056d304608782d105710eee2f28636827713746cd40df840e3c3a044c1170c06162405c8c1102e2037c1dd81c5038240446d9844d0896022419d85c504a204ec15c5011827a01bc1b58f8b86ea0f5a1ddc3bb1946142419f820b1b85037e05c858901c2037c7c544298852055a807c01f0046055a806c0b90726307419f8c1e87b302e41ec500b80e202a2112c2251d15402630a84410b8d401e1bf854b012a0ea41ad83aa9aaf0dfc6ab46b78aa23b5c35b8cb09f73300c0d38fb90ea105f60be8590a00b10743a450038d6a1bc40a5837f090140060a58e429fff0dfc38a4f738a8a3dca78ac5571e293b062008ec0899b17ac2664f4b8aa23d2a761c2911d85366e2a28d9a9bab0de46ea4d998bee36627fecc3700de01141eb4ffb80ca1462383c5451b36069c3834ff98aa2168a6fdc54509c2366c6fd8d489fef24e44a8833312313fd67a880d502e13fce39a86ec9fe30fe41ea4fef812a2d327f6ccc511913fae2bb85a500fe09dc719443b808600fc21d4fe98aaa3d1a367c6cf09453f9e27a84c09fcb02e460f4fe38ace0f9c2c8467199a60b8218ac31509ba34f2073c0e70ce11d6629e87589e0f159c1f38f069f9717fc7e54ea59516115453d432789ba0f84752430b86160c9a7f0c3e70b2d3f7e2b285909fbb03146604efd8ae23bf279bc583187538861f18e209b1b15ec6c6494b84b2252a1d3c5911e6e0e9a797c5471e5d36766ce8bfe9c3b173470e4fdb819633027ecc5cd0a8612e26c9c0b904d216246c94fd788aa128a7eac18d1dbd3f4e1388c6c84d707fc2be826b04993f0e2048fc29fa30f945274fcf89c61c7a689c54f1a253f360a58ef49f970d142274d098af615446844fc987ce128a7e3c54f1a013f062b98fc09f8b17fc2c184d89f87154465a4fc18ae22462707ce0f0966118466d4fbf83f2096477f455d8b1215727dec3e10791314e6298d189f77154c2d14fb98d420a7a7dbceef09b53ed6031827c9f67196468c4d69867e0c4a150c2a10ea1060626e8d0082ff0df42c88d69078901460bf805103013ec66298d3a9f5f10947d7848a9e7f081c79f4faf871a12727d6c1fd1f013eae0fd8efd86fa3bf27d4c5e5196d3c4e2ee84c51e263b727d3cc311f4b105463e4fa38aca31f27d0c2771a413e7e75081569f3b1ccc31b4ed987f23b627cdc1fb0a7e1c527ccc53904b2366c382c7051a613d063008f409f2f0a041514f9584ae0afc18246a3834e366c35182a29f270f8465ac27119693e4612c859287db1b7c1f64f8f8e6a1bb423e4f8d817216247c5cc9f0a6609422dcc5e509d216e27c4c1b505693e1e053825493530a044d44f8585120b2c15b4f83841609527c0c57506fa1c5a7bfcd0109ba1322796c3811e593df605c81709ef715cc7054f79838a0ada190c32106253dde2af826904593dd62708d349ee713846cd44cd8ad613327b8c2891edf0b2c6354f6d8896392c2274f6b8d0e0d827b4c2811ecf07f417041ad8bc206b41554f6583ee33427b1c2810cb2361a6f4c1ff04d237a2773c5390e293b8e0d98ee31dcd3d860f2827c9b870a446e140db9d5a036c2d342a5854a171a188c36f07a906c6227836b062106b60d881ad03993d7e05c824a9ebb055476b4f5b8af60fe42d24f5982aa331a7abc0b91a453d563008d029ea715f461d4f4d82e202e47a64d5389c235246a98d349ea305c40b68f4f810602ea658c57d19613aee2be8eba9e9b112c2248427069139d60108e749e970fe47a4c389077d36460dd86dc8abb15746c845fb8bf630a237dc6f50df53d1e01d8039098906560ca822c9e1307e478487529e8b180415b4f4389ea0eba3abc4dd0b491a9635287569e83160426b4f3f838e381279ec1b505553cee1b186529e73055463f4f3789ba0c5425e432b87ee0caa79ac5f309ad3cce2df85c30c3d3cc62ab8eaa9e5f0df438a462f8a8e15d43174f2d8aea1c52795c4dd075d3ca6024804b09b53be62b18ef89e4f0dfc1d44f258282331a373c1550dcd3c8e0ca81cc8dbb158c27185e7099105f629083a880e701cc062815b02f91b0636e86c106393c8627185e70c153c7e2ab84c081e303c40814ec985223b226f0c3e51bc13c761c98c9e9e37178419140e5815e039278cc5e7098d05ae08b816a997705bc0b680af19753c5e21285c69e2b009c1908edc9e27) (ReplayFast.packedGroup 6 0x6460eb8215032206a21d4c19704210d1e19582c709d2000c55d82c7065613840018ab509da0d1c22d82c708ba150426e80030b920ea45288d0b0802154c43785a9117a025412b82710c4e3c2449643a980061fe42dd857709ba3ca42df83a90b42168c206892487530d1c22d837d00060b1c22e854109ba17242a988bd10de025431387530da21cdc1d48fcb125913b61a38730882716842d180e308250d1e163832b09d2000c55d82c7065613840018ab509da0d1c0018a970b7613742bb84d7065e0b1c22e8003065616fc5518d190ea21b946dd85db9ede2a22276c4dd0bb6389c27645e180ce311471745db858e0cac270800315690d1e163832b09c2000c55a85bb09ba0d1c26b857709d90d1e1a384ed8656000c16384e915750d1e2f08c97071a13742a884ed0b761374681838d0aa213540cd8409080e0d1c2ed86ab00ba11e438946ab8686012c523434789ba16ec681838d0aa213541fc8407068e00841c6804b002a066c65382ef075e0842276cfeb077d117600185df1581116e00185f9144d111e12c8dd287df0ebc3e3435d8e2631741b5871c8637316c64f42c58b7a111c2008d70830713a47824053875e219a027c57b07a9000e0c18003091a0cac1ae85e5058e172468c8bf70e962fb47d486370ae215cc0278a9105d23afc37e404f940a3f0c486400386560d742f282c7000615c46ae400386560d741638c5306ba0b1c68c832b0bca0d743a58bed0c6e15cc29187550c961d4437087530d2233ec0c1839b058e177c14c85c9009e000c54e892118522912001c0031b11013e19585e50c6e15cc66485bf1ede3a12026c21d018e0862001c00b0006014c026804f08ba40aa005c4ed03b23b12001c541058a1a9c35586ad0d0a1ae436f83ef0c123b1425b845b00620c6c001800b0ca206a427584a90196031410d44eb819e032410d43ef89d6181c25184a7019a0fba523c38d183a2fc21f8c5c90b7e3b321aec5df06ba293c1f88a9507020cac2f290210eba322c2ef82e913d6146c43643f186ba060c19585e5058e177c2e485bf0b76123455083f10ebe3dbc74786e50dc22a1c6d7810708aa2acc5238609087a2ae426e8d6686bb060c19585db0bbe16fc1ae848d15423dbc543842388de306a1aec5df0fe21fd40c1839b06560b1c2f085db0b922a546b58e6d15723ea429c8565148e36f43b0875d025633ec37a8c8b1bfa12e42c8859306ba0764067864f0d720c6c211838508f935ae5028182924b304466d4789995e35aa0c1c1830e6240a474e87890f0e36bc6ef89249d3b0cac16385df0ae60ba41778e9d1c160bdc4f54e859502146448e47318bbe12721f8c32b0bca332431b85710ae6292428c890c8307177c0c1849c85530dfc64642879fa228920c1c18d093e0cac2f282c70b923a142a08baf050e0aa422884ab17b6033468c87510e961b845f6860d0c6e049c2b881830d021b7c30484eb07e10aa6163832b031a3a142f285e10bb617242598d190ea21b8475782a90e613abe3058be3057e3abc18242879f52159427482869d0b063419582c70bc2176c2ef8e85157239b47d48565050f291c3b084510dea316c259400d850e0032713c5771c4d36be6648daf0ebd38fe2b8857311ed36be3708c6506560b1c2df85bb1eea3bdc6a44d678aee359a629cc531f5135e60678e3e962b15942b98926948f17947d48daf1c3925561d78938928f052c37e432b928e2c5424f832b0bbe3bac4aa8c291af125565238b1512aa0b1c68c874b17da332469d82f70bb6404448b4eeba04e25541638a47162a0bdc68c874b17da176c49b8cc91dd5404628c8a6c9dd7176c28c8ad8985302e46144d79948e176c8114d5b8bda21ca581c5bf0b760ada4a3c5db2062251c55f4a059f4240da4a3c5db1af240441778d5b140a251c28c8cc9160528162ed901105de356c17482f71409356e1958d5b206e176c1958fc3122e0bdc77550378bc23b626adc48d1ab60cac2ed8fc3127e0bdc17489fa9ab70b1c6ad8954a023176c54f82c712aa15042ed85c905520ba417789e911723b1c0fd86270ea61a44808821a9f970f8413885a89af31d743248d7912a935c61a28fcb1ae2369c08a8c9ca06b095c128503383fa3cb2818cc2b065540be28a85a89e1b16f42dd844e9d830e4c6e081671d8230a6691849c8fdf3e8476c432b8bb6291c55b832b15261fb43f785df157a0b1c2df85bb041e27a417b89291a3230a47b78f850ea62ac476d81bb0e223212769c2f7126d3576629863686570cac2ef847b092d25562ef85db15790cae4aa832b162b176c17489e8888f16042f085db0b7a16ec223834508c235724aaca470bb615ac2b28573162a14644aa432b9da6291c2ed8f0d0656288a811c2f712510cae17b832b12513c362ed85bf06fe32347b78a849da7291c16385db0bbe3b4a775c2e913ad3b4e55e8d5b149935e668c82c6985317842ed8ed31e192a962c081c907b60f5405a8d78948f176c4918abe858f176c2f082c71551248e2dd863a858f178416382e913c518fe775863c858f1784552892303fa30a481185c90b760b1c50e86270e960bdc556863f1f02291a163c5e120462a944918c290b920b1c54681fd0c4e1d4c17b8aad1e5a161452342c78bc22a944918c292046176c2e485bb0c4e1d4c37a82f7155a30ac246863f0c7a)))) (q (q (ReplayFast.packedGroup 6 0xa3c3018c110dd634bc0f380130c06045c228844b05fe0c04213877f0f0711240b88c37016238423bfc6eb1a5e079c14780130c0633b470f85a919de125a3bdc2c7051e34bc37581e700260afc3018ced022e1dec60882ff060217ac25f477b858e0a3c69786eb03ce386c00981bb0c0633b408b87430e2234d433c84dd027e1c5c17f85a88e2f0dd467784788dd30dd466f42c7851e34bc37581e70bf60b9470d8013057e180c6768e1f022e0b1c3748b1915e60bac60882ff0602179446d84bf0e762fb48108a6f01123a644a88623146e07e41bf854b0e2d1ba6163828f1a5e1bac0f385fb05ca386c00982bf0c0633b470f811718220bfc180862b0ea21d2c3708caf17da1ba45788c0914da3a6424d46e98bca12fe0b8860d0c16114426e84490b52035c1b4806e858f045c3018e8f155e1ba43758d2f051e386c00982bf0376180c6768e1f022e0bac1808e35058e12fc5594217976e2f1410b8b4e897f179462f87510dc21834305845109ba112c22485bd097d0b1e2b281171632236462f87530ef61a540448171129e029c0fc82c68dd31bac69781e7051e17ec0a08e1b057e387c37485e50efe26b458b8d8115dd1ba655b8b1915e20bac2b288d70dd11dfe7d48dbd0eba13a43248c5f16151dee55b8b1914da2bc429d8c928eeb332464184cc8cf3133419784488bf73b5c10681cc806f14a47534013851e387c3ec876f0dd60bfc33c8117051e004c6d0806118e20bb402d80350076387c3018037093619b420b84ab095e3d3201bc679022e0a3c0098c71006e0bb410485fb124634bc70f8c6f02c61dec17487750f461e9c3cb879f0a7e324a33cc117051e004c6d0801500c231c41a482ed124600e401d8e1f0dd6180c2be8c6f02c63d3422785bd0cf23fe424d403785d600da3bdc0350072126c2af822d048a05c201bc2ed022e0a3c0098da10bf6248c0a0801500c21bac15f8d2f03760b4c17f830118e20d2440c80370f9a1e0c3bd877e8f9b1f340d38814806f00dc01a803916d22ce40af8b9e902b205440b85e51b01206601c803b00c220646a38f0d098520662a68f0d1e8d1f3640d8823104e1f342f38dfb0b9e300c2b688191dc21d4c41087110a9a3dfa502c2eb0ef1004e1768012924b0d7c69f4013802634bc37581e7039a016c1478e1f022e0c0424b849b1b163d42491c6eb0efb045c180816c8ef71dec6a9877c85430a8431348df984e1b6438f47c7883a35d23a2c5470b96138c7118bee8e7f143c288806e8e6316ec2de85de8e5f172c712471d97b62f541e18b5a8dfb016402b84708dbf15ec02580450712330a364c37d19c51abe60687448d5b15c41dd46ab87023232352c36b06ea0f5222dcc9f08b63f92342c4fd1e691a0e6bf86a50545195e17588de8bbf011c025844e886b10d45c545db8096397a2ccc1bb1f0d14663af86a10ec21a4467d854503f60a042ea81a71b36086414f804d054612ec1af81df1a3513b608384db83760ad2265c5c10b8a304225bc41d1df5117629e856904b21cbc77f445b86d20d2a21bc25704950c5e2f7831687f70e5405a83de87d7150464a8d18875b1abc17043a5875a14741d243dd99f6366a1cec54903f61ad43aa814b0c4e16c417043478a860df432b429582823d9a106c295041a0b9a195c07f013d0c66377847c862f15b463142c784b208fa162c397062507be2a38d86832705b404181708323000c01c8037055505f61fd876a829306d426d81ef09b103ae144800305963a3c7c280ed05de3c3c79e400d886e32f419b83dd0211002e1c48ff08007248c001800b144e0b1c2ef8ac10a82003468c875305d227b4075892d02922a8c502848d14a240cc54b414980060b1c2ef8ac106560d1c68c87510dc217242df81a90bb503ae00182c70bbe2b042a083470b920cac0058a27001a34643a98cfb096e1d4437087110b763f0c28c8aa31f0a2ad40d481bb0bce1324265856d0d91003600182c70bbe2b042a083471a321d4c37a8711157603ac496800d032103ae001832b0b7614647c28d91156900367548f908017000c2ef8ac10b92002c162873c8017000c43783190e963064657817d125a0cac1a385c9204e2a242f4860b057e002c16385df158215042de85bb001a27b47d681fd0e42294454b8ec11891003600185df158221bc1638541068e172418c875319f612dc18b832b1fb21d2c6579027151217a43fd87f705320b7c1ce8a971b6e3ecc77a819301d60524006439d80061ff43fc820e82fb05f4814800a8633000c2ef8ac10b922fba0d4c5e90e7d05f62ef839b0939002e16380030bbe2b042a083470656172455d800b15462fbc1f4875319f61b4437a8fd90b3205f410b819185de22f2005c0030bbe2b0455d82c70a820d1c68c87530da21bd400583eb0b32031c0be400b858e000c2ef8ac10a820d1c2e4832b157634643a98cfb096e0c643fd87510dc21bd40c18a510322158c55a81a9151217a4305800b0fee116c32886ad058e0cac00185df158234643a98cfb0ea21b841a385c90bd2182c005845b1ced064600182c70656177c56085410dea060c52883470b9233ec25b83191fb21c443fd87f70532164c2c880cf03ae0e7438a81910d061a14363864f08b62a2473781a91e322ad222dc5e908b218220c1c56703050b163248bee8353000c3fe87f90589) (ReplayFast.packedGroup 6 0x145e1a184c88a2b04a4093860c89ff1cac7a542ab80060aaa264c00f1b86328a260c02d017a191a25fc06700ca145a241c4c70db20f121f5c2b51b2a0ae21cfc0b90b123542195c5e50bd62bc2194c5cb15250a8e2e585d313190a7e017802d164504e609c877a82ff159c37a86db07ca05fa10cc37d0ace0f12086c677021906e629f81f904b2086207dcaad034e17542a2828103f603ec6cd86a30e021c2460c869305c208740ae886e81f706e4556854515821fec6c3804d83f60a040d385d50a8a1d4c3a8874b19f61a443508c1917fa0864026821d053e0a8c170835f03ba057409180fa837313740fd8281155a069c2ea829904260e7c19484bf0a9e15dc2d1825704f234c40dc868f0d161a8460c832b05460b84437815d16710e7e26e85d70e1d076e010802502ad064601881da816f082c05b808c812f0fa41f289d480c30824126405f801e01bc66e81f30c3501762a88577080e13fc2d0405b8d221d4c316400f98ce003a01dc2591d7900e620e8482801f003c3fc40358a9e169a009c57b08023862007c013001e1fca009c2ed002500462448156801f003c3c3801305d200d402e80110aca017c12c8dd309ba016c01c803b1e3d017e502801280bb17242e880970fc1016e3cc8e5b0fc100d60088013006a1ee417482eb0f321de43b78c031cb23efa01ac00f0f0d004e007878705ee1eb2008c7e7001e00e401d80350322004467e854d098214543cc87ed0f0e1de426284dd0fca300c2b984c88023003c3c380350ef206443f081f90ae6004c02e805b00be018468c83eb0ea633ec0088095073e2ff43b440119a321d4c348801303f2151c008821c840717b46b6401380261f9c3bc8035801e00d401c878705ee080c3d645438aee1a12009c191001e1a1c3c785430ae60bdc3a587b117da004c63e88028d0f003c01a803b0f32300c3a58bed0f0e1ee417b8f4b0f5a1f040098d3b0fa5150e007878f05ee300c3d882e90f3d145601c803b1fcd13866b28cb684a30b4c310413b80060b6430d4097807200ec2ab84c4805715942c9400f8056003c67c87a70f321fcc04b877918061d4c3a58cfb17da33243f28e95075e04ec3f0409780561fcc0078cf90f32174c3d381ff1a1a1f9c2b2853b0c4e35b43a985eb0dea33443f2402b812e09440078cf90f32069c01587b9006a00e4270876e80570bcc3bc82510a2a1f4c00987ad001e33e43cc87670c0a1e9c015851919921f946cc81170f451456007849300ba018421884711b31138604a8b3884a31e5c3f0400f89c21e9c00787530e9633ec5f68cc904a21f92270c7a7001e1d2c5f68cc9001e1d2c5f685150fc23d0c3f2400f801e13842a48df90fd914563d387ed1f521f9a270c7ed001e1e9c3bc8d0d0fce00562b2853b1c15003e00a800f012f0bcc3bc4015801e005401a80390f7a1e040ff8f76801f1fcc3cb80150fc2025c007876e812f0bc4008c1a70f31003e17687ad0f720bb4008800f007212443ec815702962e4a00ac7f300c2017c3f687970fc2150c2e687a70bca1d9c117802b002a1d843af8cfb0e221bd4370809704a21f9428a856b09c235047ba8fc70c123f6473c87e702561a1c2c983610b2109461d781cb0c0237a426e8f850ef2366c3cc40158f4e00547d48cc90d5a1f9c3f287c104e232b412840978b9a1e9c2f2860b1a92137404b482197f6206e60286ac903308240e58508902f15c46b648158a9a13123bfc0b90efd025e1d787e480e301c405e80972015094605c858904a2092c29981cb08b51f3671e8cb48f4f161c3fc47a3875e072c30b82b48e0b1c146cd47978bba3fa20c8c289059606423c1c049008a14cc29782548eff162475182548efb03547b0436783d20db4269851286170d9c1854297829a0a5c76b477b9b56000c07f47178b7e0ada375c49d205a125a32dc13d0cf119561ac865481f703a407d409d8cb60272330c5d50d45039e08d80e6812f198404b467986ea11c22fdc53b0a822c3a150c1590541179e2a085d11d263462266c1e90399079e13881e6898709c418244bf956a138455f40f9853a03e2226c5630ace29c214fc281053d112e0fc8f9886532aec55f84e915590b1e28b8dd506ee12ca0f3c57d18dd075e65586eb0efa075c0a680131a5e0724301828f19da34dc60581171dde3c320ebc2ed06520b1c0eb86eb1a5e079c1478013057e06ec3018ced022e0bac7b88c1105fe0c042258c67117a264455a8c030bce3b843a88abb0dc212fa225cc67058e075c5604329858e075c70d8c67157d0b1e70d81170c060b1c19485d31d1e2632194c603022e2af4163c5cf0b963a3c4c741d79a5e1bac15f81bb022e0b1c0eb83291dc2112c3158ab8889717ac3a987510e221b8430684510cf10ca670d81d7156e0b1c1478d2f0dd6079c2fd81510026180c6768e1f022e0bac7b88c1106020ca40b880b100de0cec2268461092d0ca671a8abd0bd606ec08b86030a76317c3a98711099a34d4642832f09ba113c2de84271a6e07147a880670652130c5768c9314d1075e163877b0efe1bac69781e7051e17ec61e8e1b002606ec3018ced022e0bac7b88c1105fe0c0471a81d70e2e16a426e8d350e1a19243158abc83af10c45bc8bc308962ed45c48bad005e046c38581d7019616f4213803f0cea1e0c32a8be106a20d7c1948bce8eff)) (q (ReplayFast.packedGroup 6 0x36641bc85f705020b4c19682f105e61bec24984910ab611c40348057027a04cc31c8a8d10463c546088d050f820fac15a8c4d048a091c1c7820b1d42023237dc1fb0a7e175c38784dd1b320de422885f705020b4c19680c30c721bec50e8a19104614342478c2108e2286c20c813307d61dbc78e8a128df70a040fd86390a7e175c38784dd1b320de422882d30d262e2417b86fb1516247c384c46d04de31b237dc48f1b3211442eb870f09ba14fc34983790bee0b4c196847100d204f40998a9910460c141f582b5048a305a349c5650df51a16169832d05e2030c17985d7179e21a4541898b116e36642fb870f050207ec1bc84dd0d0a2a9c411850d155e18e45488491091e28842ea8a9d08e2237c0998be114951a160fd82810a8a069c34286611b36306438482e10d26057410e4be19e3a0faa5e7c2ed0186279a5e1c5650cd12ed617086b50de211fa5cfc0fb15460fa41d2463982960b8431c8c30803315944ee89cf00321aac4ef4019939e123c24880190d9226fa37dc3e90df511760fc83e908b91f9676587e49727035403743678326055a164c28105910cb617880c305e6175c1968367065a34cc24a40d381a603541824b89808e012415a4b8798c205cc0b680d300dd2c8e17b892689a31b4463d432d8ab60bb417985d71b320b4c387811718d6119c23482b505260a4402481e90efa0cb403781cb09a213dc0c485351a0a084473a8e2e961f01240f4806e938b09bc182432d80de06242fa81171a0a09bc1f5416984960abc0b443118a361d74664430b86160c4419648db8be61d3a353c6d11916192c46d469f85da03ea201c41d115d0ff620183fd00dd12862508bda812f019c036827c8033025c4e283e71379005e16d8019002e055c63040fb932222f407d89ec8cd3052c7d342c983f618140d386d90d3e366c33085c904be3064384812305c21a4c164821d0d4e19a46e34b0b87ce2f6a578c175094d1a162a28d4486cf3174169870f06ce39cc3424aef98ce289a576c13307d5200e00b801902ad1f8e036806908e10b560fd854b0a4d030e2a787e30bae36642fb82d30e1e0b5406183eb008e2bb2061c37905a632d468780e1018604f415a80490e7d146e6008c8b0296146c23f852510051e8e2bd8e368a270ad43d181e90a250d9e62e811706ce0ad2576c5f705a6353c2eb870f1b321f8c16a8aa51a1e34141f5827b021e017a552c18503121cfa166c0ed1b9e06d416648db86fe14f41f488db090129be207840d05b618842cf83048e9b12a43a6862c859b0a2416682aa948f137c6cd44338bd231943708d97098e10cc3044a05970e0e8459549d596520e845bb49ad833e0aaa22dc45b0a661e040e2850892a335947d1494f850233aa4a6c3fb1a09248e22a81a909c6235a103c1cb040d03e62b58565129903a607480f88d63052c140851b0d623c4246dc4a902b63c9a46cc37f2035235e066860d0c121454670476f8ace0f9c37d45b38a423e3a2d6c5ad0b661dba413cf9b0ddd09562ac8eaa840f16046dc83410172095410582070f8200a40888da0904717cc27b85d90c350f361b483cd1d351f8e2a787e28fd7127c24b47e38be613f468882ff0e9d1f7e2bd854f0b411f5e6088c17016a1f023e8c1930f811dae202876a8a03070c2808f5487f730443c343458c0216047948c9b068a045c0e483fb0f2e113a3dfc11717d2072c2c18da106861f040598f8280b7151c02d8bfe874b025436886911b3a0e9237dc4a30df616423d5c189030a01ba3bbc14b20060b823b6c2591de51a0e2e986828ecb14ec64c8fa28a83174c3b644bb805a00cc4114031806200cc2a084ba87571c7c6418d3a81ff1fac07f85f10fed03fe3f583ab0f561f7c3df87d10a1a142c3bb85d9006600bc3b287d708da18443c787ad01623a0c07f47d78eca1eda07fc0ff16e51f463f583ab1d6a1f7a3dbc5f705a618742df8621031a341460887a709651eae1d587df0fc615ac2f587eb0bb21edc1998d3b0ec21c443d584c68f6f1ddc3e847ab89ba1c3a3bbc4630bea176467445e7837633fa1d5c3ab0fe200c401985e68edb00c40178f968757123c3eb87b705e600b401987770eda152c1d582ed0d9a1eac6578c1903f61c823dbc4930f6d208e1f483a4900716dc17046e98c5a315480244bb8ba212ea007c00f0dd11cfe007873e8bb7003c2ed47f9801e291a3f9c00f20191fb60078aa48fcf003c60345ab801e16aa35bc00f0d6d1f960078ffc8fc3003c6c647d9801e3eda3e9c00f1c1d1f060078dc28f7b003c60e420f801e083a3dcc00f19751ec60078cee8187003c061428d801e0a323d6c00f1cc51e9e0078c248f3f003c7154799801e36ca3cbc00f1a6d09be007826e8e8f003c3a3478f801e3392394c00f0e511e1e0078cda8f03003c64e477d801e321a3bdc00f17d51de60078c368053003c014406f801e01ba16dc00f05b5022600780888edf312c23f4187830e34923b4c42b084a0d3a3b3c00f06ea3352084c11f02111c1e2fa90088b7315142dc41838a72060a382c5d31f7119862a2866084330f9410c46d983f61c120bec38902f90e562e59024816f0e5405b46a3848a1df2213c4271ad11a3e2b2901e8bc7000c2f1468784da070412545b98b9e16e2342c5551e2519de2e78dfe8bab30846e245c98baa1c1a2d1c53d1bc1) (q (ReplayFast.packedGroup 6 0x17d415384690862032c08e839b0b1a1a640028b5116fa057c0bd40058196047401f858d0d320ed4017839b03be02ac0798b2916e60d7c328864f0c8e1a2467386b90cde042c00280070012026c727831d042609645b484df036a06fc5b540f3823a00fc385815f0cea39ec5a240d78832035c0b840ab819604742c6869907360ed4055817b165102ae0ef80cb023a1c2c2eb866f06be19ec0798b4480030a9c5908b2b17020314153858d171a2d2c0ef80010d0203ca000c02d0cca19545c2800108220f341e080ab16a5000632e802d07360ed404c8b83000239ea0bdc17b0cf619f43378ce71cce042a153c2a71b552ed600c8bab9f5e125a3f9c13f06091f663e082b881171fcc5f94011811600423b5c57b0ed51db629f876c8a1b14ec7f1432187160c82005c57b001506be28681ae884f0e44213400d8b6e0032150c5d305410b1e0fa82c6890715b424147458ac61d12383c5ff0fb10ab61568706966301fc5984ba19c22113a5cfc1711dd203d40144b9380863302187c30f1ce6113a5c8c37501c2105a5c7c3711d010a765bd829d1795039e5c080e716d92dde222817096cb045c0b8471b8e36066c73f403383ba00ca14ec29d176d2cc65988c3292932f6c6ec8bc491ab0ad4587870e8e07235412c894889731c0c25c4b638f823d1212ac5ed0c6e30bc21e41af835e09525b0c5390a7e22d25afc3790e712cbe441871c845b0a3417a41ab835608b2115c22b15190f4e5c883d3165e2d8a5a5cb2b02be2d7a593c4ab08212c86090811d16bd0d661af83591799278e090812716e1206e40d8b6113c62e3a40dc81b13c6056c593481b90362d922c7cb511762057c5be422b8b1e057c11540bf817e03145904b3d82be2cfa599cbab1696057c5bb4b318abe088429a4b2f82be2cba116c55f040208b22c7cb3f16a2163c5a5422b96da2df42c78b7681430284115807e854f000c153861a965b1d1c17a441986ea1062592c0d500bd2a9e282806e951b30d45d14a6f848a0ad2523c291033636fa509c6a30569278e0ac815f1659259e100877a87d325841f4896691f301b447c428b85160aaa4a5c06700c611d247cc06908e9236e1138d14813b027407948898e520ad2441c36b0699206e0ae8b328fcf0a24155476f83f6391a3a4c5390b9a385c70e444d8aca113232fc94b1169033e29d8e231d0d00ce0938cbe805f00bc019802d1649033606680ce89831e041ea40cd81960332067c0cd019e031c59940ad8982197c056472980920794037412d83c204b237dc04517251ad635a8bdd06b22f4a35ac36306aa2f5a066c6b5018a033459e46b5966203245d046b38f02307a09dc5f702751ac60f581f1055511de1bc84768d3f14ec2e58c788d27160c7944685846e01c232ac0430ca904b61b2812c8ab31564333c5d9097918b668082711c79175e01f802f0c8e19bc23884310e1517561b58443026611da2e4c13d1ce116be0f08f3a8a6f25944ce82f711d5144e271876c89b3363c1dd440397d23ae429b80271db90f6614086d91f2a17221e9c15b02b22ca21e1c54903f20e042ba87150dde1d4c3a485af0c510e9e2e5845520290e961f3856707020f146658c5e8747151c0fd862d1dfa1d4a1c7c16704de092a19bc46b0e110b160ab82c500510c6618c8da6865b17643f342db94de1034207872905b609e41824319867a072403784d903ea0ada18ac53d0dea1b441d183150b210a9600186011b9906c60d887988367000c152400f808a003a0cbc19703650b2610f822707a501de1e180770cce0cda123c13d08e1087625188d7094d030e40d8fc880af01a47da40198be21a14169832d05e20bb417985d70032258c3cd8991130622242f6853f05ee23a46cc85f70e1e353c26e870908e232dc09e87611a0a1bd412b802a80330bc41798019096a1a7c02b832d05e60bb444c84b505a6030c2eb8d990e1e0de410e847102660bdc2898882843b0cb4179824708060872123c2f30926228c19688af0bda0bb444c8281105e33ac3768fcd043b123c458405785e60bc400c84b50d3e1a14169832d05da015c4ee821d0e022fb47d1421d9b36291c26e88db13c9015e00c868505a617dc29c85d70e9e137416440198d0a0b4c19682ed05e6006441d882f10be2194437853f03f6208c2b2886700ae218c249848f108a218420e8fff06fe0c6202bc32d10be0b4c2eb849f1f461d846cc870f0e220de423884dd0266136c69a40198d0a0b4c19682ed05e6175c02b89dd113227b44f185ed0a7e159441189e50032091c4ef88d9083a26fc249838913c23e8c64687891f4e3204292868b0dee1c8c197838f07c2087426e876d11f216241ec421d8c4231cc228819f094e056c10e438f8946313c2c842478aaa159429f8491091e26fc4f0809507d23e8c3b086d10dea0e9429283a680af1a1419682f30bae3664387845109ba015c45788bd178622c4248848f114622cc29e869280af175c3878d9905021a1419682f105da0bcc0fd80571512091c54b8db702962ed2123c0fb0aaa07ec1bc8dab0922123c51385d5154630842388095173e0fa4052813d0d662c9c599815905c1015e2eb870f1b320b4c19682f300ae29fc4118a810bd6023453d8491091e285c2ea8a7d184202541f480a5169502360fd828102960b8435a86f10d61015e0fd85d70e1e) (ReplayFast.packedGroup 6 0x6419080ad0266018c0f983df1efa09f4113821f07d6310424e43df815a05b42028170877b134c72b8cd6864302fc079c37908e102fe05683bd05a617dc05f867901e60b4c1ef40f3877a02b416985f7017e03cc2c5835c817f3ba403480be81e717dc16983bd015a0c840ed80f30b1730843f181670bb60f5a190c3bd05a63c7461087e306410ef616983df0a5602b47748019077a09dc09d82f5041e125a1dec019077a125a202c0830b910ef629580ad1dd20064107814f02a6172460b83bd02762cb417a836b06e2089c13482c5004e37b42c584890809172606a816714de02ea295c2d30a5516ee09984708a5702b418240f39dd203ca05fc1331efa02fa190c5db07ae3d040b38320817f04cc3eb83eb06823d02056c46f05a602fa01ec03d015914263168b0f1ebd02fe32d80be89bf08dc11e8bb8898b070c73044ad8af605ec23486a50b5502fe05f846e88d314ac29785a0817f02fc0c4813d095a058c0b08469027a16a431682790bb6150c19044ad817e062409e8c610e7e0c0c2d440bf895a02fc1bc8246895b17c423740bf88de006405f817b095a083c22882eb05d20c0c4a48b0715a22ba458288d3134e17b460187510dca32f4083835c895b02fc1818f8d129206460c88b068943170c30d43df8032128205fc0bf095a05840b18303098a0d7418184ad02c6131412386fd0b920dac24b8161077a053c0a983df058913166ed836b0e3a252453244ad817e11bc250c6eb077b16f42e0861a81430ef405080a4877b0ef459844698c260de446a40bf803211ba05ec0bf017a2d52233c2771f75110e1b68e55161d07b60f682b4882f293422a8a40879f0f3c50b406b80d6018c20b444193d211544ee4419930611544c6440789422eba202cea10a6a291c01443df852238a21eec23303a2098a1e7c4551445028e1c9896701450e2e2f48ad286bb17dc748435993c222cc0fd83b113c22a844c382bb8ba60a041d640dd81ba3ab46b982ba86a70ffc2028c46832f38d40cb8508813b031404e40d787fe035a19cc5bb1d19019e0338ffa864317dc1f5431d83960ad2184c259125904b6095812c859324a422a891c856317442e98988855b0dbc1b48312854f18dc66485710ae6244a14fc2d1059e01ba12fc5651f4d096e544824388aa2afa116c40b080e01ba0dfcaa3037e27820eac95b05ee2832051c5531941020603d80a31d5a02041ed415d97362d3c0ae8b7a839f28e41f18a74806b15ec01a41c18aee06d481741bf85ee24820dbc57b07bd06d61bc83750b5106ce08b81c1056906ae16783048333282417b89568323280c17b894482f7011402583d682170724014404d83ae352c085804d08d2119c090c2ff023b2e243c3410b809a11a423380011576279c3f4826f164503ce3e882b881cf174c4c340e18bd61ccc66440d7880a01ba069c5511eb5032e3b5852b1a3d031e6478c910c55021e41d805f85ee20d2026c46908ce34141808189022e31ac2df88d4801f185c18240098ea601341ee400580122dc2000c00f0032163400082f3019618cc06386a30486017c24a800509123f141ae405f801e006406380010c66163417980cb0486021c351804507161322002c49500021634007801905e6032c13683791d662d7c73e81330bfe0012023c0451649003e24e80470712000418182ff001e163467a8ee9193e034c24b8ca500be032c1648c5c8197025c02b847880bf119c2fa846900be000c5964047808e1272063c00106062d92023c00105fe0c0c02380d31756059c5378f5080b32dec0af8b4e808f003c023846706e20164000830302de08943368497084a0e3469383bf11b6155c2f18b7702a605541168f16808f0004181804702e1026e29d8cb8808f000417f800f04ae011c22084450266110c3a3826f092e11e47d78d4b0d1e011c0a9815505ea000c30d85c709ba0a341908b610e3a164c39286491bea246453c82f713b100ce29d8c771be9003e007800106ea0c0c01980690b1a378c720838901c605c41e780b911b609f2019c00106ea003c17f80e31111003e000813306ea038c23c81330e52011c22282ff0e2e017a000c00f000204f475980330c26185c1bc816103122352019c001001e04f45da8eb2800b0c3c002400f800234143f98eb2800b1094318863305e60014262400982be2d0a003cb3d16d9001678b81b303310006000894906ea11e409f84ad060900062c684670bea11a400089490d3203845c88e9f06020ed400c861b084e125c00187310ff22fcc107806f0356379a000cbaf000217d4002858d08ce252434c8001178a17d415383b5005e110c234800716a22df45eb8bd10242057c02183531fb6073c12d825f001e01c45ae400781960ed42fa82a7005e0e6c221843106b2077c00480070066010c323864f0d8e1ae404d80ab968a057c5b9409b8612375c19c403396ea057c5a34009888200244f1400783be032c5c984430882181400380098c2a0ac2003c0cb00662f22002c49d055a1d3a000c5f5054e119c2c6843100022a345bf869901ae0ed414f803f166a2d9c5d88ba31752046c38581df018e2492000c9490b1a035c1db83b50cce119c34c85f5054e11a42188001000a047401f8b6d167e2f1c5e0870b018a057c1af867501ce06442eb8299176607540db8bba800b0edc1da866708ce))))) (q (q (q (ReplayFast.packedGroup 6 0x60e633833115120cc4543833103062a0c540834d1be916462718a84869b1d2c5f68cc886630d341988ac087bf40141d8c6f10eaa367a198c0ad03060d3455d89ed09a20cc41d883df0a761ba432a8afc87bf14ec3748af48763134455a8331076211341ef8752889b317c2e58abe87bf1b443888fcf05de238c63d848d14790ec629d8db50c4e1d4c3888fcf157d0cc629d844d14e21f3c3e58a770bde172c271869f0c4e1d4c3a887110dea1b8421986dd098e16441988f20869b060c1a683b114e615c450480ad07be2bdc20acfa5096d0f7e5398b170666186a1d8c34d030602b426883df13b227941d88a0c87bf02b40c1834d09a211341ef866d082a34ec1d5875d09c6322c25b8afa882b2bcc58c84b7082a3ea2336c66914c50f7e0568183069a13445278ab3066634ec1d5876109c61b6c10c848d14750d361a683df156e292c333cd3b0ccb1d743248d9e87bf0f7c2f6838f1499186e0c682ad17a90d360c184d101590ab6441834f17ce0d343b482ad096513462fb818d05a6341477487b708da11ac38480eb1659060e056818309a2186c5708ae713ee296c566853b0ace0e041398ae51b3e1d4c37a90330e2a3d9449d461b950e186c56380c714a9186e29d861b13de324c4e8461b85ee186c0e586011f0a188230dc53b121e324c49744d19512134456f89f514b21234516853d07ca0bdc4aa893909ba37a47ef861b118d134654189dd04e60bdc29d8a85123a29042e58de90c4e22bc246875309a2285a0c1c183015915e62d885d089071d4420e87348807107428784b687e30bdc4a0432985ee24620c1c1831582060c4f58183149e34ec3ae8c8b096e2a5455c8d3b0ec2180417b848d1256120c512418384e6060c1948abb14a214ec3748a97031a3ba43008e8f1f0a0a9407681c9039610ac3de857902dd0ca61f889e70806273c69d875d19161924802832918bd100e1ef860105123a3c7c282cb01da072c17782ab091a23dc44b819f137a07e402d43f187e235f452585ed0ae235b42a482ef116d0fc629d856505ee382c0c88928830709cc33289ed04e619945288abb0a761ba454b89910546317c3a58c190ea21b843a986f50a760a040c18567031a2afc2f486671bd233441f8852d0805199e4968f67028205b40b780ed0af315e41e9418398be1d4c37a8abf155a060c2468a268ccb199415189cf1b5234ea332c665156e292c2b88e0b0a9222dc6f48b228ccb17b415184e08cbb26047b4891a8cb710746b78d750ba625aa310cde905e909d6596830484e717cc0c682d31a0a2e2441182cd05ea09d4139878f0c3a18842df8503056e304439442cd9be60bbc16646559f9e1bfc6fc46519e961cac005464d829611fc28e84808c73138c292c2590d3d11fe313874b195e052c240847f0a4a16dc1d6441f883e1cd2319c3950c5f08cc77c40ad98ce02b22e1c5c30c3902b643180ad1545186e3968c7a8c3308242be8271049e1ada073c5730c9902b605682e901cd185e2b982a881cf02b417680e6887f041c21f4615841230e215eceed057917fe2748d9a8beb0e641cb87830051039e53e80ad042e2a840738d6f15150e2e2e98d6e842f0554630820e815b278410b80ad00322a7c551838b14fa2a2c0a5841d0bea2a742a782f1130e0a042e782f71fe624845f28485196a286c1c083f9148917d60a5825f1545120e2c1817f8a7a05fa10bc0ad00322a7c551838b0fba29f410b854f05ee24847e384dd01ae29142488cb507c2286c1e6837d15360ccc2414217815a12440568019153e2a8c53e8a9d0bfe24842fa88b303f6085a308c20708b5085e00c8a9f14362a8c54e85f511663ea43b086d10d2231ec77f8bff148a095c0cf85890102085a2facd931bd229141d88a9a8bc707ec31c45d1829618e42918fa6879b09c465a8be903960f34125450f8502173c7f944b7829612da27bc41d1f990ec627183aa837f17dc169861d0c422e242df850f154a2532056c0ad1541064630081cb1f0902b60568aa281af09c405c8f8d0d0e305c06b40ad815a2a7c2e5838b037e064427b8a9b076215ac6b6452b86661dd227bc5cb0c023d0c0e5869304d6081c223874b17da29f469d8a44888f34643138549116902b60df8191015a0b4c6878b89154a1882198c60903a204ac14083311af106460c88aa2871f172c2704191953a2a840c88015153d0d66053824a864317642f984f70c3106462fb8191015a360a0c8c191153a2a8455180e70aca14ac18ec53b1ad906461698b89032206fc18e83af17d2043c28185050ef206243dc419185a606441d78503071d06462f180ad05a618441ac84dd032224842b48321140e280444e85d1088d0c862fa856916c20c8417b87530e0637da1acc141015a38041ac45e385a602b40a08611032224844f085f503fa0bdc58085d105de178a309ce611e8207241a087bc8c2317cc2ec8e0c8bff0bdc55145f585ee2c222f1c53b05ee26a41d6438f97120c740e5810f071d0f461e88be68baf172c31745c99a9a367a1c5c5e50715162e17f82711f3e03d470182b4815b02b4237452b8bda17ac56743df9f6237d2056c5f1015902fe3f180be800f001c5d143219a322a620f9c17d00dd02fe61084710bb63e2a056c0ad1dd214ac05f861106f2185c0f9832104e213f45768786864302fc30b852b0c22) (ReplayFast.packedGroup 6 0xbac69d875d0c92085c21f444d842e15c4175843f0ea61d2c5f68d3b117e28a40fc8f2e887f35fc6d6888c866f0b4c19b87b6885b1cfc2d4442b8026085c52141c59d9207141118c150495105626e876c834b37d43a9869104b20ef40dc80330126069477840f794f603dc54b8a431a761d743248a9507bf159429d8e871c16268207bcab711962bdc57c8a5f0bd2172c2a48816814b26e42e98b1e802702b400981f501ee124c00c82f30316029444c89bf06d702545a740f783ea16140fa801301ee02b216ac1fb1dfe1a2c6578c190e4103de1ef818d09260b54200854f0af6344c1788ed10966036c6d582790a9e11ec1e980f70c62162a16ac3df082a2aec16a836b1629105620a84930032289c55f8a8909ee17a420e850f05e2264220ac56505ab124c1798669142e0b54457440385ee247a07bc1db01ed062e4a5818a87bf123c54b82f706d6247a0facc6703ea27b40fa8013015a0f7c4ee901d139d0f7e24789de877b14fc12c81f9043507d66338013015a0bc40fa437389d21d220fac48f00320f7c1b983bd03ea063454187d5082907d61b983bd0806262c3cd81f488070dcc1de848f00320a042f682f3085610b40a584b708061bcc45c81fb0ce110b654887db03eb153c7e38fd3196a07d42eb442b831a292c3e184158a9e09c47e981ab0bae32d21dec3bd091e00641efca890073264455f8a97007229421dec48f00320ef417983df0aca29ec4c188af02960e04140853f0edd0f7e2b284930cd22a4c4588a191f52316463d43bd891e29042b283bd0cd225f21dec2810ba2290a1cec5e5159228ac16a88c4862b0f9418a4373891e0dcc496891f00320e721b9c48f05ee29445448a97096e1bcc66983730926289a1b9ca97029629442ba81fd1ece0dcc140854b05e20bcc44a439d85e224344948edb123a100c47443738a4e2a5a194c9070cd2241201cc5e90805004e00989eb0072161401c8329015a0dae0c1839c82fb0dcc678817d04e50ca6009832886632c7c58d84e316390ca656082f712550c660b08e2886270cf42818f40861b1ef43bd430b8be614142624273867a0a7c1944187963a28fc29e8ffe802700e42c28012802b0c3418540138072005400980ac82f710040c684b302f6061c39f84ac840f002c3f78d231b9201ec27f40138802063425984d1023a23e4009800b1a120dac1de8ee480270474200818d096623e40bd857b09362e3c009836b1c763b941898e570695005600a89ed002a279c00a80ad04e6081a13fc5e50bda27ca103c20713ca17ac1c789e8840f02b401c827f0546063429d8c5f0ea61bd4103831913b90c4e30082d10fae132c60b832907220c4a18cc65b13bd081e2c086011dd20e4c18c861309ba3f7c1f083d51c6e0cf419480b1053d060e3008182802b00e4056820706620e741ef839d16460e7400a9022873b063477480b90b120e743438c1707fa38da1a6c56309c61b7426381bb065e1dfa198c0ad0072081c198818d04fe0d3455d43318c02060c19882f712390f7e55d844d0ea61c4437a892d157e14ec55a862f0db90ec63a58281029630647b3439d831a3ba47ea8f7d03b603d422d434d932211343a58c190c02060c140834d1ece24b21a6c14102962a5c18cc16d021e37042158318866309fc3008183031a2c8c1518d6f0bda18040c1856505ee247c1518601030623a41c98c5f0ea21b8430081831dd20cc41a087d70632054c30984dd09a624a430582bf16c50c662c086011dd237040b785c5085a02d4058831900510cc62c08f4107aa13741f080ce865302c405a860106820cf43eb8b63038601ba13fc601031a3ba41448f851d1e30440e481c307fa04443c087ec840f09cc05641838d26081a01cc1831856060c05684d1007108e65f4843f1b4100e601c89eb007202b40c1823904fe257c5738a7915fe12dc08e8b1f0bd2063437787111052100c4dd82cb05de40cc18288e50a96151451f8b1308123c6c6e487871636043c26d831684ff0fc413f82ad85ee24e213fcfc1082a0ca201cc0ad030608e4156803904fe27fc4fb89db07be283a13fc27f13ba38fc3e386ab13ad09fe4f789d30cce27ea01cc34d07622a240a58039200a1bc4616839d066225744718f6705de0a044dc4039883a052c53b85e90b9609fc3148627115a147417780390a1e260213fc91b03fa06340a587530e96120c3488c1904fe197416582ef060a22b412b8ff51b0a03b44d643b1869a08e454b434d869a031c1d882f7121d0ec63e382f7122d0d3611c83b10699186e17b892e87630bdc1d8893e869b0bdc48842ad815a060c08ec18d037e0b4c682846d08d6047211cc4d104722b0411c834d13b227d40c6827300c627941568c88869b06341398063055a0bdc7fb8bd4847313441a68273091a018c4f2823913b9175e16887b08473175c48089db139a283c2b785470b96189c3a987111e5e08e418b45d7939e0ec44f4434d869a13462be818d04e23f4c774818d03560b2c16882f50f623b421d8c6650d590d361a68273123a123417b8a5b145e175c572434d869a09cc496818d091a24342b88063055a0ec42a38e0b12510ec66448908869b09cc24683b105ee289c2eb8abe80c706341a68063021e3d421a6c5770c023ca4280834c87630bdc528434d9abe1ec4259427384e61342198c3b1096d)) (q (ReplayFast.packedGroup 6 0x256c470844b1621024e0c68ee909f613e41fe87e51c7612ca015c02b133626dc47989af11263e8c271810a8057188c69583c10232202c4048ae31272231c56d85cf0a7e07e412c84e3005610bc393872505820b0c63286e10d1a1c6467b8609077a0e141ab833501261b0a08cc92b1f461d8437a8abd117614fc12c8ef9156503e65658af715f6268c4a08af3119e173c271876d01f21c9c2db8432821731d43b641018b9e042a07fc2eb042e2b2c57b8afb1346250446785ed0b9e032201bc03701fb20640a6403782222c7417588e50a7e32ac01b821715fe26ec0c68ee912be15a412c80ff066203f415f830500ae025c08083e107ee165451f87250d1a3efa080c475096503f658e895f13762394198844b16262c7c2e78101060a015c04b809f0e722d045d2815b02be2e5407e8b6e82030cc40fc8b1d0ad22b9c58f85e9059e0b441fe84b308a238e430787430d22061c1de8557011e3d2207cc2590ad214fc2e785e9085e164c393872501f23c0207fc2eb11ca0a3c0c68ee90c02304405d84dd08962c4c27d84f9031601ba07cc68d053606e2064c28f031a3ba4300810b18221d0c05d86f5082902461758217031a3ba419b87b71a0a03fc67f846b03ca1a8c0e687ad07ae009c1a54063815a004c0248111042e024401b8063156e172c2f28d9f0ea21b84085814d019235bc07c899680c702b40098049006e0bac088809100c605f462f87530ea21bd437081010232053407c8999111623ac4ca84e30ed90466175817d18be1d4437087530dea0634774818302a20462080c17d042e2b242f2810b0191018e0568013009204440488037042e018c08080c8829b0634774814c806f0bac1478111042e063477480368223085c20082eb040e126a048c0cb002602b4024818d1dd20a3c17580910306180460880bb09ba044449d8ae115ca23242b485248223004c056804900c62adc2e585e90222367a048c013015a06347748091029b0a5c05c8c710b12116c1368c1707220ff41ed40638092004c056814d00c5032e0568049037a05ec13d80ca837b02b4009821700920634774828f05d600de19b87b705ae341467f80970d461ca425583d7006e3a0c2f0849a834b1e0446d40ff8b0217cc7948313051e0b5c18581f3093503e607c82df0ba635fc6b787530ea21bd437080ff05f224d43c589330f1a24dc34e853b072a1cbc2718f211df2074406782c306c103fe5418d7f0ea61bd429d8a850c662a02064c32b15260e3c5484091815a004c10b81a505d6024447a89b9136226d444a856f0c7102466bf87530dea0244570893b15ca2b74464853b0a2502466bf87530dea1c443a885d3083a02444ae89590f26254c3ca8d970a761b7477c856309c61cbc14181d1037a033c22c8f6a812310746bf87510ea61bd42e983c1156a3c04142828301222aec29d8ef904b222f2048c56f1afe1d4c37a86910e962adc07f882511c614ec0fc82591f7e0ef43b68e970b2e02440648363070a079a0d2caf915fa2bd44a1856309c61a7c12c82eb11a105f62e585d3133105460a6818d1dd20a3c300810b1822179405d893b082a232208cc3c115ca24dc4cc8805100e23142b285d31d0e09646e980330ea613741b186911f7e069408c80ba829b0634774829701720e7c76f81c702a22e7c1a086b280c702b429d804900260bac03185cb0bd2189c088c7510dc2042e0c68ee90b020a3c3008c110176137430582bf056e0ae40e181c909a604441fe84c0817718046558f411cc202ec19e81c3029a04445c340bb8c023d0473083410215018e1e08063017605f20f3c6451c9905f64ae838b11e102ee16f80bb02030a8c6b740bb8ad214ec4dc80a511c63a1c0fc825900661d4c17d8dd30d221af41b18fbf09d60fb2031c217031a3ba42c0893f13423a1c3a9869105d623347df817d146501266338013015a018c05d810103ce012410a8b1c80932b9c53c8049163e17a41c0841d198e050424286ef0dda1c443728fcf03de2c6a0f3c063020202b40f3821588f63f0c24d41e781762a1c03180bb0026079c08041ef851e08e20f3d01d14e615947928fa6820302ec56080bb150e018c05d8fc10d56293c05dc01305d2004c10a8063015a04045288a8905d640143788755017609340f38fc303dd093644a824d137107be60181ef114d02ee05d81e7132102ee0c680ba80930a3c19b80491a0d093e36b864903dd085600982e9042909362e58628842b018c009810105d608544ce8a5b127623242a48c0303f23cb43a94215842a23d44c08895070240142a487370ddd085652890050de21d5460188bc83cf1d546018d870a76195a080c063015a04040638a40820340743e38101023a2932080c5ed083a35bc3c485d30e9637d44bf40638026018c10b8a9481ef15b419986db0e220f2c2cc831680c7004c174801300c6085c54b4063802602b4031842a81770824138857d1fa6079c12782dd015e0b6c216406380c615c410b818d05d602ec4c988bf125e300c10482970ea603dc7e182710afa3f4c0f38a29049a040403d80951c6a001c59c82151e5d03de10b806305d602ec49787ff066e03da05dcd3b0eba192421f4063889a08bc10b818d05d6120c65584ad08120474259894b00c602ec59744ad932622fc60187530dea03dc5638e5b0eda2b0c26e8eb48907) (q (ReplayFast.packedGroup 6 0x334c17085b10352183446b84f11ca5036617680a301e217a42e780f901b227b207cc0a3152d03c657e8a0f0222238a073c063002e024405187ea81a7005c04880a301a6018a06cc41d0502052c08540d3893e1252051c2171bca028a052cabb061222f2051c063093e11bc12180a3144e025445e40a381463b545a640a38726122c2de85c101e22d345cc8b7901b205645d64093812a152c3c48c571aae1a2c1f0875d0b4e18dc12b85230435024617980a3012215ec00b806304ee364c07c80d309ba310c04980a50a6e079c0a885e501ce0bdc0a58d81127102962a980ff0bda05242e781a90e7a1cec6458bed0c6e14840528ccf02f505260ea85d31ade04064fd82f7127d039e47d80e713e903fe08080ff02920bdc47941498f8e0bdc47640ff8bda25b447385cb0ae618dc22a875f0ec61b8432581a9064e128a052c5cf08aa17b46bf8bf50ea2128c37083e10eae06a2051c2f30122005c03182771b260bac07c80d309ba024c0518ae7133a27dc49d8acd076235fa051c0a3137626e46cf85e908aa172c6a640a381460a0405285e908aa173c304873d0c9218ac28d8afe814b2bf458f80a5083a052c31585ad0cb1028e5078a110bd211542e785c881271b7c65982050146024c1108650812303fc0488389002e018c0e481490aba061c0e341e78c3627ba0c3c3890aba0f04175814f830e053c0f789e6830f15940c38985033319a44b141879f461d7c37086e50aca17b40dc84550b9e06a430684ef09c60b0c0be841d04be32347ce8145070a00320bec40313bd05260e480ff01220e6c00b806307820bac6c98187026205244cc899b0bca05f4270414982a2173c2f284e10291061e0f38ab7030e06620f3c5651f461d74645864903ce07cc0fc87c70cd225b20fcc3df02f507ce4b581d5128e26820f3cfa30ec6192c3ae86490ebe1b8437285650bda3a1c0bd81d5083a097c3348c8d1b7611547eb85cf1f3a10ec21c81450f6a0e141aa84a70c1a047c491800c83930bcc04880ff05d607240de8589187503fe17980ff0122005c17582f31576018c12d8a89093e36d455f89910bd227b456087fd0a761cbc7b18ab50836024c375418b83163ea20e8c27f13de27040c58cb6829b07440f3814d03df0a0417b85d11279079e4fc89c70c2e23f20e8c49f0aca3e8c3b1864b03a2079c22a8fd718260fa4334897483cf25ac33489a083a33e8c3af86e10dca15940e884550b9e06a460984dd09c6079c17b832883cf270c4f28dbb065e3d020e8c1c305ee19a449f41c393f60aa44e44187830e1f1c4cf41b9a04627a20cfc90505ee27020a8ced313e504064b582f711e1024617980f8802f018c0a880170202024205ac01905e90246048855107f21b7c1c487a300163b6405a85d906463c54283830d1cca1c6a080c1511f42005e00b8100812300643f5403b925622ec3b6803b037213740cf8aaa802f005c048419f833e3cc200bc1c3002e07266c981c7923a0bac17b89dc838700640378019002e0bac6c981bd837a24ac3b28926837b06dc4c7876505ee279a0dbc5ed0ae618dc3ae864905ee35fc4f541af9dfe148c15441a5850217420c5c7610eba1a9c3b141878ba635bc49e82f713f105ee1f889fc82a3006407c414f92d2053617b88ee82930ab44fa4131926a0bdc4f8411988a2314200bc0170201044614085e28203006407fc7eb00c5005e00b8090817f0fe41034091803201be10b82f4802f00641758d9300de02442bd855304ee119c68f8d1d1a22144400b85f70201005e16e801681230bac0378d93012227dc573899d159a24ec57081fd0a760a042e9814b07590246175806f1b2617dc16980ff017e0b4c2fb80910201042e7f98c3082032e241f587ab021e09d207fc2d3171217dc2c0831306161eac68282750446087c6088ec305260692048c1af012102fe04885d90a1615641b8861e812336dc05f8ac11bea0ac43a8874b012232bc4b7864d134902fe5058b1d15f226d42fd80be81fb14e425c40bf8ba611fa05dc045009606da037c39305d6364c031849f0176054c07e85f705a62e2407c80bf0b7e1f04148870f0c3a133461087e3056a04c42e28d2700dd02fe1698b89093e0b5c714831902ce09d405f83f5080d03f605d85810be63ca404980f980c6032624f849c81770e4c031849f091616f42e082d30e1e132c079861c8127157c0a9814f0726160462082010f7a121c1a082c5076a0f52048c9ed155a2ad42f7894e8103331c49a4067868238c2031c06305da004a031c02b0b0a0122015c01305d200aa01bc57b00f6348c040402b8092004c05680fd015a0124009821700c60bac01b8111012206340338d2b0c4602ec0158ab71366207440f8adf15ee23744ab8b1703f210742e78c7d01c22f8c5d787610ebe1d74142828309ca139c34886e11916145423e867f0a3a0e1c1c28f0b043500ae05680490026044403182eb042e00dc04880670056024a05dc2c7060a025c39c40938c4603e2033c11101220bac655828f031a3ba42c08601182202ec26e80ff012605240338c3301922c344d98adf11ba366c0d38701166e2e74657815b186103261758101133626dc4798893135617b42e680c882030bac5b08565031a3ba41478601182202ec26e810b0bca04043a1873b19f61bd45f685931f46197c2ff88c68217) (ReplayFast.packedGroup 6 0x3655a800d144d01be2f9857709fa3ca4196846701f500d601d800b009200dc302809113da2aec743806f0ea6084c36d87110dea00d2037c5d30ace14ec1f3901500661d3406787f70ff601bc229845703be05e404640918076002c0248037012227b430280fb1d2a01ba048c00b009200ec01b860513da032479b806f8502174c55d87f70ff624b42b3853b07ce40540fe80330e9a114c22b82bb04ba01ba046c22f04c501be3ad82a08077002c5284037801601bc01b8a87001601bc01b82171482031c53d403780921fac01b80910092127c1758155041a024c01d80950c32023204ac2eb00922acc45d86d5144900ee2b88155012a2ae455988bb1f460f9c19983ab0a7e1d843b184dd0d221b6c37a864b1f9212a41e4803b0b2e11440ba80a71eba095c0b48f32812b2ae45598a25050e1b2201bc091006e024c02ecd3b0eba322c8028a94806f024c2b882eb0be602440248d3b0ec21d8c36886910db61bd4325805d0aee150c794832f006e3884512405d8ae201240aa85f3157222ec1f3853f1fc6331426e8a25071a00ec10482970b06358c2548e050766017426a4093949e02462f685d312a235bc6bf874b17da332469d86370ac202441538f5914b902462f98f290092127c5258037093901be0378a88811b06fc67f87e3039901be037800b158235fc3a9871114a22ad42f38316806b2ad455d83330ada0c5c29d83e7037600d401983c904ae0d62037c00b009201bc5738a5b102235fc3a986d1011a2b842bb84fd006e119c7f68a2e811b35fc3a986f50ba6203440786050ace14ec1f380cf202a165c3a6836503be05e40bb845e80df2b040058d7f0ea61d2c36886f5195e29448028a970092055417587fd117a15246628a27071a00dc55d803507ce082414b85830e9a14d41d9805d820605d41db881a806f17cc2bb84fd00ba3fe414783fa806b24b42ba8abb014a3f8200bc3af09ba06a2006c24f184d002e2c28091002e018c006806f012600d400582ed1326267429b89650622028a005c88b093e002c01b846f08323fbc4b94035812600d404a80bf0a9e15ec06d82ed017603642f280dd011a0dac4e040dd8a9e1ffc07381e681b328bc4fb8acd050207ec3bb40bb95ca2b244f9808d0c6a0e7204ac035012a0bb444d4095919222fc18882f71182060c44240358126018c24f8393001602ec10b803708de00d454480d9169a02544e082f701ae241206cc217072602ec4ee82f701ae0b2201ac0351191024e04989828147060c4ca40939512024c051855b115e0bb406c85e501ba02344ee40dd958e079c7d480b90ec233ec0c186870bfe065c56185dd17f1036656489f306220bdc56c8183126d028e0498a8900c6028c17680d90bca037404681d113e103762f28ac703ce28a40c18ac509c6381c3938c65069903665648ab713e628ac0a5856506fe209c24040a3918a22fc461818b1149024e54480630922085c24f809320323c741b48e9f1bc63df47af82af0609024e4578131123a0bdc22e89c0801700dc1c9876b0176002c69182730ca100d61c980bb042e226c17b80d7110900360068063002e0244051806f01b217b424f80dd0af6153c4c2841d0f121bdc01a83891eae3484237841904f6129c5988b4d02b63e9c2b988e8806b17b420e87890dee1a2c2a7857b0126115407884a30b620f842e8803505da221c4b08257035d024e2f6841d1122024c4bc40dd801a018c00b8091014601bc06c85ed0782261420e87890dee1cec4c68455094e128c06e839b05da03e44b487a10f3a15e446b40f98aca066206ec063014617b400b809100de03640068985083a1e2437b898d08aa129c0bb817909461b34345849f05da053411780dd0aca19a41f440dd911e25a43d0879d12ee07ec16a90071ab22ffa006c063002e0244051806f01b217b406e84550b9e0bb400680d301e232bc5f686370a42333c0be40f18dee1cec251860907c213743ef40d38a9e11547e38cb509ba0f8435781a8801b018c00b8091014601bc17680dd0b9e11542f683c101e20e6c07c841d034a00343c487b30f5e034a07cc06301b22a442e784550bda0f047d1875f0dc21824271814f03062a3a078c063002e0244051806f05da03742e7845501b217b41e0814d045e03c420e81a50f121a2c37b873b094e128c304860d02f205dc1b181e1001a1ecc3d7889f138e09940d7400d8bda115420e87890e76182437b84a306c6138c00640f18172173c07889f911960a040c18687155e065c2b58cc90ec21d7c67d84331ee613746398aea81e311542f68fa318261d7c370860909c6060c51840dd81b20bb406e8ab701e23d5c08081a513d103c62a780f1083a069445081c3139215cc62b8f9311fd03c62a7881313f60bdc49f80e781723f1c1388f5f196a0ddc0f48d1f0a121eac168830481bb2a4c722825e81b3127c23780d908322f7a06cc49f08de306c10b80d9006e12447638b4e81b32adc0dc8fa30b123c743ae876307c20374600864b09522d3c4f488b902b635da069c6f70e760872037c09100c601bc3f5400d8bda10743c486f7094e05dc2b28fa304be32347ce875f028a0e14372800c8147024400b80630782028c069839b01ce0bb406c89b90f521e944d2889512de17a422a851b029607ec37186f90e7a30c46dd84a709461bcc1aa817902ee)))) (q (q (ReplayFast.packedGroup 6 0x6401b89e913da20844df40378a9e006401b8abf14460bdc46f8181125100de2e780d305e60a0401d8821117a24b42a580368077289c17b89028067124400640178016018c24f800d003211bc20b8bde801b00cc4c18033131e00cc006800b0092005c2f8803b1856262a01dc3a7131900ce01d8a87001a002c01d8a410092016c0378033185635fc3a58caf1c8605048008055010227c2019c3810ba6159c29d8e8707ce0e9480a8e090e9a1d4c3a580cf006616dc0bc81770db61bd465781df0e2a0f1c721823100f202a415086630c0e20146e8406f80de01dc6158ac680ef174c3738c2b0bf227c455b8d7f15ae0a043a8874b1b2e306420d85870c7e0a5449a406f8ace0f9c06785f90b222a0202dc5f1001901566bf83c30e96230c657900105d627c201dc00d001600ec02a805a80bb147c7f1405b8be217e402d8c2b1571016e0248abd0b9e11546aa8ab280ab002c024800d007635fc3a887550c961b8437287530e22174c61585f10bf2015455b85e908aa183455782bf06660c5c276843c80ab17e437a85670a760f9c28690150b2e3f5c3a6845308ae077c0bc8ab104ae1c4436d8333062e01541e480410376198c05382350ca6092c3c840558e221b6c1998317078a0f241c18e5c8077002c5278017801a002c00b8c2b1495005e02485f10bf2293422a872f149100360068983001a263c006800b12f6005c69d875d0c9200ec151862a807734ec3ae86490eca262c3158eb70561005e4c8800d802e0034543403182820e0426c400d8016012400680171afe1d4c3a58cfb0dea2fb40188a8914821ab46648ad902a237a41d788c509ba366c2868ad51e862ada018cd7f0e962fb4544803100761ab4542403b99921f1452b8a530bca3ea431b8a550ae615444878cb104120a5c1388deb0ef900c6024849f042e126200bc00b009200c400b800d0076293c69d875f0dc2015455e85cf08aa06a426e805b0aa2012469d87630c96128c1f085a5036e24aa02dcd3b0ebe2af42e786e10352137455c8095075e06f202acd3b0ebe1b843b087110db61b442b885ed00aa173c22a81a91042183426e89cb057e0bdc48583af146e0ccc18b84ed04a901562b88a0d03aa28ec17b8cc51a5a024c47080a719b22ada01dc00b009200c400b800d149e015402d8abd0b9e34ec3af86e108aa06a426e875d191640143b1864b09460f8454a855100763ce202dcd3b0eba322c80287630c961d7c37087610da2016c2e784550352208426e8a351e7214b42988e130945016e51d82eb198a238202acabd08aa030c55c403786fa0f8c2ba81fd1f02391c36686f7181e056c252403587c61b3c66240319582005e006800b0092174c01a85ed12a235bc5fa8d7f0ea21d2c35086e117da306469d8cc90c6e148c2b98017006211540d4860d094e128c26e82c1058605e41b1803705021504170841f0286051c0ac868300b6015432786bf0c86068c279403793ca0ebc71f403194da188448b40178ba635fc3a886e1002e1d4c67d82df006e11540d4860d094e128c26e82c105860be40bc83630d761b1427980310ca6016e1f78784806f298448b82eb02aa0a5c30a88ab041a17d450a805b034e32c42a68a68802f2adc5358017122900d600580491afe1d443aa864b0e96306437086e50d421d4c34a800d006a00dc52885d3157e17a422a81a90c1a129c25182c1058605e44f68281083e15041b1858d0ff6194c35d82fd0a82191c33782810ba615d40fe8f670286051c0ac864102121a0c0d0843d031e1d041998077047d00de0058049001a00d401b8d7f0e9632bc8028a971afe1d443aa864b0dc2174c55f84550352128c26e83e11e7214b401dc5310b4100de16f85d314ee1f3c3e585e908aa367c3a887550dc2192c0d4860d094e128c16181790b5e1aec17d40358016012400685d314a22aec1219014801b00ec543803b001a00dc00580491afe1d2c3aa8bed0c9633244ee82f700ba00d449981bf1a1e1144578405d801601240068d7f0ea21a8401b803b13ba15043a582f717da29043aa864b0ea61bd402e8cc90ae22b5c400853b07ce14347e4874d00660d940bc817703be3334131405d801601240068d7f0ea21a8401b803b13ba150417b8a4100ba2a0c6bf87530dea3cac286405d9afe1d2c5f685710c6e16d43aa864b0ea61bd430281310f1a14ec1f3850d1f921d34019845106ca05e40bb81df064233cc1318705126100ee0068037001601bc01d805d13b20694531403b8016012401b800d00de127c04689eb05ee024449582710075024655c800b0092024404acfa30ec21bd438886db07ce15c455981bd0666338c18b83c90a3a06ec05384370b2d024604889ea81273e8c3b1864b0ec21bd436d86d10ae212ec70385a3043234b43ac8bfb198a0d7c02181df0182115c13140918be63e8c3b08605037a1fc43fa858302fe289479b88bb1d2a1464555408d801600dc0068a4f00df174c4a88d7f0bda1d2c5f686370ae6332469d89cf00de292468b81cb121901be3e48aaf122a37a474a88a90012299a006c00d151100ee0df8d05036a091a006c00b009200343f540358aee13f423382f4801b2b0401b800b009200ec01a806f001a023475b80fa811b2ad413b8f53125a023468c8eb7155902362b683330ea61b6c388871f062e137411e8fbd0b51) (ReplayFast.packedGroup 6 0x1d443740938a7a152c419407580e6127c0098051091e00d2039c2ed00a10156207840d053d01466338051017621b2028c4b300a21004206840f053e130c6368f51021e1e1a028c05100e6123443080ab00a901ce02a871309350156028849f00aa1234015886080ab01cc02a80a70966126c3db80930ea61d2c37a8bed10d20f842b28fdf0b2e137412b820f00ea211c439883d0e8a0bdc04a4075860a34ec0d582d107fa214a039c05510dd0146058886d016212cc05f839b08120ee424f87b7175e2f7c5a78129018a027402880730a9219f40498ce70e9602646578075090102c6058847b093e00d401540bf88f6126a05ec853203a217a01cc115007102ee0558054806b00d465440b185d2001a055cf71000d02a621081248127189c0498d7c814f14ec2a3884c814b008401383970ef5028e24f80ca812b21c41d788368127317c2e5886a812317946ad408f8aca15c442d40638b7e170a02ecb8900c5016e02e805a8117023c05e40838bbe06c2040c5b31f3901f60c687d280f32e245b1407783b203a2026c463009901be6f9800680ab127c015403f8512312401f82b4808b0a24358403f8c023c8c155403b87520a2c108402f856a0794120819b054a073200bc10d187d0036177800680170af415c4007800e0c0400640078016003403c8007010604fc01784610956123c249803b022e075c1678ca90326200c77481db201e055c3cb80e50c62005a01dce6b16c900be03c800b001a001c00c82ed022e180c0b68193007610a47b640078102022c022800b00f20034041807d08c2024408b81d7053e05b40c980b105ea024c02a849b18ba01bc2c6800b001a01e4041807d01160114048811702da064c230829f0162075c17a809300aa126c62e806f095602bc16781370c060c3c24f802f019a001c599803f00ed01be6ea80370a2d00fe1ad82130aa63b3c03781c1099e009c18384b51dda025450289d5074200fc08d83dd167502561ad86c107e501560eb8603022e12342af81db00aa2e8426440938016003403c80830122075c17a821300fa118408b8603095604dc24f822b019a10c4003858f1666077c1b182670d2e1a6c33986cb07e60e6c1878077140a1c2c4ea409180f2002c006807d0116011423080d1053d022e5b2800a810704fc0f881170c06075c0b68171032603542ed8c5d0852113a03ec079001a002c01d849680f3002c03c808b0106023203cc0790016024403e808d822e180c0eb871301190246654800a8117022c005408da01e00e2045c1d702d61c4c01a407980f20f4a040c2d3001901562e2879700aa328a03cc137001901de0558ba880df16a42d3836d0aee0d22031c6030fb100160318225000a2e9a031cb97174d003603183030019018e0058117001600346548ee9032605c43018c6b05220a4c0148404801b0c140c6800b001a016c0b08bb4801b0c140c6800b03120614006405d88c634a202dc04d1a5101560cd81948097037c04540498c060faa01dce4b18b900a60148797067d00e6224804b0f31003608b800c806b3ba408b8603006900de22184d3097d00d60c980348063180c018400d8c0631ac01885c5001900d680787990226055a019c503154d00c608b8db118d5005e70184c8801b113c6bd85da8017018c0188c2b0072003400c800b002e00cc1768a41093e11bc5ef8ea504b611041c0857102961362019c00d05da124400b800b1482005c00680310032153c17980350d5a1d843b186d10c9600cc1f084a3079e33146ee4033996a00ca01aca2f04b600d4464403380660f8c0cf40338d5a1d842b8849f08de2f641e78ddd1f561102018c063001a006400b8a85001a00cc00b800b00620bb42fc8a41150629ec4c189dd15020a040a5900109c61bbc3798cd305c21bd402e4031802e002c5208a830066002c24f8037001a00642378567161601ac0828bdf07723a9412d803102b900de24f8495006700dc0198039802e003400c8a84806f002c10b81f48067319c00b800b1482005c01983e7150500ce00b800d00161244302849f08de10445ec825b1b4a0f3c2b886ad06fa1d8437a83151e0e29fa00bc037001a00644c6800d00c6005c0058033006e30ac2fc82ed00322adc2b383e7007227a454983810a361b5c1e28333156100e600c849f0c760bcc31e84910b8214bc208848b1daa3b1c5a44037801a018c22a8019093e405a019c00d0032005c031800b006600dc01c8ab7157e17b465b875d1526322c8024039803200ec176803913d900ee2e786ad0ebe1d743708c8b0352401454884dd09c62a3c17683af02f900de006801900c600cc00b8037156e2afc00c80490922288a01bc00d0032018c24f846f0066005c00580370922115424f841100762f62024c5ed196e1d8437a86db07ce159c1be8093062a08c47738aa880770f9c0e7403780c6003401980170922115441080c3144100ce00682ed001a0064031849f006611bc60d89e905020bcc54985e3117100ce0068063002e127c005803700660bcc024801901f615c401d89e9144622e455481fb198a1b4c1a3403b88aa208401d89be809315dc2a784f51b921774209836f097900ee2e780d3007500de006801900c6005c01b849115622ad450f8455104100de006854f0032018c00b8033006e090c22083cf05ee237c0c082c8806f)) (q (ReplayFast.packedGroup 6 0x20541928c7280fb218c03680e110bd01ee00e821300da01f403b401d90c60054040807b00ee01b4179801d105902061cd807700da03f47d487610dea381c26e84e31a7a39cc7a0886680b70e6c24a80150aaa0e6c03680770bca0bcc0518093016a20d4060808100b621e42c48183016e21da040c06d05e220e414085cf00ee127c2f2818d020602bc040885e8183210441f856506fe3234079885e816b127c2b982f7108220fc415825906fe32345e2885f060602bc08140a381f232d4043409585ee20ea00ac2ed002a01dc03682f300fb214c00ec5710d5a1d8441d8fab105d0056178807700da0054054801d00f701dc43482ed10760bdc06b8834803b159443284e91c0e1c8c5f683ba802b0bcc176801501e601ea00ac015107221a4432882f1076342c0c684dd07b100562a788690a520e6c03d8015084e0bb40578077003a036c043407b80da20e403b82ed10be1dc4432882f014620ea03bc095017d01b600c809510d5016e42480fd10f100c6180803b00b606340c280311c9201b200bc11f002d01ce125807b0c5900ee03b81650606092c01d8835000e3e142e08161031a01ca03dc0bb0f9901de03d8c23000e0c040b2816106062f145ad80771c6a08a41098685169d01ee180816102ca0c0c14c8bc516b608dc5e58b5b1736030433586630d5230fc095812317be04045bd4073800e0bc437540719f121f9a027c3a300e100ee26f8b5704662d62017c2911ef100ae6a18949156d00962a883be8023004404a87eb015202541818c2b006a01cc0154011805e004418183d3000e00440a9803b093e009201dc48902a609c410b8011000e09dc17f803b1c5a004c03e80a8805f09dc03d8e8b060605ba008c01106063c0a008c3031ca200d40778271016a059c7fa800705e2125c2438489042e013c062802f0021031618180350151013e181803504f209ec06280e5080e013c19d80ac816b0c0c0768170804b0bfc13882e904ee00ec13c8303015202d40128010816b03d401f402585d209dc71982f104e209ec1818157004a3d4474c849c804b02d4237842505e204cc2228121004a0c7c24e4011880e00447164039800e20e200ec01d0046180c01c40bd822e3854003406d8c0631a2034c85101fa21fa032c0b500ca01a40df81b501cd01a605a8d0480cb02d4036806500d2144406885a9017a3412021c04300822ef2084c5bf094101fe750807e81f312ac07c40cf85220712041c0cf0105036e04480da816b3adc166800f04ee02d203bcb9b16f62f2c03b8bb6820b0dd42dd4103806a218a05ec103096204f405e410386ea12c41234101856604e207fc0af006903f607e839b0b1a03fc07e839b0b1a10445ed40ff97b62c9c07c40fd87ca214a07dc843062e212a07cc4af006903ce057818d00690386302842281bb107407040cd83c607b2029c4dd09c6014a004caef001203341748f71108a004c24f83cf202d00260668019144a002416c87651bde285a004c00905e20332004c0dd144e002448182f701f226fa004ca2501e6288c2e58a21093a1eec07c89bf1fa60154165854d0aa6111c4b88a1d0012228a07cc2e9019903ce24e811d144103766158a2081b3037426140cd800e2112057c0af017f319c43740af831a119423081d716ca20ec17b8835019a31b405780dc801f003c019c18906ba003c0198161198d00ce67f835d001e04bc019806d03d20944026818d08e100ce1ae800f025e33fc16985f7051e0c64173820d0a62073401980bf04a1003e174801901b2003c003886c81b3006410b8496818f04cc06c4025804a031a061c025018503c601287be80ab009402a4099804a0262075c025138901ce0128072801f00940074035804a00d2052c0250149012e012804a806700940194029804a00a2074c0250619039e01287aa81af009406b40e5804a0d4a06ec025053d036e012861081b300943b34089804a022203ec02500f9034e01287a681a300943cf40cf804a1e5a066c02504dd032e0128746818b311c012c02505962e22012c0070ee500865ef843517a9006e00d8021004a009c10880c481930d9c0b640c780060a342e340b7869a319439380b9016e3be40fb9034816f158c271834d0e1a319438c872706f60c6a038c5470ae22fbc3a9874b0da21b6c6078d2d00e208ec7c0407f80fe02da062c54f0fc1030e3018cd103962fa42c18f3f04160d0c38387c1022a368205fc5db09ad02f6026847881770ddc58740b180260bb401540a98152261c14482cb18d602b2054c299000e218a051c2810b9e15942f684e9034e1b6433b85b90cc20dcc07e81dd04c202a2040c41d0101027631e85870bfa15fc075409b8512368c09d82d701e502662808cb5079a08b40c282d109850256178800680eb024443a85e9110101ce23084650f0d01461bc84690d49003e01a84630c4a319c051886f001e00d4235846d1a0a1d1c312846301460b4c4e2807300a209d467f86a302de0504434809b10c1014616985f705123a3c6e782cd01da0142039c2d30bee083c09c82f50512373c1668051904606b2007c035095611ac2368787001e16aa01ac03500a2123c03a8860806b319c03a8051091e01cc04a803510dd01567e98055196900d604c80350179026620084b2812b01cc03a80510926123c04a803510d2211446c885e812b) (q (ReplayFast.packedGroup 6 0xec0c281891d1e0ad43008003000a2f2c00481e90ef2008400b8b8a801300ac0114005807605cc0c48185003202ec0108d431509000e1808007007606240c2830302c6000c00681350029000e18080070066007c0b1803b056a06ec7478601017a0c0c001802b005a0f5c38e802100fa294c1ca8a8480070044180800702c604d40c2803b056a062405d800306061f9c00a807103c638f425e836f01cd000603d80130012003c175801b1062152454285cb0002001405f8091102e21546388f7b1069006e00980090002001405f801b18fa332469d85610ae620d463880610396216200dc01300121d74324801b05d220e200dc01300120bac034401383ae004a000c00100120ba441c80bf0002217c7d1875d0c923a1c03d400183ae006c000400f801e007200fc00f1b460002008c2ef00210076017800080273dc4000401185d60002005c2cb003d0006003800900b6004c08b860302da064c04680af00020094008800b0052032410080268023045c0b68193011a01340578011003900963018117011203c40678083004900ae2c6802a801b01cc0064005800a0032016c58d006d009e659800c804b3aec00640238b52003200ec03116c9003600680ab10d1003600e82e913ce02745418023001a22da011c04b157617b417b892708e606442b58aae803b001c43440119cd23d3a002c00500220c0c07f8009042e008c016801d02da0b9474c4023804e008c008830301fe002410b8277026632ac0908e3306e20de42348025003900b6181827104f63d42013c02304e209e41818401018e3fd2011c3030069007e0028304802b00fc06687e6802700c4004400b8526008c301834500150016181800502da05c4024800d05fe00540088a12800b0124006804705fe0c0c0098005002a059c1128b4f1ac2022c01680070532101c08780d3003e057c5f18bcb025a03b45bc401f974e2eb40968bb0800b059c1128133020a0054728800705121ac404d82530baa11dc35a8059000a013c38e8b3516ce2d545d8822f0246078401e4015802a0554004401380920034023830302de004c0998407003e09c42cd859d1a72011c18184070b3e3424029401f80aa01aa006c2eb0019004e181816f00a2012417f8039004e007c148820d00ba1a8c03c8dbf008a0104075801280830c0c0b7804900ba1a8c06a82ff06a2015c05c824901420d3c021804080bb09a402b80ca808b14cc148801f004e05bc3518079033a0f440f580430df60d4404f804197362f2c5d78bbf169e049c0e9805c80730c0c0b7805100820bfc17482eb1d6200e4611829c80830c0c0b780d500920bfc02080eb01961ca4581804500250106181816f00920bfc1a88057048a02cc5cd8bcb175e2efc093804103a6027c5a7805d805a056c7ee4057812e0036006800880a3011c181812100a2021463f804900220022028c57b07fe01442034047809202b2022cd070bee404c022804680ab02e402b4049802a045c21282ff0092122c052839900b9012608b842505fe0ad419c8e150c060794171844f00b612241348227043e135402440338062017c004803300a9017e0c6846f007601ba02ac18d08dd011603183790211004e00980a900ae025c23a8303008a1ca40718406808b004c0548057012e11d41818407056a038c13e805b01da0112009c49f00260026004885e809f004413e402f801237c442f401b80123dc442f4009817e00bc41d800900ca006c027828910720bdc41a8d93011e174c101853b10d1013e004802f10760bdc7448835007609a4682401b801200bc41d82d300360ad4581810700be019403385651b2637a4036807707560ccc26e811904a9006e0dd82f700aa20d2004c83b00be00bc00482ef1071002603a801b0012218c017883b1b2637a42e98d6f03fe17b4027885910ae15ac61c8d6d0a8e210a027c5d31ade09ac0dd857d03fe17b469d804f102e1d8428e871101ee03ec7a9887680eb00bc00d826b037601566c9806d1bd214ac03b401b805e364c0478c7d0eba192400d883900f63a1c434401b85de00ba004c02f107601540048d93011e37a41778839050201ec2e9801b10f603742468878803717b418e4009805e364c02a808f0012006c0538e0a80ab154c02a402f80f601d401780be80eb02fc2188c6700ca01d403d886b010e20bc2e58549102e035c429407f893e02ac0584069980620ba004c00900d101f60048a5880f700244364077801221f2036c00910b9019e004887e80b7002417a405380121272025c009157100be3b28868803b002424d401b956e03f4427401986d2372a00ac49700130bc400382ed001220d404a8076801300242ad80770036006426e8015196a3d5c04c83770816214c43380d9075600c442f4015802a21a200cc0151f8e21a200ac07705e601b417888390b9e1794417801500321d7c37080530c11006603b8565077601b200ac06d0036218c22a885f00ee0bcc2ad82f1107200647d487610ebe33ec2ff88650bba1b8429f85650b1a20e42e78fa90ec21bd40618015057e3c8443340158c0600bc0d98ee280130054004401b802a124c00440158c620bb402d848f00b600542aa839b00320074109807b0726006c41d804b106a162406f807f2032019c074404b85ee01da00dc3930aaa15ec29a807d17e6012c0a9801b0752) (ReplayFast.packedGroup 1 0x2000c002800b000d0016633807e8007001c14c8033003e0c041818bc5017a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21073 : (runProg 6 (evenMask 217) (s21073,get4 s21073 0) p21073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h42 h46 h47 h64 h78 h79 h91 h96 h106 h111 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u94 := (R (R (R (R (R Z7767 u30 30) u47 47) u64 64) u111 111) u128 128)
  have u31 := (R (R (R (R (R Z7795 u47 47) u64 64) u95 95) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s21073 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4603,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),Z5566,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2064,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z208 65),(R Z4902 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R Z5756 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3472⟩,⟨⟨(R Z490 u106 106),Z5234,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5842,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2699,Z3775⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5372,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u53 Z1885 53),(R (R Z7237 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2844 117),Z4182⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1110 94),(R (R Z5668 u42 42) u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u57 Z2099 57),(R Z3103 u128 128)⟩,⟨⟨(R Z276 u78 78),Z5112,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1311 u30 30),(R (R Z5772 u42 42) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2472,Z3566⟩,⟨⟨(R u4 Z557 4),(R (R Z5270 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1744,(R (R Z6730 u64 64) u128 128),Z1744,Z1744⟩,(R u53 Z2728 53),Z3823⟩,⟨⟨Z869,Z5394,Z869,Z869⟩,⟨Z1937,Z7428,Z1937,Z1937⟩,(R Z2906 u128 128),Z4299⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4822 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R (R Z5708 u42 42) u106 106),Z1156,Z1156⟩,Z2219,Z3317⟩,⟨⟨(R u4 Z340 4),Z5160,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1409,(R (R Z5788 u42 42) u106 106),Z1409,Z1409⟩,(R Z2609 u113 113),Z3620⟩,⟨⟨Z599,Z5290,Z599,Z599⟩,⟨Z1803,Z6837,Z1803,Z1803⟩,(R u53 Z2758 53),Z3861⟩,⟨⟨(R u91 Z948 91),Z5523,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1977,(R (R Z7666 u64 64) u128 128),Z1977,Z1977⟩,(R u121 Z2937 121),(R (R Z4514 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1198,Z5729,Z1198,Z1198⟩,Z2273,Z3384⟩,⟨⟨(R u68 Z378 68),Z5190,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5813,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2668,Z3696⟩,⟨⟨(R u79 Z732 79),Z5328,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1836 4),Z7062,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2806,Z3884⟩,⟨⟨(R u4 Z990 4),(R (R Z5544 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R (R Z7848 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2981 121),(R (R Z4566 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),Z5582,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2070,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z218 65),(R (R Z5078 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5760 u42 42) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u110 Z2330 110),Z3505⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5253,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u1 Z1663 1),Z5852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2704,Z3783⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5376 u42 42) u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1900 117),(R (R Z7286 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2848 117),(R (R Z4216 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1119 94),Z5672,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u121 Z2125 121),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨(R Z302 u15 15),Z5144,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u94 Z1327 94),(R (R Z5776 u42 42) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3583⟩,⟨⟨(R u4 Z564 4),(R (R Z5274 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1762 u106 106),(R (R Z6747 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2737 117),Z3829⟩,⟨⟨Z885,Z5402,Z885,Z885⟩,⟨(R Z1948 u46 46),(R (R Z7467 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2910 u128 128),Z4311⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4841 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R (R Z5712 u42 42) u106 106),Z1165,Z1165⟩,(R Z2237 u111 111),Z3331⟩,⟨⟨(R u4 Z347 4),Z5164,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5793,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R Z2635 u49 49),Z3644⟩,⟨⟨Z608,Z5297,Z608,Z608⟩,⟨Z1814,(R (R Z6871 u47 47) u111 111),Z1814,Z1814⟩,(R u53 Z2762 53),Z3868⟩,⟨⟨(R u91 Z958 91),Z5529,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2002 u47 47),(R (R Z7717 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2946,Z4539⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4864 u42 42) u78 78) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1210 96),Z5740,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2278,Z3413⟩,⟨⟨(R u1 Z392 1),(R (R Z5198 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5819,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,Z2677,Z3733⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5336,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1851 68),(R (R Z7094 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2810 53),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5548 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2044,(R u57 Z3002 57),(R (R Z4576 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,Z5586,Z1070,Z1070⟩,Z2077,Z3086⟩,⟨⟨Z236,Z5085,Z236,Z236⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5764 u42 42) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u110 Z2382 110),Z3531⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5260,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u65 Z1698 65),Z5860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2710,Z3789⟩,⟨⟨(R u1 Z817 1),(R (R Z5381 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1909 117),(R (R Z7306 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2880 u64 64),Z4241⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4759 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,Z5682,Z1132,Z1132⟩,Z2189,(R u110 (R u94 Z3203 94) 110)⟩,⟨⟨(R u79 Z316 79),(R (R Z5149 u42 42) u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u91 Z1377 91),(R (R Z5780 u42 42) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2498,Z3591⟩,⟨⟨(R u68 Z580 68),Z5279,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1773,Z6781,Z1773,Z1773⟩,(R u117 Z2745 117),Z3833⟩,⟨⟨Z905,Z5411,Z905,Z905⟩,⟨(R u110 Z1955 110),(R (R Z7488 u64 64) u128 128),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2918 57),Z4406⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4847 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1179 u95 95),(R (R Z5716 u42 42) u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2242,Z3352⟩,⟨⟨(R u68 Z361 68),Z5171,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5798,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2646,Z3675⟩,⟨⟨(R u79 Z639 79),Z5305,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1818,(R (R Z6883 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2782 117),Z3876⟩,⟨⟨(R u4 Z976 4),Z5533,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2016,(R (R Z7817 u64 64) u128 128),Z2016,Z2016⟩,(R u57 Z2951 57),(R (R Z4553 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4871 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),Z5746,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2290 u106 106),Z3424⟩,⟨⟨(R u65 Z421 65),Z5205,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5829,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,Z2684,Z3739⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R (R Z5353 u42 42) u106 106),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u68 Z1859 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2820 53),(R (R (R Z4011 u42 42) u78 78) u106 106)⟩,⟨⟨(R u68 Z1013 68),Z5555,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2055,(R u121 Z3026 121),(R (R Z4581 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),(R (R Z5664 u42 42) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2082,(R Z3099 u128 128)⟩,⟨⟨Z250,(R (R Z5105 u42 42) u106 106),Z250,Z250⟩,⟨Z1288,(R (R Z5768 u42 42) u106 106),Z1288,Z1288⟩,(R u110 (R Z2398 u78 78) 110),Z3550⟩,⟨⟨Z546,Z5266,Z546,Z546⟩,⟨Z1724,Z5866,Z1724,Z1724⟩,Z2718,Z3803⟩,⟨⟨(R u65 Z845 65),Z5387,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R (R Z7391 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2885 u64 64),(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4789 u42 42) u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u31 Z1140 31),Z5704,(R u31 Z1140 31),(R u31 Z1140 31)⟩,(R Z2212 u47 47),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R u79 Z327 79),(R (R Z5154 u42 42) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5784 u42 42) u106 106),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R Z2582 u49 49),Z3606⟩,⟨⟨(R u68 Z587 68),Z5283,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1789,(R (R Z6805 u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2754 53),Z3854⟩,⟨⟨Z916,Z5416,Z916,Z916⟩,⟨(R u110 Z1965 110),(R (R Z7575 u47 47) u111 111),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4854 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1186,Z5723,Z1186,Z1186⟩,Z2252,Z3359⟩,⟨⟨(R u68 Z371 68),Z5184,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1433 96),Z5808,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R Z2661 u113 113),Z3683⟩,⟨⟨Z653,Z5309,Z653,Z653⟩,⟨(R u4 Z1828 4),(R (R Z6979 u47 47) u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2786 117),Z3880⟩,⟨⟨(R u4 Z984 4),Z5540,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2026,(R (R Z7836 u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2974 121),(R (R Z4558 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4879 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u96 Z1226 96),Z5752,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2294 u106 106),Z3430⟩,⟨⟨Z461,(R (R Z5225 u42 42) u106 106),Z461,Z461⟩,⟨(R (R u31 (R (R Z1574 u15 15) u27 27) 31) u32 32),Z5834,(R (R u31 (R (R Z1574 u15 15) u27 27) 31) u32 32),(R (R u31 (R (R Z1574 u15 15) u27 27) 31) u32 32)⟩,Z2695,Z3759⟩,⟨⟨Z773,Z5360,Z773,Z773⟩,⟨(R u68 Z1864 68),(R (R Z7166 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2834 117),(R (R Z4150 u42 42) u106 106)⟩,⟨⟨(R u53 Z1027 53),Z5562,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2059,(R u121 Z3036 121),(R (R Z4586 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4606,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),Z5568,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2065,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z5063 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1244 57),(R (R Z5757 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2320 u46 46) u61 61),Z3488⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5248 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5844,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2700,Z3776⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5373 u42 42) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 Z1887 53),(R (R Z7271 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2845 117),Z4186⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1113 94),(R (R Z5669 u42 42) u106 106),(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R u57 Z2100 57),(R Z3104 u128 128)⟩,⟨⟨(R Z279 u78 78),(R (R Z5128 u42 42) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1313 u30 30),(R (R Z5773 u42 42) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3568⟩,⟨⟨(R u4 Z560 4),(R (R Z5271 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1750,Z6733,Z1750,Z1750⟩,(R u53 Z2729 53),Z3826⟩,⟨⟨Z873,Z5395,Z873,Z873⟩,⟨(R Z1945 u46 46),(R (R Z7433 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2907 u128 128),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4838 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R (R Z5709 u42 42) u106 106),Z1158,Z1158⟩,Z2224,Z3319⟩,⟨⟨(R u4 Z341 4),Z5161,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1410,Z5790,Z1410,Z1410⟩,(R Z2610 u113 113),Z3633⟩,⟨⟨Z605,Z5291,Z605,Z605⟩,⟨Z1805,(R (R Z6838 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2759 53),Z3862⟩,⟨⟨(R u91 Z952 91),Z5524,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1984,(R (R Z7681 u64 64) u128 128),Z1984,Z1984⟩,(R u121 Z2938 121),(R (R Z4516 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),Z5730,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2274,Z3385⟩,⟨⟨(R u68 Z379 68),Z5191,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u94 Z1479 94),Z5814,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2671,Z3718⟩,⟨⟨(R u79 Z733 79),(R (R Z5330 u42 42) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1837 4),(R (R Z7067 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2807 53),Z3885⟩,⟨⟨(R u68 Z999 68),(R (R Z5545 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z2032,Z2032⟩,(R Z2998 u106 106),(R (R Z4569 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1065 117),Z5583,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2072,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z219 65),Z5079,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2347 u111 111) u125 125),Z3527⟩,⟨⟨(R Z515 u15 15),Z5256,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2706,Z3784⟩,⟨⟨(R u79 Z793 79),(R (R Z5378 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2857,Z4217⟩⟩,⟨⟨⟨Z35,(R Z4754 u78 78),Z35,Z35⟩,⟨(R u94 Z1122 94),Z5677,(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R u121 Z2126 121),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩,⟨⟨(R Z303 u15 15),Z5145,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1338,(R (R Z5777 u42 42) u106 106),Z1338,Z1338⟩,(R u110 Z2491 110),Z3585⟩,⟨⟨(R u4 Z566 4),(R (R Z5275 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1763 u106 106),(R (R Z6763 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2740 117),Z3830⟩,⟨⟨Z891,Z5406,Z891,Z891⟩,⟨(R Z1949 u46 46),(R (R Z7478 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2911 u128 128),(R (R Z4381 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4844 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1176 u95 95),(R (R Z5713 u42 42) u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R Z2238 u111 111),Z3337⟩,⟨⟨(R u4 Z351 4),Z5168,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5794,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R Z2637 u49 49),Z3651⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨Z1815,(R (R Z6873 u64 64) u128 128),Z1815,Z1815⟩,(R u53 Z2763 53),Z3873⟩,⟨⟨(R u91 Z961 91),Z5530,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2003 u47 47),(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2947 57),Z4549⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4865 u42 42) u78 78) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1212,Z5743,Z1212,Z1212⟩,Z2285,Z3417⟩,⟨⟨(R u1 Z404 1),Z5199,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5824,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,Z2680,Z3735⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5337,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u68 Z1853 68),(R (R Z7106 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53),(R Z3988 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5549 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2046,(R u57 Z3010 57),(R (R Z4577 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4640,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5653 u42 42) u106 106),Z1076,Z1076⟩,Z2078,Z3092⟩,⟨⟨Z242,Z5086,Z242,Z242⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5765 u42 42) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u110 Z2388 110),Z3534⟩,⟨⟨(R u79 Z532 79),Z5263,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1706 u113 113),Z5862,(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2715,Z3795⟩,⟨⟨(R u1 Z819 1),Z5382,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1911 117),(R (R Z7319 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2881 u64 64),Z4249⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4764 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u31 Z1134 31),Z5684,(R u31 Z1134 31),(R u31 Z1134 31)⟩,Z2191,(R u110 (R u94 Z3204 94) 110)⟩,⟨⟨(R u79 Z321 79),(R (R Z5150 u42 42) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u91 Z1387 91),(R (R Z5781 u42 42) u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2505 u111 111) u128 128),Z3594⟩,⟨⟨(R u68 Z581 68),Z5280,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1782,Z6787,Z1782,Z1782⟩,(R u117 Z2751 117),Z3835⟩,⟨⟨Z911,Z5413,Z911,Z911⟩,⟨(R u110 Z1959 110),(R (R Z7511 u64 64) u128 128),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z2921 57),Z4407⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1180 u95 95),Z5720,(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2247,Z3353⟩,⟨⟨(R u68 Z365 68),Z5174,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5801,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2649,Z3677⟩,⟨⟨(R u79 Z640 79),Z5306,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1822 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2783 117),Z3877⟩,⟨⟨(R u4 Z978 4),Z5534,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2022,(R (R Z7822 u64 64) u128 128),Z2022,Z2022⟩,(R u57 Z2953 57),(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4873 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1219 96),Z5748,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R Z2291 u106 106),Z3425⟩,⟨⟨(R u65 Z422 65),Z5206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5830,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,Z2689,Z3741⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5354,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u68 Z1860 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2821 53),(R (R (R Z4012 u42 42) u78 78) u106 106)⟩,⟨⟨(R u68 Z1015 68),Z5556,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2056,(R u121 Z3027 121),(R (R Z4582 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1100 u30 30),(R (R Z5665 u42 42) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2083,(R Z3100 u128 128)⟩,⟨⟨Z251,Z5106,Z251,Z251⟩,⟨Z1290,(R (R Z5769 u42 42) u106 106),Z1290,Z1290⟩,(R u110 (R (R Z2399 u78 78) u106 106) 110),Z3551⟩,⟨⟨(R u4 Z548 4),Z5267,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1734 u42 42),Z5868,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2721 53),Z3806⟩,⟨⟨(R u65 Z849 65),Z5388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),Z1924,Z1924⟩,Z2895,(R (R Z4276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u31 Z1143 31),Z5705,(R u31 Z1143 31),(R u31 Z1143 31)⟩,Z2213,(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128)⟩,⟨⟨Z330,(R (R Z5155 u42 42) u106 106),Z330,Z330⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5785 u42 42) u106 106),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,(R Z2585 u49 49),Z3609⟩,⟨⟨(R u68 Z589 68),Z5284,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1796,(R (R Z6817 u64 64) u128 128),Z1796,Z1796⟩,(R u53 Z2755 53),Z3858⟩,⟨⟨Z917,Z5417,Z917,Z917⟩,⟨Z1966,(R (R Z7577 u64 64) u128 128),Z1966,Z1966⟩,(R u121 Z2930 121),(R (R Z4475 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4855 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1189,Z5724,Z1189,Z1189⟩,Z2259,Z3373⟩,⟨⟨(R u68 Z372 68),Z5185,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1438 96),Z5809,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R Z2665 u113 113),Z3684⟩,⟨⟨Z654,Z5310,Z654,Z654⟩,⟨(R u4 Z1831 4),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2787 117),Z3881⟩,⟨⟨(R u4 Z986 4),Z5541,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2027 u111 111),(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2976 121),(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4894 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R (R Z5753 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2295,Z3469⟩,⟨⟨(R Z462 u42 42),Z5226,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R u31 (R (R Z1576 u15 15) u27 27) 31) u32 32),Z5835,(R (R u31 (R (R Z1576 u15 15) u27 27) 31) u32 32),(R (R u31 (R (R Z1576 u15 15) u27 27) 31) u32 32)⟩,Z2696,Z3761⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5363 u42 42) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1871,(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),Z1871,Z1871⟩,(R u117 Z2835 117),Z4166⟩,⟨⟨(R u53 Z1032 53),Z5563,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2060,(R u121 Z3037 121),(R (R Z4587 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4609,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),Z5569,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2066,Z3052⟩,⟨⟨(R u65 Z213 65),Z5064,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1245 57),(R (R Z5758 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2321 u47 47) u61 61),Z3489⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5249,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5848,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2701,Z3778⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5374 u42 42) u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u53 Z1888 53),(R (R Z7277 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2846 117),Z4211⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1116 94),(R (R Z5670 u42 42) u106 106),(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u121 Z2121 121),Z3158⟩,⟨⟨(R Z280 u78 78),Z5129,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u94 Z1319 94),(R (R Z5774 u42 42) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R Z2476 u46 46) u47 47),Z3570⟩,⟨⟨(R u4 Z561 4),(R (R Z5272 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1760 u106 106),Z6740,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2735 53),Z3827⟩,⟨⟨Z875,Z5396,Z875,Z875⟩,⟨(R Z1946 u46 46),Z7442,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2908,Z4309⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,(R (R Z5710 u42 42) u106 106),Z1161,Z1161⟩,Z2225,Z3321⟩,⟨⟨(R u4 Z345 4),Z5162,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5791,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R Z2611 u113 113),Z3635⟩,⟨⟨Z606,Z5294,Z606,Z606⟩,⟨Z1808,(R (R Z6862 u64 64) u128 128),Z1808,Z1808⟩,(R u53 Z2760 53),Z3863⟩,⟨⟨(R u91 Z954 91),Z5525,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1998 u47 47),(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2944 121),Z4520⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),Z5734,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2275,Z3386⟩,⟨⟨Z384,Z5192,Z384,Z384⟩,⟨(R u94 Z1481 94),Z5815,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2674,Z3719⟩,⟨⟨(R u79 Z736 79),Z5331,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1838 4),Z7076,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2808 53),(R (R Z3934 u42 42) u106 106)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5546 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2033,(R u57 Z3000 57),(R (R Z4570 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z5584,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2073,(R Z3075 u64 64)⟩,⟨⟨Z225,Z5080,Z225,Z225⟩,⟨(R u121 Z1271 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u110 Z2376 110),Z3528⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z5258 u42 42) u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u65 Z1692 65),Z5858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2707,Z3786⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5379 u42 42) u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u117 Z1905 117),(R (R Z7292 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2859,Z4219⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4757 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,Z5678,Z1125,Z1125⟩,(R u121 Z2128 121),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩,⟨⟨Z304,Z5147,Z304,Z304⟩,⟨(R u91 Z1370 91),(R (R Z5778 u42 42) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u110 Z2493 110),Z3586⟩,⟨⟨(R u68 Z574 68),(R (R Z5276 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1764 u106 106),Z6773,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2741 117),Z3831⟩,⟨⟨Z899,Z5408,Z899,Z899⟩,⟨(R Z1950 u46 46),(R (R Z7482 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2914 57),(R (R Z4382 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4845 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1177 u95 95),(R (R Z5714 u42 42) u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R Z2240 u111 111),Z3341⟩,⟨⟨(R u4 Z352 4),Z5169,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1424 91),Z5795,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2639 u49 49),Z3671⟩,⟨⟨(R u79 Z637 79),Z5303,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1816,(R (R Z6877 u64 64) u128 128),Z1816,Z1816⟩,(R u117 Z2780 117),Z3874⟩,⟨⟨Z966,Z5531,Z966,Z966⟩,⟨Z2010,(R (R Z7802 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2948 57),Z4550⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4866 u42 42) u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),Z5744,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2287,Z3418⟩,⟨⟨(R u65 Z415 65),Z5200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5825,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2681,Z3737⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z5338,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u68 Z1854 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2818 53),(R (R (R Z4009 u42 42) u78 78) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5550 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2052,(R u57 Z3011 57),(R (R Z4578 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5660,Z1077,Z1077⟩,Z2080,Z3094⟩,⟨⟨Z248,Z5087,Z248,Z248⟩,⟨(R u121 Z1279 121),(R (R Z5766 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u110 (R (R Z2396 u78 78) u106 106) 110),Z3540⟩,⟨⟨(R u91 Z535 91),Z5264,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1712,Z5863,Z1712,Z1712⟩,Z2716,Z3800⟩,⟨⟨(R u65 Z840 65),Z5385,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),Z7351,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2882,Z4251⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4774 u42 42) u78 78) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z5685,Z1135,Z1135⟩,Z2198,(R u31 Z3229 31)⟩,⟨⟨(R u79 Z322 79),(R (R Z5151 u42 42) u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5782 u42 42) u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2560,Z3595⟩,⟨⟨(R u68 Z583 68),Z5281,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1787,(R (R Z6792 u64 64) u128 128),Z1787,Z1787⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3837⟩,⟨⟨Z913,Z5414,Z913,Z913⟩,⟨(R u110 Z1961 110),(R (R Z7560 u64 64) u128 128),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2922 57),Z4413⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4850 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1181 u95 95),Z5721,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2248,Z3355⟩,⟨⟨(R u68 Z366 68),Z5177,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1429 91),Z5804,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2658,Z3680⟩,⟨⟨(R u79 Z641 79),Z5307,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1825 4),(R (R Z6945 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2784 117),Z3878⟩,⟨⟨(R u4 Z980 4),Z5535,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2024 u111 111),(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2955 57),(R (R Z4556 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4875 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1222 96),Z5749,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2292 u106 106),Z3427⟩,⟨⟨(R u65 Z424 65),Z5207,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5831,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,Z2693,Z3756⟩,⟨⟨Z758,Z5355,Z758,Z758⟩,⟨(R u68 Z1862 68),(R (R Z7157 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2822 53),Z4126⟩,⟨⟨(R u68 Z1016 68),Z5557,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2057,(R u121 Z3028 121),(R (R Z4583 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R Z5666 u42 42) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u57 Z2095 57),(R Z3101 u128 128)⟩,⟨⟨Z254,Z5108,Z254,Z254⟩,⟨Z1302,(R (R Z5770 u42 42) u106 106),Z1302,Z1302⟩,(R u110 (R (R Z2400 u78 78) u106 106) 110),Z3560⟩,⟨⟨(R u4 Z551 4),(R (R Z5268 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1735,Z5871,Z1735,Z1735⟩,(R u53 Z2724 53),Z3808⟩,⟨⟨(R Z859 u113 113),Z5389,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1925,(R (R Z7408 u47 47) u111 111),Z1925,Z1925⟩,Z2901,Z4297⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4817 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u31 Z1146 31),Z5706,(R u31 Z1146 31),(R u31 Z1146 31)⟩,(R Z2214 u47 47),(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z335 4),(R (R Z5156 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5786 u42 42) u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R Z2607 u113 113),Z3610⟩,⟨⟨(R u68 Z590 68),Z5288,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1797,Z6823,Z1797,Z1797⟩,(R u53 Z2756 53),Z3859⟩,⟨⟨(R Z938 u27 27),Z5521,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u110 Z1970 110),(R (R Z7617 u64 64) u128 128),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u121 Z2933 121),Z4506⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4857 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1192,Z5727,Z1192,Z1192⟩,Z2261,Z3376⟩,⟨⟨(R u68 Z373 68),Z5188,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1439 96),Z5810,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2666,Z3691⟩,⟨⟨Z657,Z5311,Z657,Z657⟩,⟨(R u4 Z1833 4),(R (R Z7036 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2788 117),Z3882⟩,⟨⟨(R u4 Z987 4),(R (R Z5542 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2028 u111 111),(R (R Z7842 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2977 121),(R (R Z4564 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4896 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1231,(R (R Z5754 u42 42) u106 106),Z1231,Z1231⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3470⟩,⟨⟨(R Z487 u78 78),Z5231,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u31 (R (R Z1578 u15 15) u27 27) 31) u32 32),Z5836,(R (R u31 (R (R Z1578 u15 15) u27 27) 31) u32 32),(R (R u31 (R (R Z1578 u15 15) u27 27) 31) u32 32)⟩,Z2697,Z3762⟩,⟨⟨(R Z780 u15 15),Z5365,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 Z1874 53),(R (R Z7172 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2836 117),Z4170⟩,⟨⟨(R u53 Z1038 53),Z5564,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2061,(R u121 (R u91 Z3038 91) 121),(R (R Z4588 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z5570,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2068,Z3072⟩,⟨⟨(R u65 Z214 65),Z5074,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1256 u27 27),(R (R Z5759 u42 42) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,(R u110 Z2328 110),Z3498⟩,⟨⟨Z493,Z5250,Z493,Z493⟩,⟨Z1659,Z5849,Z1659,Z1659⟩,Z2703,Z3780⟩,⟨⟨(R u79 Z791 79),(R (R Z5375 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 Z1891 53),(R (R Z7282 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2847 117),(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1117 94),(R (R Z5671 u42 42) u106 106),(R u94 Z1117 94),(R u94 Z1117 94)⟩,(R u121 Z2123 121),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨Z281,Z5137,Z281,Z281⟩,⟨(R u94 Z1326 94),(R (R Z5775 u42 42) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3582⟩,⟨⟨(R u4 Z563 4),(R (R Z5273 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1761,Z6742,Z1761,Z1761⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z3828⟩,⟨⟨Z882,Z5399,Z882,Z882⟩,⟨Z1947,(R (R Z7443 u64 64) u128 128),Z1947,Z1947⟩,(R Z2909 u128 128),Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4840 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1162,(R (R Z5711 u42 42) u106 106),Z1162,Z1162⟩,(R Z2236 u111 111),Z3325⟩,⟨⟨(R u4 Z346 4),Z5163,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1418 u27 27),Z5792,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R Z2634 u49 49),Z3642⟩,⟨⟨Z607,Z5295,Z607,Z607⟩,⟨Z1813,(R (R Z6868 u64 64) u128 128),Z1813,Z1813⟩,(R u53 Z2761 53),Z3866⟩,⟨⟨Z956,Z5528,Z956,Z956⟩,⟨(R Z2001 u47 47),(R (R Z7687 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),Z4535⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),Z5739,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2276,Z3390⟩,⟨⟨(R u1 Z389 1),Z5194,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5816,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2675,Z3729⟩,⟨⟨(R u79 Z742 79),Z5333,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1848 68),(R (R Z7081 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2809 53),(R (R Z3935 u42 42) u106 106)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5547 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2038,(R u57 Z3001 57),(R (R Z4574 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),Z5585,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2076,Z3076⟩,⟨⟨Z228,Z5084,Z228,Z228⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5763 u42 42) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u110 Z2377 110),Z3530⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5259,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u65 Z1694 65),Z5859,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2709,Z3787⟩,⟨⟨(R u1 Z814 1),(R (R Z5380 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z7301,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2878,Z4238⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4758 u42 42) u78 78) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z5679,Z1129,Z1129⟩,(R Z2131 u106 106),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩,⟨⟨(R u79 Z315 79),(R (R Z5148 u42 42) u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u91 Z1375 91),(R (R Z5779 u42 42) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u110 Z2495 110),Z3589⟩,⟨⟨(R u68 Z577 68),Z5277,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1765,(R (R Z6778 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2744 117),Z3832⟩,⟨⟨Z903,Z5410,Z903,Z903⟩,⟨Z1954,(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),Z1954,Z1954⟩,(R u57 Z2917 57),Z4405⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4846 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1178,(R (R Z5715 u42 42) u106 106),Z1178,Z1178⟩,(R Z2241 u111 111),Z3351⟩,⟨⟨(R u4 Z353 4),Z5170,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5797,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2645,Z3672⟩,⟨⟨(R u79 Z638 79),Z5304,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1817,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z1817,Z1817⟩,(R u117 Z2781 117),Z3875⟩,⟨⟨Z970,(R (R Z5532 u42 42) u106 106),Z970,Z970⟩,⟨Z2013,(R (R Z7811 u64 64) u128 128),Z2013,Z2013⟩,(R u57 Z2950 57),Z4551⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),Z5745,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z2289 u106 106),Z3422⟩,⟨⟨(R u65 Z418 65),Z5204,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5828,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,Z2683,Z3738⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z5339,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u68 Z1857 68),Z7126,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2819 53),(R (R (R Z4010 u42 42) u78 78) u106 106)⟩,⟨⟨(R u68 Z1012 68),Z5551,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2053,(R u57 Z3013 57),(R (R Z4580 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5663 u42 42) u106 106),Z1088,Z1088⟩,Z2081,Z3098⟩,⟨⟨Z249,Z5104,Z249,Z249⟩,⟨(R u121 Z1280 121),(R (R Z5767 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u110 (R (R Z2397 u78 78) u106 106) 110),Z3547⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5265,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1718,Z5864,Z1718,Z1718⟩,Z2717,Z3801⟩,⟨⟨(R u65 Z843 65),Z5386,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R (R Z7352 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2883 u64 64),Z4270⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4775 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u31 Z1137 31),Z5700,(R u31 Z1137 31),(R u31 Z1137 31)⟩,(R Z2210 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z323,(R (R Z5153 u42 42) u106 106),Z323,Z323⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5783 u42 42) u106 106),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R Z2581 u49 49),Z3596⟩,⟨⟨(R u68 Z586 68),Z5282,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1788,(R (R Z6803 u47 47) u111 111),Z1788,Z1788⟩,Z2753,Z3839⟩,⟨⟨Z914,Z5415,Z914,Z914⟩,⟨(R u110 Z1964 110),(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u57 Z2928 57),(R (R Z4473 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4851 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,Z5722,Z1182,Z1182⟩,Z2249,Z3357⟩,⟨⟨(R u68 Z367 68),Z5179,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1430 91),Z5807,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2660 u113 113),Z3682⟩,⟨⟨(R Z650 u78 78),Z5308,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1827 4),(R (R Z6968 u47 47) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2785 117),Z3879⟩,⟨⟨(R u4 Z982 4),Z5539,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2025 u111 111),(R (R Z7832 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2973 121),(R (R Z4557 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4878 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1223 96),Z5751,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2293,Z3428⟩,⟨⟨(R u65 Z431 65),Z5224,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1568 31),Z5833,(R u31 Z1568 31),(R u31 Z1568 31)⟩,Z2694,Z3758⟩,⟨⟨Z771,Z5359,Z771,Z771⟩,⟨(R u68 Z1863 68),(R (R Z7162 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2833 117),(R (R Z4149 u42 42) u106 106)⟩,⟨⟨Z1023,Z5558,Z1023,Z1023⟩,Z2058,(R u121 (R u91 Z3029 91) 121),(R (R Z4585 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1104 94),(R (R Z5667 u42 42) u106 106),(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u57 Z2097 57),Z3102⟩,⟨⟨(R Z275 u78 78),Z5111,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1310 u30 30),(R (R Z5771 u42 42) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2454,Z3563⟩,⟨⟨(R u4 Z554 4),(R (R Z5269 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1739,Z5872,Z1739,Z1739⟩,(R u53 Z2725 53),Z3809⟩,⟨⟨Z864,Z5393,Z864,Z864⟩,⟨Z1931,(R (R Z7410 u64 64) u128 128),Z1931,Z1931⟩,Z2904,Z4298⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4818 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,Z5707,Z1152,Z1152⟩,(R Z2215 u47 47),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩,⟨⟨(R u4 Z339 4),Z5157,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1394,(R (R Z5787 u42 42) u106 106),Z1394,Z1394⟩,(R Z2608 u113 113),Z3613⟩,⟨⟨(R u68 Z592 68),Z5289,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1802,(R (R Z6828 u64 64) u128 128),Z1802,Z1802⟩,(R u53 Z2757 53),Z3860⟩,⟨⟨Z940,(R (R Z5522 u42 42) u106 106),Z940,Z940⟩,⟨Z1973,(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),Z1973,Z1973⟩,(R u121 Z2934 121),(R (R Z4513 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1195,Z5728,Z1195,Z1195⟩,(R Z2266 u42 42),Z3382⟩,⟨⟨(R u68 Z377 68),Z5189,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,Z5812,Z1447,Z1447⟩,Z2667,Z3692⟩,⟨⟨Z663,Z5312,Z663,Z663⟩,⟨(R u4 Z1834 4),(R (R Z7052 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2789 117),Z3883⟩,⟨⟨(R u4 Z989 4),(R (R Z5543 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2029 u111 111),(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2979 121),(R (R Z4565 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4899 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R (R Z5755 u42 42) u106 106),Z1235,Z1235⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3471⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5232,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5837,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2698,Z3763⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5369,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u53 Z1879 53),(R (R Z7201 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2843 117),Z4178⟩,⟨⟨(R u117 Z1053 117),Z5565,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2062,(R u121 Z3039 121),Z4592⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21073 ok21073)
