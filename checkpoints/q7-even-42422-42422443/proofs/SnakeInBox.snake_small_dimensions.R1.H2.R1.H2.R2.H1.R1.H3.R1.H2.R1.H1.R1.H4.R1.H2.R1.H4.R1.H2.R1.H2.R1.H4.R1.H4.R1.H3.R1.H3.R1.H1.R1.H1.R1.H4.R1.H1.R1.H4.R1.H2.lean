import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s29366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060127788) (lf 8560145037491505184828) (lf 90117)) (node (lf 90673421238059478307602444) (lf 7600842279266732589100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 1026943872825851962) (lf 1679563) (lf 1679563)) (node (lf 13577312605488510992464) (lf 6789194529629104635916) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9597722763) (lf 1026922976333217797) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1144008871808729132) (lf 3959857203) (lf 3959857203)) (node (lf 1513271052884082760) (lf 1135020364117508174) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141304224719037) (lf 7674728318260832927758) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118208171532435) (lf 138553498501127) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178115550791936065562) (lf 1144009971320356910) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810637) (lf 1022418280012775438) (lf 1810637) (lf 1810637)) (node (lf 3440941) (lf 7969822184643240591382) (lf 3440941) (lf 3440941))) (node (node (lf 125906229502117) (lf 113260301500470) (lf 125906229502117) (lf 125906229502117)) (node (lf 516153) (lf 963882476215304246) (lf 516153) (lf 516153)) (node (lf 108807751456828358694338600) (lf 855785090914435128) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457383) (lf 891803991993270310) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 837765197128482862) (lf 990895278423507004) (lf 1204359)) (node (lf 8707709976289488486564) (lf 963864884029079596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1135009369001164858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023603) (lf 7674692288364302270476) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 123158993608780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 123156979695662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832672917) (lf 1035953273654001764) (lf 14832672917) (lf 14832672917)) (node (lf 141304358953151) (lf 6936669407425293664276) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10671579275) (lf 126451891093511) (lf 10671579275) (lf 10671579275)) (node (lf 499771) (lf 1008908583192444980) (lf 499771) (lf 499771)) (node (lf 140752589652176) (lf 1022431474555158548) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424567) (lf 6789194537325686030362) (lf 3424567) (lf 3424567))) (node (node (lf 783718705347707014) (lf 102265185566778) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758931139) (lf 123159664312374) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 104460249186366) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424627) (lf 8560136023695180660784) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1613957) (lf 123157383012404) (lf 891820484667686980) (lf 1613957)) (node (lf 97318524510351) (lf 9371783753541599313964) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 1135030265090900044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 936825694615896076) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 113258624057422) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 9371783754641110941742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7010591491709087449108) (lf 3383707) (lf 3383707))) (node (node (lf 499725) (lf 139646903238776) (lf 499725) (lf 499725)) (node (lf 103916399665325) (lf 9371873829932193398836) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474179749) (lf 1022435873004388378) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 1153035864151556122) (lf 3195205) (lf 3195205))) (node (node (lf 11342766245) (lf 113260301844558) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 1144039658134208566) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 1022438076188426328) (lf 7584194605) (lf 7584194605)) (node (lf 3506557) (lf 1153049059767681072) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384583) (lf 15033475126) (lf 990906273539784784) (lf 1384583)) (node (lf 62125695688749) (lf 1026943871886327852) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 963883578008715342) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500640313) (lf 1153012773601722382) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111059) (lf 1144031962022789206) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 9298122879135705120814) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 1022398488668962828) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211543) (lf 936830092662407188) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 837765198806204462) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 1135006070466281524) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805189808295) (lf 1022421580158320678) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178841) (lf 936838888755429412) (lf 3178841) (lf 3178841))) (node (node (lf 11745468587) (lf 125354929684580) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 9371864826031473524794) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 6936642381429482881036) (lf 7584211023) (lf 7584211023)) (node (lf 113260301967438) (lf 8560172056890246201400) (lf 113260301967438) (lf 113260301967438))))) (node (node (node (node (lf 90119) (lf 1026915282100977708) (lf 7674737350748855124028) (lf 90119)) (node (lf 95119232770189) (lf 783720900679024684) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 1135030263882940474) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 7674638245168773726220) (lf 974965) (lf 974965))) (node (node (lf 10403045515) (lf 1035930175722176519) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 6862999539014284247086) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322191048) (lf 123159664525398) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104127525053) (lf 1153030365788028942) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963857191877664902) (lf 125353251962980) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399648923) (lf 837768490630168628) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218701) (lf 936826794463068174) (lf 139103322218701) (lf 139103322218701)) (node (lf 3359023) (lf 7969840199041750106134) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113556504708) (lf 126454441230390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499761) (lf 112157702848566) (lf 499761) (lf 499761)) (node (lf 1049465172316979368) (lf 1022435875017654328) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391851) (lf 7674674293757002055728) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 123156980342830) (lf 140750105591868) (lf 1335443)) (node (lf 8707709976289488437388) (lf 94565516623916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9372080998813587701818) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389599349) (lf 8560136003903971360780) (lf 8389599349) (lf 8389599349))) (node (node (lf 1215997189164187654) (lf 112159112429644) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103915996995749) (lf 95665565122606) (lf 103915996995749) (lf 103915996995749)) (node (lf 134155184308372) (lf 1144039664711090276) (lf 134155184308372) (lf 134155184308372)) (node (lf 140754603131070) (lf 1153006176934510612) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 837756402512576650) (lf 1144040757645852677) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 837768494790950964) (lf 4094124077) (lf 4094124077)) (node (lf 1876195) (lf 1044959918052671508) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 1153018271965249562) (lf 3359035) (lf 3359035))) (node (node (lf 1035923583015338118) (lf 963882481047224396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369609413) (lf 1135024762163740726) (lf 15369609413) (lf 15369609413)) (node (lf 1941675) (lf 1022435875822960708) (lf 1941675) (lf 1941675)) (node (lf 3375481) (lf 855780692532379696) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 98963563118597) (lf 1153035866970128452) (lf 319495)) (node (lf 131404458762415) (lf 918828890037256236) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 9298185946023162839116) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 8560280119092047478796) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1135020364721520718) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 918829989012013102) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1135032458745413732) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 1153022669609173012) (lf 3260681) (lf 3260681))) (node (node (lf 6241624077) (lf 783720903766032428) (lf 6241624077) (lf 6241624077)) (node (lf 103916332548268) (lf 123157382823988) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003056068993060733092) (lf 1022418281489170468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 1153049058291286042) (lf 3162439) (lf 3162439))) (node (node (lf 11879653541) (lf 1035945572643422294) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 138546787516470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 140752723869788) (lf 8389501005) (lf 8389501005)) (node (lf 3408255) (lf 7969840217733447778360) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1384581) (lf 8926396470) (lf 140751447769168) (lf 1384581)) (node (lf 7583703081) (lf 1144037462198173740) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416656582) (lf 1035951073422786638) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13872496543862660726840) (lf 7305739393590442262542) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1220629) (lf 125359359058020) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 123156980236334) (lf 8120639529) (lf 8120639529)) (node (lf 1008925627905540248) (lf 1022418279878557708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326231) (lf 8560280123490093989908) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 1026916383156109358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 9372080995515052818484) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076843046387410583718) (lf 1044959919260631078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293529) (lf 8560081975002093977638) (lf 3293529) (lf 3293529))) (node (node (lf 11745452195) (lf 126454441312358) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 8486430117691059191866) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 8117234002149041668108) (lf 7449927727) (lf 7449927727)) (node (lf 126454441230341) (lf 8117504242315940200504) (lf 126454441230341) (lf 126454441230341))))) (node (node (node (node (lf 548875) (lf 94566053412869) (lf 8560181066288524214332) (lf 548875)) (node (lf 130304007577765) (lf 810742494550982700) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 1026922977675739194) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1153018271025725452) (lf 974899) (lf 974899))) (node (node (lf 13624369291) (lf 102262634921989) (lf 13624369291) (lf 13624369291)) (node (lf 837768498751226002) (lf 8412526041208705155118) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008921229322158224) (lf 1035945570093285462) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1139544861982818492) (lf 1153040261392826382) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221098) (lf 1035926877187260468) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 192422991355982) (lf 1022401787740766228) (lf 192422991355982) (lf 192422991355982)) (node (lf 3309873) (lf 7674701301061115166742) (lf 3309873) (lf 3309873))) (node (node (lf 56628540203047) (lf 139648580960310) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 963883575726948406) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 140752723574840) (lf 909421) (lf 909421)) (node (lf 3408241) (lf 1153022671488221232) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 95666438012974) (lf 7969885257028256448574) (lf 1089541)) (node (lf 34637904994343) (lf 7600896322462261133356) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 963882477960216652) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 855760901323079692) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938911371) (lf 1144026464464650316) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 7600896323561772761134) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721043) (lf 15033368688) (lf 52232775721043) (lf 52232775721043)) (node (lf 141304291885280) (lf 6789194534027151147028) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 761883) (lf 9060679792) (lf 761883) (lf 761883)) (node (lf 499765) (lf 918833287546896436) (lf 499765) (lf 499765)) (node (lf 1876069) (lf 1022424877619511318) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 1153022670011826202) (lf 3522875) (lf 3522875))) (node (node (lf 3825541159) (lf 112160790151244) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 15033303094) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859787) (lf 140752723673156) (lf 1859787) (lf 1859787)) (node (lf 3473785) (lf 8117450194722365145136) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 98964099989511) (lf 8117504250012521594950) (lf 1368199)) (node (lf 7010555477762724118670) (lf 927836088755142700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 9371981929517390020684) (lf 52232238784527) (lf 52232238784527)) (node (lf 7986798679) (lf 7674512145478718750734) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1144027563506122759) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 8486430111093989425198) (lf 34638307680279) (lf 34638307680279)) (node (lf 135254360244374) (lf 1144040757645934694) (lf 135254360244374) (lf 135254360244374)) (node (lf 3244303) (lf 8560136008302017871892) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031887) (lf 927836091842150444) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150149804) (lf 8486529193584326639668) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798918) (lf 1022431475628900388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 7674638258362913259556) (lf 3375437) (lf 3375437))) (node (node (lf 15637815465) (lf 1144031963700510806) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 1144052852273938486) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 7305550241306580729868) (lf 15906676941) (lf 15906676941)) (node (lf 102263507337223) (lf 1153024871048380472) (lf 102263507337223) (lf 102263507337223)))) (node (node (node (lf 1646737) (lf 8053506055) (lf 140753058463838) (lf 1646737)) (node (lf 797232803100295312) (lf 9298185928430976794668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416623758) (lf 1144037464479875150) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1007675) (lf 7231970431693979353102) (lf 1007675) (lf 1007675))) (node (node (lf 12147957909) (lf 15033303047) (lf 12147957909) (lf 12147957909)) (node (lf 12416614552) (lf 1026916380069101614) (lf 12416614552) (lf 12416614552)) (node (lf 14765605018) (lf 1022431474018287628) (lf 14765605018) (lf 14765605018)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 927840489888661556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015844126878) (lf 123157785034806) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755045) (lf 936845486160740400) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 7674674288259443916838) (lf 3318163) (lf 3318163))) (node (node (lf 6862972516324592599178) (lf 138549069316208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 9371873833230728282170) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 6936651388628737638412) (lf 17114718439) (lf 17114718439)) (node (lf 10604183557) (lf 1153040264211398712) (lf 10604183557) (lf 10604183557))))) (node (node (node (node (lf 1204357) (lf 1144008872278605868) (lf 8560226102284798001212) (lf 1204357)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 1035930176930496570) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023669) (lf 828739303558807564) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835723) (lf 1144016568860000314) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 837765192095285294) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832836757) (lf 1144031961552912470) (lf 14832836757) (lf 14832836757)) (node (lf 14093884496544902398014) (lf 1153049057485979662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 126451354222597) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1144013269854765108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345474257) (lf 1022418280415428628) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473717) (lf 8117504223624242528278) (lf 3473717) (lf 3473717))) (node (node (lf 88859811120685952419553286) (lf 123157785854010) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 113257214492726) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 990895278759051324) (lf 909411) (lf 909411)) (node (lf 3506545) (lf 7674692308155511570480) (lf 3506545) (lf 3506545)))) (node (node (node (lf 565253) (lf 1144009971924451374) (lf 8560226103384309628990) (lf 565253)) (node (lf 34637770711055) (lf 8486340038001930223660) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1026943874033811532) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549813) (lf 7674737324360576057356) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600770206283894702214) (lf 123159127842894) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 8486340039101441851438) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775720983) (lf 139653010145400) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249059040) (lf 8117360107336654782484) (lf 17249059040) (lf 17249059040))) (node (node (lf 6241624091) (lf 139647037456496) (lf 6241624091) (lf 6241624091)) (node (lf 1024061) (lf 1008919578308886580) (lf 1024061) (lf 1024061)) (node (lf 107598678076773038304280612) (lf 1022418280818081818) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 1153024869035114522) (lf 3473729) (lf 3473729))) (node (node (lf 7046766629) (lf 123159128031310) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 1035953265466703926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1022438075651555408) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 1153035865627951152) (lf 3391869) (lf 3391869)))) (node (node (node (lf 598057) (lf 102263507337270) (lf 990900775981645894) (lf 598057)) (node (lf 8781505959783715618958) (lf 8412679162496524402732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 1144026463994839116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783959) (lf 7674584203072756809742) (lf 17114783959) (lf 17114783959))) (node (node (lf 5570224147) (lf 117655797940229) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 9371873826633658515502) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189124053770312) (lf 138546787582064) (lf 189124053770312) (lf 189124053770312)) (node (lf 3195157) (lf 8560145015501272629268) (lf 3195157) (lf 3195157))) (node (node (lf 104464276209806) (lf 94568604172332) (lf 104464276209806) (lf 104464276209806)) (node (lf 8523341883) (lf 1035926877858742324) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 140752723410980) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 8560118002699601379364) (lf 3178833) (lf 3178833))) (node (node (lf 3154485291) (lf 15033679992) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 8486421110491804434490) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301)) (node (lf 8926461959) (lf 855785090578890808) (lf 8926461959) (lf 8926461959)))) (node (node (node (lf 7379454317793767374980) (lf 918836587491065914) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318457376912) (lf 9298194935630231552044) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434573) (lf 9298194954321929224270) (lf 62127843434573) (lf 62127843434573)) (node (lf 14020088513050675216444) (lf 1153024868229808142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1252047976952643590) (lf 15033368583) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1531963) (lf 1035923579860729902) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 1044959917515800588) (lf 8389369933) (lf 8389369933)) (node (lf 3260711) (lf 1153018271696814102) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436579) (lf 1135006072748081204) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358201) (lf 102262634922038) (lf 4228358201) (lf 4228358201)) (node (lf 66528037642341) (lf 140752723509296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457381) (lf 7969840207837843128358) (lf 3457381) (lf 3457381))) (node (node (lf 90671650296583557193433100) (lf 1144052854421438588) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 963872582355566650) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 8117261023746805940236) (lf 17114718383) (lf 17114718383)) (node (lf 138549069406332) (lf 1153049060304551992) (lf 138549069406332) (lf 138549069406332)))))) (node (node (node (node (node (lf 155653) (lf 837764097616855084) (lf 1153025970828460092) (lf 155653)) (node (lf 97318390292645) (lf 7895990184446622285868) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1035951072080609338) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 6936768482219049484300) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403029131) (lf 1026922978548154426) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 1144008871808794668) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 1144027563506466894) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304224653533) (lf 882783598598979598) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 711652314142883974) (lf 139653010202750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124557991190806554) (lf 1135002771931463726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072797) (lf 1022420479036063758) (lf 2072797) (lf 2072797)) (node (lf 3457325) (lf 828744801116946454) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 117658348077110) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516145) (lf 123158993141814) (lf 516145) (lf 516145)) (node (lf 128108608659625) (lf 1022421581366280248) (lf 128108608659625) (lf 128108608659625)) (node (lf 3539303) (lf 8117504232420335550502) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1204363) (lf 837765197262700590) (lf 8560280145480326545468) (lf 1204363)) (node (lf 8707655931444491223180) (lf 123156845477932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 1144016568390123578) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 7969840193544191967244) (lf 1859763) (lf 1859763))) (node (node (lf 918828891447050372) (lf 1026932871938015237) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447603) (lf 1026916379263418414) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443285653) (lf 125359358869604) (lf 16443285653) (lf 16443285653)) (node (lf 141304358887615) (lf 8117261028144852451348) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12550660251) (lf 1135033558256893957) (lf 12550660251) (lf 12550660251)) (node (lf 8389107771) (lf 8412553066105004310580) (lf 8389107771) (lf 8389107771)) (node (lf 140752589619408) (lf 1022435872601735188) (lf 140752589619408) (lf 140752589619408)) (node (lf 3473719) (lf 6936768489915630878746) (lf 3473719) (lf 3473719))) (node (node (lf 8486285992611741450374) (lf 1135009371282964538) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 1035945568885194806) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958125) (lf 1044959920871243838) (lf 1958125) (lf 1958125)) (node (lf 3473779) (lf 1153024870511509552) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 1026919680013271092) (lf 1153030369411907652) (lf 1105927)) (node (lf 105015240155303) (lf 1008918478260371500) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1144037464345657420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523817079) (lf 8560226075896518934540) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 113258758275150) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 7896125293534955274286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 125352379547748) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 7674674278363839266836) (lf 3178761) (lf 3178761))) (node (node (lf 761869) (lf 139647037456504) (lf 761869) (lf 761869)) (node (lf 139100906021045) (lf 963869284357554228) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 1022438072027676698) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 990876586725834778) (lf 3227973) (lf 3227973))) (node (node (lf 11879653543) (lf 1135020366399242318) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 126451354222646) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1044959922616074328) (lf 8389501029) (lf 8389501029)) (node (lf 3539325) (lf 7010609525898806263864) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646727) (lf 125351036895237) (lf 8560280156475442823248) (lf 1646727)) (node (lf 3288719401) (lf 123156845953068) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 9298122896727891165262) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466164312) (lf 6936768483318561112078) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 1144031961552699399) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 1026943872020545582) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509721) (lf 1022401787203895308) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227927) (lf 8560226080294565445652) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 918829992099020846) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 1144013269855240244) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211609) (lf 1153035864822644772) (lf 3211609) (lf 3211609))) (node (node (lf 11611234467) (lf 125354929750116) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 7896134307331279798330) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 7010429357724455305228) (lf 7584210991) (lf 7584210991)) (node (lf 117658348478550) (lf 7674737348549831868472) (lf 117658348478550) (lf 117658348478550))))) (node (node (node (node (lf 155655) (lf 1035922479140667397) (lf 7969885255928744820796) (lf 155655)) (node (lf 103915460059277) (lf 783720901215895596) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663171) (lf 1144037463137697850) (lf 1663171) (lf 1663171)) (node (lf 958563) (lf 7969786150348663422988) (lf 958563) (lf 958563))) (node (node (lf 11476787339) (lf 1035930177937129530) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 7527082325669036064814) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 123159664590934) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153060609204256988) (lf 8117504219226196017166) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 963857191810515078) (lf 125352379449349) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 927840484519755828) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 1022435872199081998) (lf 16980353229) (lf 16980353229)) (node (lf 3440943) (lf 846759199626461206) (lf 3440943) (lf 3440943))) (node (node (lf 8412526040113757855876) (lf 10604118070) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 466993) (lf 112158239719478) (lf 466993) (lf 466993)) (node (lf 1049465172316979368) (lf 1022438074040942648) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457387) (lf 8117396151526836600880) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 1026916381478387758) (lf 1153049060572987452) (lf 1597587)) (node (lf 1433647) (lf 94566053494828) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1008919579919499340) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121131109) (lf 1153024868095590412) (lf 8121131109) (lf 8121131109))) (node (node (lf 1216014781350232070) (lf 112158239719429) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103915996995733) (lf 1135002771930923054) (lf 103915996995733) (lf 103915996995733)) (node (lf 134154915709076) (lf 126458870497382) (lf 134154915709076) (lf 134154915709076)) (node (lf 140754603065534) (lf 7231862348601457147924) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 221205) (lf 1144040758115811430) (lf 221205) (lf 221205)) (node (lf 68723570860077) (lf 9297996781644673400884) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 140752723279892) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 6936804518712649908250) (lf 3391803) (lf 3391803))) (node (node (lf 1384489) (lf 123158993813580) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1144031961552699446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 1022438074846249028) (lf 1958115) (lf 1958115)) (node (lf 3408249) (lf 8560145030894435418160) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 98964972896308) (lf 1153042464039993412) (lf 581639)) (node (lf 131403519221903) (lf 1008919577772015660) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139599) (lf 1035940071998275660) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523800679) (lf 1153042460281896972) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1135020364855738446) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 918829989548884014) (lf 34638441930775) (lf 34638441930775)) (node (lf 135254427492550) (lf 1144039658134372452) (lf 135254427492550) (lf 135254427492550)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998019837231116) (lf 810742501530304556) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1135011022429913260) (lf 123157382889524) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074083391570215076) (lf 1022420480512458788) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975))) (node (node (lf 12416524453) (lf 117658348290134) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 139646433361974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 127558583386206) (lf 8389500973) (lf 8389500973)) (node (lf 3441023) (lf 8117414170323392626744) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1646725) (lf 9060614198) (lf 1153049061915164752) (lf 1646725)) (node (lf 11216124826914795126824) (lf 8486529189186280128556) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 936862535504150670) (lf 123159127654478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13872496542763149099064) (lf 7674674275065304383502) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1243022085866012676) (lf 126458870415365) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11511308765289750364200) (lf 1135030263077634094) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832722075) (lf 1022420478901846028) (lf 14832722075) (lf 14832722075)) (node (lf 3473693) (lf 1153042460818767892) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 95668115734574) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 918836583665713206) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 1022418282294476848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 1153018272770555942) (lf 3342681) (lf 3342681))) (node (node (lf 12550791339) (lf 126454441377894) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 927843785336537146) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 666609716973174796) (lf 8523735119) (lf 8523735119)) (node (lf 126454441500774) (lf 936849883871707192) (lf 126454441500774) (lf 126454441500774))))) (node (node (node (node (lf 286739) (lf 94566926450732) (lf 1153030368875036732) (lf 286739)) (node (lf 103915728511117) (lf 1008905284120641580) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688525) (lf 9298185936127558189114) (lf 51132458688525) (lf 51132458688525)) (node (lf 811091) (lf 7231952416195958210572) (lf 811091) (lf 811091))) (node (node (lf 7453250302387237781643) (lf 102263507845178) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 810743597954924590) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 9298194958719975735382) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089087) (lf 990869989656068110) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1135032459483644004) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221082) (lf 98963563135028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1576329145188270158) (lf 1022407285298987028) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3375413) (lf 1153025968278323222) (lf 3375413) (lf 3375413))) (node (node (lf 88858040197222780681601030) (lf 918836589168787514) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 123159127375926) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 1022421581634715708) (lf 893027) (lf 893027)) (node (lf 3441009) (lf 7010609521500759752752) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106501) (lf 95666438078510) (lf 8117459209618201296958) (lf 106501)) (node (lf 26941189316623) (lf 7896044227642150830124) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 963882478497087564) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852564533) (lf 7969876222341210996748) (lf 7852564533) (lf 7852564533))) (node (node (lf 113810124955787) (lf 1144026464598868044) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973625493) (lf 7896044228741662457902) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 138553498501232) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249059068) (lf 6936768486617095995412) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812111373) (lf 138547391594608) (lf 1812111373) (lf 1812111373)) (node (lf 8389107765) (lf 918833288083767348) (lf 8389107765) (lf 8389107765)) (node (lf 64328477483045) (lf 1022425977131155478) (lf 64328477483045) (lf 64328477483045)) (node (lf 3350935) (lf 7231970438291049119770) (lf 3350935) (lf 3350935))) (node (node (lf 7046766631) (lf 112160790216780) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 15033368630) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859755) (lf 1022431477910601798) (lf 1859755) (lf 1859755)) (node (lf 3187075) (lf 1153029268558086192) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 1135006071070359604) (lf 8560226107782356140102) (lf 1630343)) (node (lf 8781505959783715651750) (lf 927836089292013612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 112158240014412) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986798647) (lf 8117234003248553295886) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 123159664713814) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 927837188266770478) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1135033558257041510) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 1153024868632461332) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 123156846329900) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 1026919678603984948) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 936838890701586468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 8560081973902582349860) (lf 3457357) (lf 3457357))) (node (node (lf 15637881001) (lf 125359359246436) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 7600977394952135344186) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 7674485122781442850828) (lf 15906676909) (lf 15906676909)) (node (lf 125353386082309) (lf 7305766438277950718008) (lf 125353386082309) (lf 125353386082309)))) (node (node (node (lf 1384601) (lf 138547391594550) (lf 1384601) (lf 1384601)) (node (lf 97318457409704) (lf 9371972904725949218860) (lf 97318457409704) (lf 97318457409704)) (node (lf 1071970524325265550) (lf 1026933972255146062) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072701) (lf 7674692289463813898254) (lf 2072701) (lf 2072701))) (node (node (lf 810731505810817156) (lf 15033491568) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 1026916380605972526) (lf 101716906541208) (lf 101716906541208)) (node (lf 14765605018) (lf 1022435872064864268) (lf 14765605018) (lf 14765605018)) (node (lf 3227941) (lf 7674593214670058078230) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 123157383200820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 1026922976333217846) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642343) (lf 1022438073504071728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 139648580960368) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1008923976758116410) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 7969669056758351577100) (lf 16040911055) (lf 16040911055)) (node (lf 10604290168) (lf 990893079400251448) (lf 10604290168) (lf 10604290168))))) (node (node (node (node (lf 1335429) (lf 1144008872412823596) (lf 1153035866433257532) (lf 1335429)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 9298194943326812946490) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007267) (lf 8560117989505461846028) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1144016568994218042) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 918829986595913774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 1135024762164019286) (lf 16443449541) (lf 16443449541)) (node (lf 14093884496544365527102) (lf 7674521155976508391444) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102815008776339) (lf 126452763590758) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 7527109350565335220276) (lf 1548349) (lf 1548349)) (node (lf 141302345441489) (lf 1022420479438716948) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522869) (lf 1153035863883120662) (lf 3522869) (lf 3522869))) (node (node (lf 96218610196643) (lf 1026922980225876026) (lf 96218610196643) (lf 96218610196643)) (node (lf 11953832472922519257092) (lf 113257751363638) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909355) (lf 1022438074309378108) (lf 909355) (lf 909355)) (node (lf 3539313) (lf 7969840213335401267248) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1155205) (lf 98964972421172) (lf 1153035866567475262) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 837764096207568940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 1035951073288568908) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007269) (lf 8560181039900245147660) (lf 2007269) (lf 2007269))) (node (node (lf 7600842263877932630150) (lf 1026933971449659397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6936804533563976614036) (lf 837765195719196718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1144052858850623612) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249042656) (lf 8560081965106489327636) (lf 17249042656) (lf 17249042656))) (node (node (lf 172045) (lf 138546787581957) (lf 172045) (lf 172045)) (node (lf 68723570810925) (lf 927840486801653812) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598382910851810972958756) (lf 1022420479841370138) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522881) (lf 8117423161029972967450) (lf 3522881) (lf 3522881))) (node (node (lf 3825606697) (lf 1026933975342153806) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 125351842578486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194661) (lf 124808529166416) (lf 7584194661) (lf 7584194661)) (node (lf 3416479) (lf 1153040263674527792) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728814596) (lf 102258474139655) (lf 1153042464174211142) (lf 1188989886728814596)) (node (lf 8781505959233624260750) (lf 963864885774172204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 9372081008709192351820) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 1153011674090078222) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 117656670634070) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1008923975952810030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 139646433427568) (lf 15101272279) (lf 15101272279)) (node (lf 3277077) (lf 7674728321559367811092) (lf 3277077) (lf 3277077))) (node (node (lf 104464276177038) (lf 1135001674701570092) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228309039) (lf 1035926878395613236) (lf 4228309039) (lf 4228309039)) (node (lf 135805324288167) (lf 1022413883576811558) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 1153024869706203172) (lf 3244369) (lf 3244369))) (node (node (lf 3959791659) (lf 138553498779772) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 918836586081779770) (lf 5973286981) (lf 5973286981)) (node (lf 1135037413527748780) (lf 6051198665889813790732) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 10604290102) (lf 8560145035292481929272) (lf 10604290102) (lf 10604290102)))) (node (node (node (lf 1138699) (lf 927843786880041018) (lf 1138699) (lf 1138699)) (node (lf 97318323159184) (lf 9371981911925203976236) (lf 97318323159184) (lf 97318323159184)) (node (lf 1513254010252525640) (lf 9371981930616901648462) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 14020088513050138345532) (lf 7231979438893234110478) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10256777044238822162438) (lf 15033491576) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550665770) (lf 9298194936729743179822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843421) (lf 140752723214348) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 6936804516513626652694) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 1144013272002838580) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358193) (lf 1135009369000722486) (lf 4228358193) (lf 4228358193)) (node (lf 66527500738601) (lf 140749300523056) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359079) (lf 1153024869840420902) (lf 3359079) (lf 3359079))) (node (node (lf 90673421238059478307651620) (lf 783720896786710572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 963872582892437562) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 1153006176397639692) (lf 16040714415) (lf 16040714415)) (node (lf 783720902088310828) (lf 7305766440476973973564) (lf 783720902088310828) (lf 783720902088310828)))))) (node (node (node (node (node (lf 286725) (lf 123156846125100) (lf 882808887366418492) (lf 286725)) (node (lf 103915728511147) (lf 1008901985585709100) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 123157785477178) (lf 13893198019) (lf 13893198019)) (node (lf 111225344864161882050265136) (lf 7010555458514021908492) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11476770955) (lf 1035930175722176517) (lf 11476770955) (lf 11476770955)) (node (lf 3959840803) (lf 9372080991117006307372) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573321) (lf 9372081009808703979598) (lf 123709085573321) (lf 123709085573321)) (node (lf 141304224653501) (lf 1153029266276384782) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7895918115861830975622) (lf 1035953265466703877) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559987) (lf 1144009971320422446) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305037) (lf 1022424877082640398) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 1153022669743390742) (lf 3506477) (lf 3506477))) (node (node (lf 8412490009117514285188) (lf 15033679926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107697) (lf 1026932871938015286) (lf 4094107697) (lf 4094107697)) (node (lf 128108541542600) (lf 1022424879901212728) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260777) (lf 936839988267057190) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1335435) (lf 918829990421299246) (lf 1153042463503122492) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1026915279751790636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 1135009369001230394) (lf 114912724082885) (lf 114912724082885)) (node (lf 135256306630834) (lf 8117414146134136815628) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 918828891648401540) (lf 1026932874152804428) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 1035923578652377134) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184308420) (lf 125359358935140) (lf 134155184308420) (lf 134155184308420)) (node (lf 140754603131118) (lf 693635712783958036) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 8486340042399976734772) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 1022438071625023508) (lf 827491) (lf 827491)) (node (lf 3522871) (lf 8117360110635189665818) (lf 3522871) (lf 3522871))) (node (node (lf 1035920284480454790) (lf 1144016570537721914) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369543875) (lf 117655261069366) (lf 15369543875) (lf 15369543875)) (node (lf 1941731) (lf 1022425980218163268) (lf 1941731) (lf 1941731)) (node (lf 3539315) (lf 7674701315354766327856) (lf 3539315) (lf 3539315)))) (node (node (node (lf 122887) (lf 1026919677798285319) (lf 936856480941473860) (lf 122887)) (node (lf 131403519221927) (lf 8412634126500250615852) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 8486529206778466173004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 1153035863212032012) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940559) (lf 113257751363589) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 1008918478394589230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1135032458745348196) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 8117396136133673811988) (lf 3211529) (lf 3211529))) (node (node (lf 761917) (lf 1144052852743716988) (lf 761917) (lf 761917)) (node (lf 139100906021037) (lf 1026943872423198772) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 1044959918455324698) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 8560280126788628873242) (lf 3260741) (lf 3260741))) (node (node (lf 12416524455) (lf 1144027565653999694) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 1135033558256894006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 140752723837016) (lf 7315693645) (lf 7315693645)) (node (lf 3359103) (lf 7305757431078695960632) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1187973) (lf 125351036895239) (lf 1153042464845299792) (lf 1187973)) (node (lf 7583703087) (lf 123156846018604) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 9371909873022863589454) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543863466164280) (lf 1153018271159943182) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 125359358771205) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 1035951071275302958) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 1022407284762116108) (lf 15101272265) (lf 15101272265)) (node (lf 3277079) (lf 1153035863748902932) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 927837191353778222) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705583) (lf 1135006070466347060) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227993) (lf 6789194543922755797030) (lf 3227993) (lf 3227993))) (node (node (lf 12550774955) (lf 1135032461027147876) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1008919578711539770) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143)) (node (lf 15033680005) (lf 7969885253729721565240) (lf 15033680005) (lf 15033680005))))) (node (node (node (node (lf 155659) (lf 94565516541957) (lf 8117459208518689669180) (lf 155659)) (node (lf 103915728511141) (lf 9297942734051098345516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 8486529196882861523002) (lf 1663115) (lf 1663115)) (node (lf 958515) (lf 8117360102938608271372) (lf 958515) (lf 958515))) (node (node (lf 13624270987) (lf 102263507779642) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 7896017207143898185774) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 1135030265761988694) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153060609204256956) (lf 8560226076996030562318) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10268893333) (lf 125353252028516) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 963869282075590708) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 1044959917650018318) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457327) (lf 1153024868766679062) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 10604183606) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 1135019264605519926) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108541313192) (lf 101161714303032) (lf 128108541313192) (lf 128108541313192)) (node (lf 3285391) (lf 828759094768107568) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 1035923578652311557) (lf 882809986878046270) (lf 1597603)) (node (lf 26941189349415) (lf 1135001672419295276) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 927853681478058060) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121131061) (lf 7674701295563557027852) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961593105863866925062) (lf 112159112495180) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 1144009971319881774) (lf 99517816152213) (lf 99517816152213)) (node (lf 134155184144532) (lf 126458870562918) (lf 134155184144532) (lf 134155184144532)) (node (lf 140204243271870) (lf 8117306064141126238228) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 221197) (lf 1144040758250029158) (lf 221197) (lf 221197)) (node (lf 8389107771) (lf 9371783757939645825076) (lf 8389107771) (lf 8389107771)) (node (lf 1859779) (lf 1022418280549646358) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 7010591495007622332442) (lf 3440955) (lf 3440955))) (node (node (lf 2751782949) (lf 1026932875830526028) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 125359358771254) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 124807723860036) (lf 1958091) (lf 1958091)) (node (lf 3424633) (lf 1153025970023153712) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1171591) (lf 98964099989509) (lf 140750642462788) (lf 1171591)) (node (lf 105015105904807) (lf 8412643133699505373228) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232238784583) (lf 1035940072535146572) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523800663) (lf 140746884366348) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845489248256140) (lf 1144027563506122757) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 9371864819434403758126) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761685827734) (lf 9372081021903331885156) (lf 118761685827734) (lf 118761685827734)) (node (lf 3326217) (lf 8117414150532183326740) (lf 3326217) (lf 3326217))) (node (node (lf 87421577519247) (lf 94568603631660) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150198964) (lf 1135030263480287284) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 1022424878559035428) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 6789194542823244169252) (lf 3260743) (lf 3260743))) (node (node (lf 15637749925) (lf 117658348355670) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 138546787582006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 140753059471464) (lf 7315497005) (lf 7315497005)) (node (lf 3473791) (lf 846777891324133432) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1253521) (lf 8053506053) (lf 140752253075548) (lf 1253521)) (node (lf 97318524526761) (lf 1026915280557473836) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 123159127720014) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1024123) (lf 828740403070435342) (lf 1024123) (lf 1024123))) (node (node (lf 10268876947) (lf 15033303045) (lf 10268876947) (lf 10268876947)) (node (lf 101716906541208) (lf 1144037462332391470) (lf 101716906541208) (lf 101716906541208)) (node (lf 1802442) (lf 1022424876948422668) (lf 1802442) (lf 1802442)) (node (lf 3490077) (lf 140747421237268) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 98966650142772) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 927843783054671926) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 1022420481317765168) (lf 1908841) (lf 1908841)) (node (lf 3162463) (lf 6936804525309719674918) (lf 3162463) (lf 3162463))) (node (node (lf 12550758563) (lf 1144040759793533030) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 927843785873408058) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 8559955859918876213260) (lf 8523735087) (lf 8523735087)) (node (lf 10604290160) (lf 1153035866164822072) (lf 10604290160) (lf 10604290160))))) (node (node (node (node (lf 548883) (lf 94567060668460) (lf 8117504244514963456060) (lf 548883)) (node (lf 130304812916909) (lf 810742498443296812) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 9371972912422530613306) (lf 51132727140421) (lf 51132727140421)) (node (lf 811059) (lf 7969822179145682452492) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1135009369605242938) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 810743598491795502) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 9371981935014948159574) (lf 14832836805) (lf 14832836805)) (node (lf 14093884496544902529118) (lf 1153042460416114702) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877013) (lf 1144039658604183652) (lf 14563877013) (lf 14563877013)) (node (lf 855787295844155546) (lf 98964100005940) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890961617) (lf 1022408384810631188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 8117459187627968741398) (lf 3391797) (lf 3391797))) (node (node (lf 88859811084653856798556166) (lf 927843788423544890) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1026933971449659446) (lf 13624729795) (lf 13624729795)) (node (lf 1007725) (lf 1022424880169648188) (lf 1007725) (lf 1007725)) (node (lf 3457393) (lf 7231970450385677025328) (lf 3457393) (lf 3457393)))) (node (node (node (lf 172037) (lf 1135002772535476270) (lf 891817186132803646) (lf 172037)) (node (lf 34637904994319) (lf 1008908582655574060) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 9298122895628379537484) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549861) (lf 8560172032700990390284) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198828687) (lf 963883575726948357) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025317) (lf 1008908582789791790) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 139653010145392) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304291885280) (lf 7010555462912068419604) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 4093861909) (lf 138547525812336) (lf 4093861909) (lf 4093861909)) (node (lf 499757) (lf 9298077846437966217268) (lf 499757) (lf 499757)) (node (lf 57731139018789) (lf 1022438071759241238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 8117414153830718210074) (lf 3375425) (lf 3375425))) (node (node (lf 3288670245) (lf 1144026466142371916) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 138553498501174) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147)) (node (lf 3219847) (lf 1153030368069730352) (lf 3219847) (lf 3219847)))) (node (node (node (lf 335879) (lf 1144013270325116980) (lf 1153035867104346182) (lf 335879)) (node (lf 8781442908838841073806) (lf 9298086849239174463532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 1144026463994773580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986667575) (lf 1153002877996924942) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1026938371710943318) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 927837188803641390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189121973370952) (lf 1144040757646000230) (lf 189121973370952) (lf 189121973370952)) (node (lf 3326223) (lf 7674701299961603538964) (lf 3326223) (lf 3326223))) (node (node (lf 87421510402190) (lf 1026915283644481580) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228341815) (lf 1026919679140855860) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 1022438072698765348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490125) (lf 1153018272636338212) (lf 3490125) (lf 3490125))) (node (node (lf 8560118009301034123428) (lf 126458870874214) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286983) (lf 7896125300132025040954) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 7969633027961332547596) (lf 16980484301) (lf 16980484301)) (node (lf 126452897726469) (lf 7674701319752812838968) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 1646745) (lf 139646903238710) (lf 1646745) (lf 1646745)) (node (lf 797232803100295312) (lf 1035922479812231212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 9298185947122674466894) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347548) (lf 7969840194643703595022) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 15033368581) (lf 1237015) (lf 1237015)) (node (lf 12416516248) (lf 9371972905825460846638) (lf 12416516248) (lf 12416516248)) (node (lf 1654938) (lf 1022438071088152588) (lf 1654938) (lf 1654938)) (node (lf 3162407) (lf 1153012774138593302) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 98966650617908) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044446) (lf 1035930175722176566) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243881) (lf 1044959919931719728) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391845) (lf 1153022670817132582) (lf 3391845) (lf 3391845))) (node (node (lf 26941055082509) (lf 138549069316216) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 8412679170193105797178) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 6789095450437302304780) (lf 16040911023) (lf 16040911023)) (node (lf 10604306552) (lf 8560280143281303289912) (lf 10604306552) (lf 10604306552))))) (node (node (node (node (lf 1597573) (lf 810743599364210734) (lf 972880879913992252) (lf 1597573)) (node (lf 130304812884109) (lf 837764092583657516) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 9371981919621785370682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007219) (lf 1153022669072302092) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 927853682350473292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 927837185984872494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 1144031961552978006) (lf 14564237461) (lf 14564237461)) (node (lf 115457101795695841518534718) (lf 6493947549655459119124) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671579283) (lf 126451891093509) (lf 10671579283) (lf 10671579283)) (node (lf 4094124085) (lf 7600896326860307644468) (lf 4094124085) (lf 4094124085)) (node (lf 123709823844560) (lf 1022424877485293588) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359031) (lf 1153042460952985622) (lf 3359031) (lf 3359031))) (node (node (lf 127005338443943) (lf 1035930179480633402) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 1135020364117164086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 1044959920737026108) (lf 811051) (lf 811051)) (node (lf 3359091) (lf 8117414165925346115632) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1220741) (lf 98965106638900) (lf 8560280146579838173246) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 837764096744439852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 123158993436748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547829) (lf 1153030365653811212) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600842271574581174406) (lf 1026933973664432206) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424759972) (lf 837765196256067630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1035953266137808996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 1153018271562596372) (lf 3416479) (lf 3416479))) (node (node (lf 499733) (lf 138547391594616) (lf 499733) (lf 499733)) (node (lf 8389107765) (lf 927840487338524724) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076771388835266596) (lf 1022424877887946778) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8560181047596826542106) (lf 3547567) (lf 3547567))) (node (node (lf 7046832169) (lf 1035941174596911182) (lf 7046832169) (lf 7046832169)) (node (lf 127008023060679) (lf 125352379449398) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 1044959922079203408) (lf 8389533805) (lf 8389533805)) (node (lf 3441021) (lf 1153042462697816112) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1187975) (lf 117653515976709) (lf 140750776680518) (lf 1187975)) (node (lf 1450033) (lf 963864886311043116) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1008923978100293710) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654554501334) (lf 7305658328797149446158) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10403094675) (lf 117655797940231) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 963865985285799982) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1144052852273938544) (lf 14564384969) (lf 14564384969)) (node (lf 3326229) (lf 1153030366190682132) (lf 3326229) (lf 3326229))) (node (node (lf 855771350710796430) (lf 1144008873956327468) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 9298194940028278063156) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 1022418281623388198) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260753) (lf 7674701308757696561188) (lf 3260753) (lf 3260753))) (node (node (lf 3020251147) (lf 139653010407550) (lf 3020251147) (lf 3020251147)) (node (lf 7047028805) (lf 918836586618650682) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 6493920523659648335884) (lf 7584211047) (lf 7584211047)) (node (lf 102265185673274) (lf 1153025970560024632) (lf 102265185673274) (lf 102265185673274)))) (node (node (node (lf 1006739467) (lf 963872583899070522) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 94566053969964) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 113257751642190) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 114852565098911132447113276) (lf 1153025967741452302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1252047979033059334) (lf 138553498501125) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 94905178124558541550665754) (lf 95665565597742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 1022398488803180558) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 7305739397988488773654) (lf 3375405) (lf 3375405))) (node (node (lf 125905692598437) (lf 102265185058870) (lf 125905692598437) (lf 125905692598437)) (node (lf 516157) (lf 1144016568389681206) (lf 516157) (lf 516157)) (node (lf 66528037642313) (lf 846777891659677752) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408231) (lf 7674701309857208188966) (lf 3408231) (lf 3408231))) (node (node (lf 90673421238059478307651596) (lf 6862972516317008347180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 9298122885732774887482) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712428351662) (lf 7674584201973245181964) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 783720902222528556) (lf 7674701321951836094524) (lf 783720902222528556) (lf 783720902222528556)))))) (node (node (node (node (node (lf 548869) (lf 1026915281966759980) (lf 1153029269363392572) (lf 548869)) (node (lf 97318390292621) (lf 8412499018511429255212) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 123157785542714) (lf 1695947) (lf 1695947)) (node (lf 13577312605488510795824) (lf 7231916387398939181068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624254603) (lf 1035930177802911802) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 810743594062610478) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573265) (lf 1035951073959657558) (lf 123709085573265) (lf 123709085573265)) (node (lf 141304224522429) (lf 8117459183229922230286) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 963853893275631750) (lf 1035953267681312868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 9372080992216517935150) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980386013) (lf 1022425976594284558) (lf 16980386013) (lf 16980386013)) (node (lf 3522861) (lf 7305757412386998288406) (lf 3522861) (lf 3522861))) (node (node (lf 8412526037914533249156) (lf 125354929586230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499769) (lf 1035940071326974006) (lf 499769) (lf 499769)) (node (lf 128108541542568) (lf 1022425979412856888) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359083) (lf 6936804530807277813808) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 927837189676056622) (lf 1044938474623057980) (lf 1597579)) (node (lf 8707709974640019669132) (lf 1035922479140749356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1144016568390189114) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 846753702068322316) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1035940071326973957) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 95665028251694) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776175764) (lf 1135032465456332900) (lf 120960776175764) (lf 120960776175764)) (node (lf 1153061708850118846) (lf 8559982885914686996500) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 837768494254080052) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 124804502634516) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 8560081968405024210970) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583082487942) (lf 927853684028194892) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840344261) (lf 117655797940278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707)) (node (lf 3252619) (lf 8117423173124600873008) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 1035926877187244037) (lf 8560226106682844512324) (lf 188423)) (node (lf 105015240155279) (lf 918828889500385324) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1026932873280389196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147479) (lf 990868890144440332) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 113258624122958) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 8412634127599762243630) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 1144039658134306916) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913))) (node (node (lf 6241624085) (lf 1144052852877934716) (lf 6241624085) (lf 6241624085)) (node (lf 139100905971885) (lf 1035951071677956148) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 1153042461221421082) (lf 3342661) (lf 3342661))) (node (node (lf 15637749927) (lf 123159664902230) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 8053981238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 1044959922884509788) (lf 7315693613) (lf 7315693613)) (node (lf 3383707) (lf 7674692312553558081592) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 126450682740741) (lf 1044949469739335760) (lf 1253509)) (node (lf 7583703085) (lf 1135030262943416364) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 1026943874168029262) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872496543863466033208) (lf 6936804512115580141582) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 801725406134829203) (lf 125359359041636) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8120639541) (lf 123156980170798) (lf 8120639541) (lf 8120639541)) (node (lf 15101272217) (lf 1022408384273760268) (lf 15101272217) (lf 15101272217)) (node (lf 3293463) (lf 990873288190951444) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 123156980547630) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 1144013269855305780) (lf 69823216672815) (lf 69823216672815)) (node (lf 8781695141208057757862) (lf 936839988602601510) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277145) (lf 6936768496512700645414) (lf 3277145) (lf 3277145))) (node (node (lf 11611234443) (lf 1144039660281905252) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 8412643141396086767674) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 7674512144379207122956) (lf 7449927759) (lf 7449927759)) (node (lf 125354929872996) (lf 891813887597920312) (lf 125354929872996) (lf 125354929872996))))) (node (node (node (node (lf 286731) (lf 94566926385196) (lf 891816086621175868) (lf 286731)) (node (lf 97318390243469) (lf 9371729710346070769708) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1026922977138868282) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 792710506539778060) (lf 974947) (lf 974947))) (node (node (lf 11476885643) (lf 102263641997370) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 1008905284254859310) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 9371972927815693402198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153060609204125884) (lf 1153035863346249742) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12416393367) (lf 125352379449351) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 123157382348852) (lf 105015911211163) (lf 105015911211163)) (node (lf 192420910907470) (lf 140752723230734) (lf 192420910907470) (lf 192420910907470)) (node (lf 3522863) (lf 7305766419586253045782) (lf 3522863) (lf 3522863))) (node (node (lf 30239724216359) (lf 138549069316150) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 1144026463994478646) (lf 1597507) (lf 1597507)) (node (lf 128108407095464) (lf 1044959920468590648) (lf 128108407095464) (lf 128108407095464)) (node (lf 3375473) (lf 8560118009296671146032) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 1035923580733145134) (lf 7674737351848366751806) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 7527109346167288709164) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 1008923977966075980) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566565) (lf 8117423153333391573004) (lf 8389566565) (lf 8389566565))) (node (node (lf 1216014783430647814) (lf 1135019265209892940) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103916265447589) (lf 7527109347266800336942) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1135033564967960678) (lf 1761367) (lf 1761367)) (node (lf 141304359002337) (lf 7674593213570546450452) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 499739) (lf 8926462064) (lf 499739) (lf 499739)) (node (lf 4094074925) (lf 1008918478797242420) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 1022420479572934678) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 8117396139432208695322) (lf 3473723) (lf 3473723))) (node (node (lf 3288670247) (lf 1035940075085283404) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 126458870415414) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 1044959921273897028) (lf 1958059) (lf 1958059)) (node (lf 3449251) (lf 7674728336952530599984) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 98964972961844) (lf 1153049061109858372) (lf 1237127)) (node (lf 131404458746023) (lf 8486430109994477797420) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 9298194953222417596492) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800631) (lf 1153049057351761932) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1144027563976278094) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1008919577906233390) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254427492502) (lf 1135033558256975974) (lf 135254427492502) (lf 135254427492502)) (node (lf 3162383) (lf 846758100114833428) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031895) (lf 837764099294576684) (lf 105014032031895) (lf 105014032031895)) (node (lf 138551150198956) (lf 1144037462735044660) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 936838889090973732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 6936768495413189017636) (lf 3342663) (lf 3342663))) (node (node (lf 12416589993) (lf 1135024764445753430) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 139646433427510) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 7010402336126691033100) (lf 16980484325) (lf 16980484325)) (node (lf 3539327) (lf 8560136028093227171896) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1384593) (lf 8926462006) (lf 1153049062720471132) (lf 1384593)) (node (lf 97318524526737) (lf 1026915281094344748) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071971074416656526) (lf 1135030265225117774) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040507) (lf 1153022669206519822) (lf 1040507) (lf 1040507))) (node (node (lf 12147925139) (lf 15033475184) (lf 12147925139) (lf 12147925139)) (node (lf 12416614568) (lf 8486529190285791756334) (lf 12416614568) (lf 12416614568)) (node (lf 1802394) (lf 1022425976460066828) (lf 1802394) (lf 1802394)) (node (lf 3178789) (lf 1153049057888632852) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 837768497341087796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551768223) (lf 963872580610506806) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243941) (lf 1022424879364341808) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277151) (lf 7010591501604692099110) (lf 3277151) (lf 3277151))) (node (node (lf 12550758539) (lf 10604183664) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 9298086856935755857978) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 1153002877862707212) (lf 7449731119) (lf 7449731119)) (node (lf 10604306544) (lf 972878680890736696) (lf 10604306544) (lf 10604306544))))) (node (node (node (node (lf 1138821) (lf 1135001673023848492) (lf 936852082894962748) (lf 1138821)) (node (lf 130304007577741) (lf 810742498980167724) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1035930176393625658) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 8117396131735627300876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5167751181) (lf 1135009369739460666) (lf 5167751181) (lf 5167751181)) (node (lf 33538661720085) (lf 9371756733043346669614) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482329) (lf 1135024762163953750) (lf 16443482329) (lf 16443482329)) (node (lf 14093884496544902529086) (lf 140747018584078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 1144039658738401380) (lf 14564139161) (lf 14564139161)) (node (lf 846779546229620890) (lf 1135006070465806388) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345474265) (lf 1022413882368851988) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 1153030366324899862) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 963872585442574394) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1017924579749298371) (lf 1035941170838618166) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 892971) (lf 1022431477239513148) (lf 892971) (lf 892971)) (node (lf 3482023) (lf 7305757426680649449520) (lf 3482023) (lf 3482023)))) (node (node (node (lf 303109) (lf 1144009971790233646) (lf 8117504245614475083838) (lf 303109)) (node (lf 34637770743823) (lf 8412553061706957799468) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793800333) (lf 9371909871923351961676) (lf 121509793800333) (lf 121509793800333)) (node (lf 2072821) (lf 1153029266142167052) (lf 2072821) (lf 2072821))) (node (node (lf 6420178585566483398790) (lf 123159127826510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 8412553062806469427246) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 138553498501240) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304291885280) (lf 7674638249566820237332) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 6241345557) (lf 139646903238768) (lf 6241345557) (lf 6241345557)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076773038304280644) (lf 1044959918186889238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 8560136011600552755226) (lf 3408193) (lf 3408193))) (node (node (lf 3825541157) (lf 963883580558852174) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 139653010145334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986468854513834) (lf 1022435876628267088) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3375485) (lf 8117504237917893689392) (lf 3375485) (lf 3375485)))) (node (node (node (lf 598023) (lf 1144013270459334708) (lf 8117540278809540624454) (lf 598023)) (node (lf 8781505959783715651726) (lf 9371873825534146887724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364581849158054887438) (lf 1135019264605880396) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114783975) (lf 1153003977508569102) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422740499) (lf 117656670568534) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 9298086850338686091310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510664) (lf 9372081023002843512934) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178773) (lf 8117423157731438084116) (lf 3178773) (lf 3178773))) (node (node (lf 104464276209814) (lf 94568604106796) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341807) (lf 9371972909123995729972) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 1044959919126413348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457359) (lf 6936804524210208047140) (lf 3457359) (lf 3457359))) (node (node (lf 1400875) (lf 15033679984) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1008918479199895610) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 639588119208902668) (lf 16980484269) (lf 16980484269)) (node (lf 9060679685) (lf 8117423177522647384120) (lf 9060679685) (lf 9060679685)))) (node (node (node (lf 1646761) (lf 139647037456438) (lf 1646761) (lf 1646761)) (node (lf 97318457409680) (lf 1035922480349102124) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523156041) (lf 1035941172046774350) (lf 44535523156041) (lf 44535523156041)) (node (lf 14020088513050675347516) (lf 8560136005003482988558) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1252030384766599174) (lf 15033475192) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101716906541208) (lf 1035923579323858990) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810525) (lf 124803965763596) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 6936768487716607623190) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 98966650683444) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650795946142) (lf 102262098051126) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500754985) (lf 140749300326448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 7674692302657953431590) (lf 3424613) (lf 3424613))) (node (node (lf 33538124849165) (lf 139648580960376) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 8486466146488078221370) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 6936669403027247153164) (lf 17114718415) (lf 17114718415)) (node (lf 138549069389948) (lf 1153042463234687032) (lf 138549069389948) (lf 138549069389948))))) (node (node (node (node (lf 1138823) (lf 95666437537838) (lf 1153040264479834172) (lf 1138823)) (node (lf 6936768500368374268044) (lf 927836086473244716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 102262635364410) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023651) (lf 7305757406889440149516) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 963882479369502796) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 963865983540707374) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443449493) (lf 9372081014206750490710) (lf 16443449493) (lf 16443449493)) (node (lf 141304358953199) (lf 6789095454835348815892) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 102815008776331) (lf 126452763656294) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124077) (lf 7896044232040197341236) (lf 4094124077) (lf 4094124077)) (node (lf 140752589652184) (lf 1022425976996937748) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408183) (lf 1153049058022850582) (lf 3408183) (lf 3408183))) (node (node (lf 127005338427555) (lf 102265185501242) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512800755716) (lf 1144027563506122806) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 1022424880303865918) (lf 614443) (lf 614443)) (node (lf 3391859) (lf 846773493277622320) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1351813) (lf 123157382996020) (lf 7674737355146901635140) (lf 1351813)) (node (lf 105015240155307) (lf 9297996777246626889772) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 123158993502284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007221) (lf 8117504218126684389388) (lf 2007221) (lf 2007221))) (node (node (lf 7600842271574514024582) (lf 1035941170838618117) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759956) (lf 9297996778346138517550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470487) (lf 9298194966416557129828) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 6936804515414115024916) (lf 3547567) (lf 3547567))) (node (node (lf 761877) (lf 139646433427461) (lf 761877) (lf 761877)) (node (lf 8389107757) (lf 9298086853637220974644) (lf 8389107757) (lf 8389107757)) (node (lf 134705812644005) (lf 1022425977399590938) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178821) (lf 8560226083593100328986) (lf 3178821) (lf 3178821))) (node (node (lf 7046897705) (lf 113260301779022) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 1135032458745249846) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194637) (lf 140752723771472) (lf 7584194637) (lf 7584194637)) (node (lf 3473789) (lf 140749300285488) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1253511) (lf 117653515976711) (lf 1153049061244076102) (lf 1253511)) (node (lf 3288719405) (lf 9371909854331165917228) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 8486466157483194499150) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077785) (lf 7674593210272011567118) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 1144031961552699397) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 963865985822670894) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 1144052852273938552) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 8117504222524730900500) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 95668115259438) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 98964100481076) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 1022420480646676518) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 7674728330355460833316) (lf 3342673) (lf 3342673))) (node (node (lf 3959808043) (lf 1035953269224816740) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 9298077849736501100602) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 6789068428839538032652) (lf 8523751535) (lf 8523751535)) (node (lf 112160790339660) (lf 7674728341350577111096) (lf 112160790339660) (lf 112160790339660)))) (node (node (node (lf 1812062219) (lf 123157785665594) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 1135001672419770412) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884099144) (lf 1135020364117442638) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141304224719085) (lf 7305793436785970806798) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171548823) (lf 138553498574972) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 1135002771931398190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 1022401787338113038) (lf 16980386013) (lf 16980386013)) (node (lf 3391789) (lf 7674674279463350894614) (lf 3391789) (lf 3391789))) (node (node (lf 125906229469349) (lf 112160789856310) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325425) (lf 927853678659469366) (lf 4228325425) (lf 4228325425)) (node (lf 66528037642281) (lf 1022420481854636088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424615) (lf 1153025969352065062) (lf 3424615) (lf 3424615))) (node (node (lf 90673421238057828838834188) (lf 7527055302971760164908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 9371909862027747311674) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 7969741114352389636108) (lf 62129454063665) (lf 62129454063665)) (node (lf 810742499852582956) (lf 8117423179721670639676) (lf 810742499852582956) (lf 810742499852582956)))))))
set_option maxRecDepth 524288 in
private def p29366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c228efc1ad1ad137b601e803b008237b429a8de4a3bb123c39a51db83b208ea8ecc7970ef1475e2f285508d8f1e9c363805aa3ab11fc8d9d1b300b5474e3bb87af0f7947460878078a39f090c0d151cd898a056a8e5c7610dbf1ecc36f479f8f761e7c30b46d98f6a1b628e4c0d101f1471e0888102a38b0f2423951c385020a0c58b51c185ae1f2c390c7af0e4128661988335143146fe31987a18f5e1e8430b47158f761c528dec6d10ecb1e9c3b246cf8f661b3a8ddc7810e5d46e647388e900f146de26c86c980b61b243b351b3a3661b1a8dac76523671e9c3ad51b1809a096a379c7a70de5245e48a891700f146be0628078a0fb41f41c651a9822e01e28d1c393094944462e583370cf54416147828d228d1a9e2fc86a6965319c41b191628f8b140c87c47b98f8a1ee459447c58f8a2d94841c5a720e91cc639e87308f8b420c5b391a923461edc3e387c5220a2d7c2ef9110a35b1c8c3c0c7970f01440e3388363220546ae3e287290d2f19bc34b861105f5444633791110d2d46a627b915b8b4e13b2841d08312ed44ee24787b6a10716e42d485a3162a456c8d187bf0f6e1e5c3e387810f2a1ca419690830b3616740ed81df142e2a542e9836f16aa2d7c35686410cae2d6c89d856f031a180c8d3c25d04a5420e33885a72106046427a51a58ce20d5488151a38ce216e433a867b0c5e0cac5aa85d3142d468603b827aa33f44dc2db51098a4e44228cec64b0bca1a528cdc0c3017146662d884f2a32f0ed42a851958ade180a8c9c1cf05ed45368c7831709e60a348a651918d92016a8c7c5b509e546360e6858ca317136c267515d86d61aaa360c6c10df91e2e2ef86948b431e2c2d047b9a2ba1ee28c4c6590d49461e2da84f4a30b0c648c1c28d051e45268a484f4a30316d4276517f8bae41e28bec40109d91ee68a08b4a8d7b1af43dc517b89fe13ba8bcc4790c0d45de0f585b6a2eb07ac1b585f90d5a188418c5173816a11ba8b8c3a9087945be0f5836b0bf20c448b6c6210d5945ae20684f48d3719bc34d516983de049c18b5167880241d28b2c7b90f761cda8b1c64f0d31042e070810aa2c3048c277515f8c6e12a213bc36d0d5909ce13b806f04e545760918976a2b713dc276840109f22cca8acc5ad2225455e2f6866f0c9e0d9c34b51558cde192c2f286968aab149c2aa51538a5617cc1e1865b0ad51a9e1b586a6a2a3071c0e08544a29f14ac29781a28f0f1b043c385a0a29b0a3c8a4c40d2291452e04881252293102c017514788060ffc0175145868a175c11051438246450627d84eea27f090c13c513d84ce180a89dc56f0aa544e63bf87caa26f14b4297802ea26b13f42795133880213d2898c401222544be326850d0d2944b63df87538f2e1d4a895c5c108f20fec04b8420a253180c893c7b90f761e42892d07b0f1d448e2e0910b0c061c243e3878ea1b3176486c51218bbe447e3378696a23b099c303511b8a5218d42e78544a23305940d45117816a07ac1b48256a22b07ac12b5113824613d2888c36316291c3e87b87c48d7f1afc387510f870a0b52385c70b0eff1ebc3bf510d83be08ea885c1d904c208ea178c2f10b4144261da8554a20f031c13c51058c9e2c52881c28305f544062cb859f0c0e08bc22c50ff89fe13b234ac66f0d2943f627b84eca1f7141c87cc6370d1543de3e387b68e1b1e5c38650f5834217d40d2472780b61c9c364c78d0d91155e1c983c6848b01442ab824503450b1601f81c102c2061a15dc2bb0c3a0b12879c0510386090c0d0409d8076084c04e50f181be1892877c287062143b61f3845f091943ae31084caa1d300f40898078a1cf15741f590c68abf14ac2af85b6a1cb05840c250e3857e0aec31e81cd0b15438631f82bea1bf014c1ca83fd07894376294852d0755436e0e181c1044143660f285b6a1af045c1fb90d2a1ab00ec10d84350141431e02890c6a1a701440e28078a1a3037407950cf86e217e41ba50cd81ba044c07950cba16e027c864c1e10bb210042db50c7834a00b41e450c580a60fac03c50c3807642fa860c52b0cae189285fc0dd056603ca85ed0b7013e42ee2ec8220a1730c1c09450b780760272378c7b50de142d60e0805102c20692004c0510386069a000c0110012000402d83b70d861d263d98748a167173c31a868ca163164c33e90af8f6e1b04394879d05f6167430b45938b26165c30b82fb0f421ebc39650ad89f64262855c50309dd42a608e8121005d429e20583c6891f1f1c39443038cde0a0c3278303212a1a5a244c48900e2123a852c40720e9428e0c08222a14319bc1b285ed03be1a6c84a82fea11b149431985c72119427e14382c28a8714a42a1509d8b521a4239dc6bf0e75426e33d859705f5426620384eca12f0604848c5290752152a845c6310b960cec33b472b8cde424436087b721161cac35e87c90d321a6c30485910ced422e17e860d211542563e490938f761caa848c66f0e521f1417e86110d31423e14082faa11b05b429e508b85fe165c33b508987e21632843c1230f13101c27a42f18f761e22177c2f100e60bba842c6290b9219da841c2830601420631682e70ccd41fe12f85ed06be0e3434b907d8e6a41ee3e387c4a0f318dc3485077872a0f3283ac50309d941ce036807304f5161e0ef81db141516162c280770b0d) (ReplayFast.packedGroup 6 0x892953c28305f94a960888108a54707140d352a18ada15128cfc127024a0c3c8cf529f80e20eaa94ec6a10c494a6e070810300ea01b4246851ca53312a4253863b07554a5e12f838ca52b0ce433d529380da124a948c6590d594a3e0c0928d8ba6152a945c3430d214a2618f81db05fd4a1e3b8872ca50b07941885283850e189223ed1b308f94a063e486bd0ce949fe2e1862f0ce949f60f290eea4f7021485b5279a1061a2a93bc175044113f620084fca4eb0f0c2345273a0ea169c3e252718cae17c4352526f8b960cdc33b526d8e1e19da935c5f50ac549a60b18182a4cf0e4c1e252658cee498e89d82fca4c31424915525f8be2195c1f483f70ac549762f886570ad6158c92dc1c70b1d49660e381a0a4af044c17652558c32132a929c33d0cf949461cd873300b5493e2e786350d1549363b987a8874f17441d38542a4970b7415e52338b9e48ca924c089016d491e35e87aaa48b074c2c452438c5615c4332524183a6163291fc11301e548f60f58310a477022405f5239a1e203ca91bc5010752129291ac63b0a8548ce31a8542a46314141d484db0c7612928b8c48307fa17442829170a45f13fc345522d8ba245c2915c5d50d15466e044919aa453022405c522789060ff42345225838e094a911c4010a0213b2910c5f92311487e2fc86aaa3f7172433a51d78ba218ec1d48542a39f077c8e750ff880e43fa8e7c32d0cfa44ec17f51c98bee46228cbc5d50a161a2a8b1c5ad0d49448e27d84eca22307442c4510b81c2040a880c1d10b19432e06180bc88d716b423550bf87260f2285ec5f70d4942e6025921ea16317bc880509b8cda42c2847c66d2135102600f8408a0ff098489147c78076432a2cac03b2179164e2ca85928f7719bc83f47b58ca2465a181c36306051ece09f91fa8f5f04f48f747ad8ce2423a3d3c04723911e9629391d68f4701448e747978cda44423cac5e322151e3633791628f0b044c85f477b810642e217fc67105fd14de29285368aa3149c2a84171806e05c20b9c03702e505be01b816e873700e41cd439d80720e7207dc04701f503e602380f881fb011c07e40f7808e03da075c03501d502a602280a8815b011405640ab808a02aa057c045015d06560248194832f01240cb41938092064a1cfc039073d066602481988773012c1dc43b780960eda1ddc04b07751a6633786988aa7149c2a946ff8f761bfa3bac7bb0ee91b363e386cc8ee71f1c3bd471d8f8e1c723a2c78d0e891be63c686f88ebb1e343c246d38f1a1b4a3a6c78d0eb91d2e3c6874c8e871e9c3a146f78f4e1bda371c7a70dc51cf63d3874a8e4b1cf4392471b8e7a1c6a383c73d0e0d1d563b987548ddb1dcc37645a18f2e16823bbc7970f291dc63d787ac8e2f1ebc38b47478f5e1dda399c7330e8d1dae399876a8ebf1ccc3af474f8e661d3a388c7710e211bee3b886fa8e831ed43a0476d8f661db237ac7b30de9185e3d286168f3b1e8c30b46cd8f3a185a02dc6cd00b51b2e365805a8d8b1b1402d46c38d86016a17dc67105f50bf633882fc860319c418046758cda19d233ec66d0cf919ee336867aa10b19b4842469d8cde1a7229cc5250a7114ee292853a8a7b149429e50a780a6429a907c053241d4836026920ca38f013c8e3519b809a466a8aec5f922b944660289118848b070c12250f580a243d204ec0c70139454629491508aaf014c2ab514583ca451288bc5fb222d042e027810aa25f17ac89750e583824392866c03d2199439e0e390e6a1a300f486850d581924352861c1132185068602881a0834701440d141a580a206920d4c05103510f2602983c8879b014c1e643c780a60f1a1e2c05307890f2e02983caa0ef014c83b41a780a2069a0c2c03f0309028e01d80a2813f00ec04f41698a5e05a21cbc52d072d03ce01e80f28177013405d40bf809a02fa2b5c52b0ad504160278104820f013c0834109809e042205ec04d017902de02680b68173013405c40a180760282052c03b0149040e02781028a8b14a42a245498a5215222b4c52b0ad1159e29585668acb14ac2b245638a56158a0c1c03f0305062e01f818a830f00fc0c34189807e06221d5c0410755422e336908a8a8f14a42a3454b8a52152a8a7c051229d437602090dc89fb13f4276521f87a6475290ec08d0b6d486e7e08fbb0cc23e4253fca7f04ca099c5064a7f95fe097c53f5219879214b431252178b66189290ac5b30b62024c89b52139ece3e1c1668ef6a4233f441c58fa2a41f116c853520d811a02e2905c04d00a20952904c9c30a1a273a903c5c702da07ea902c0530999480e637850d191948068e2838b23ff3ca48fec12d1c214716764812b1e6110260138409238938be717813b1dad47ee095813b1bf147e608b82ec9c8f391c09f81431bd5391e773813b1c8d47d629385e90ca647d28fbc1df21ef0d9487b51f58322154a87bc5ed0e5319b487b46c18d821ca28f9c62f0b8619de33686768e071e5c38151f183be469233cc66d0cf1423e0ef908ea35708142db50f78cee43dc8d547578f2e1d5a8f7c12b027637da8f6c7c30e760e328f2c16d23c947ae140829aa3d30a44312477985361c663bc87970e31479e0ed831f2349479631985250b8e097c0ec832f0a7207ec3bb87af0e01476e12f91daa3c709fc16f82d4a3c31c3439747098f8e)) (q (ReplayFast.packedGroup 6 0x198442882951caa39f606d80f28fb304648a0400b9a1e012c744863f001639f49f7400b809239840258e8900161f640878111218e39bc748855d0cc23a62005c29300161f6407893151caa1d8c36c80ea8fb31f6431f80491cc2012c7448d0f27e94c5602b811109b23a4226bc04b1d12015c25784c509ae3a423ecc7d900963a241f483e526291f6603a863f00963a2468780db0fb239bc15393f08fb3012c74483e900ee01d4038863f0fb14fde3308535121d211614a853510894fd6083802b270a15841e453f3880e11ba3ecc0491cc2012c7448d0f0fb20694014816527e34fbc08347d99d220124730804b1d12013c687855d0ac23a649c28661020e1f641de8078a7df13243124e7d809239849f781651cfa4c247374e7d87160e0473290f31cf94fbe0e181c51cca0e2c73750c780ea01cc86353ed838a06929f5c0db27d3043408353e7821a043c72a82951cdd4f960b08182a32f18dc8cb53e3818e42da0f6c28d03da0c4292cc56b24b2158a9f0c54b039a150a9efc11521a114de3158536a7bb013c026815ca7b7048c8c19112a7b3461c18b5135880244d2956c35d0f1a0b9495687caa7af193c88f53d5850e4b7a9e9c52b0cb64b7a9e8c4ab086e12a29e7d26d0d291ed629387b4a79b17dc13b53cba4de449c89e53c98cea491c33153c78ee61eda9e2c4fb0d754f0e3df87770c014f061e1865b09954efe2b68600a227444c09185b506314ef62bc8662a777142c83c53b98e621f3c88f50918c7642429dbc35d223d4ed6331924d0aa14ece2819078a763447c2cd82faa75f19949d6c7710f254eae13381faa3d70b9c8f553a98cb6158a89ec5c122794e9e27185228827104c0fe53a5a5fe447a0c5c1cd03154e8e13f86cca743177c1ac932aa73f0ed4897850d0f9a1d5c22a539d8b7e18029cdc2e506aa479c8eed1dd07191e663aa8798a733099c1c652af823213ba925c56d04ba180a8b4c6af21f5425e2ec909695c71004563c40b075525a64b4833923e52a2e3e687cb23b21dc429c866502d6492a4b4c33912d127fe31082bc92d325a42de867b0cee13e4314863113fe2a2a547d38f0f9927fe4ff8ac703e62a3c56549ff8ce60d3c1398ac715c62a3c4ff4ae38ce61a4c13386b31f4525a62de8ae3063619ec33b84f709f2189c3188a8b22d245844b45169a2c2258c1d485d10a960adc2564ae38b7a4e5c27b84f9067219dc31386290c622a2c5638acb050e0ea42e892af080245a4222843d019242da563cae309fa2b1a547c5d10c7a0ea427e92af14092a2e54784fd15154e5e2de9294a72b150425553938302174c1105319a6321f2a3bac5790a721dd433245378af214da3bac7750f554b768ec92dca7231c1c3cd538f8eee180a9c6c631064e19da9c5c3230cf54ad62e992b4a71313dc84c52f58912124c0628472a1bf0f241e290df25e94e1e083938581c618929c1c081018242dc04f932d016e0ff42fd935ca7031d3c36a537f8bea094a223c0d101d510fe22385a7087d4df621d842b0b6d4dee2e98544a6f3043c0e282f2a6ef00cc36153758ab2130c1e4537387ee16329b8c63d0a951c461c8839a88e301b404f446b88d611c2365c5f10d5909ae365871104d54d061af835706b62df2377d3410ddd4d9e9b3858ca6df032c249536d80da13a29b5c43309254da603b936780e613a2975c07325d54d9607b801303254d8e30c84a8a6c317e41b786aaa6bf168c2d68442a6bb1764966535b822e0bd28e3c0e1238d4d6624c8ebca25316f4894535787ae1b1a9aac07704f14d4e2de8631066619da9a8c5a70b6a08829a7c5d70c721a4221ac427086a16da9a6c43509194d2e0db8037008e46429a4c1d325b14d1e24d8624a68b1004221479d8f021e729a1c28b05e54d0637a8194a67f0394312533d855a03ca15cc1cd005243c415c933b8a7e061a99cc1c103414cde2a0858ea66b131408353338ab2162a998c55d0b191dbe369876ea65f020c04f532d8102030405c4697a0f6123c34b532b8ce24ca42d0872f0f9a1a5a994c60f0c2a4c9e88f9325a12a0bea991c0c9013d4c860e48186a25344a433a531f8396061298ec27f05be0a6a98dd31101aa1b4437180f8a6331dc4332531782a213d298ac63f09554c4e08982b105ed4c4603f80aaa61f0f7c6de530d82260b0a985c07500ee0bd2982c06f26094c2608782f4a60f039c017530580da0bd2981c07505e942fe1f290bea603192c8aa924325ff1dc43e5416f82be05ba97ec20f03094bee387867aa5f31c3c33c52f78db21b8297ac5f30b6d4bce38b829ca5e318a433c52ef8c4e19e2976c281063a0bf2975c06d04f14ba62f68ae68d33190c34c5217a42e0c42973c5c90cf54b960708104a5c709fc16b52e18b5e0c6296fc63f0c494b760b58538a5b717cc32d83c30ac54b661fb858ea5af0c9c3d652d58c8a1e82969c59706014b460f08256a59f18f431252cd83c216da965c16d0535291e2e48a46a59317e41b586aca58f0a1c90b90eea58b0b9433352c386121892960c52b0cb6189293ac3fd0be649d295fc63d0a854af62e48c3ca577020401752538c62494a95cc64f0c92336a95bc10d02054ad60c08544a567064411d4a478b96291a8d6c653032247d48d682d4a56315b42b250978c76425a957c1810a954ab63b88666a5571b1c36852a98b6a) (ReplayFast.packedGroup 6 0x15042c546dd819e03ac36d87450a7e3bdc02c81ab07221b741ce8f9b0a62045ca4083f723f2162c9a193d2a90f156c0d246dd897a016422386dd0ed61352a42c55d0349520e25c8f9ea903045c1fb947f8e8613a29c2c437013d14fea3f81ab005235b40d881b7037e3d9c7a78fa1034a156c9c2863f0a7d51fe7c3810f03560bd2a3ec09f1c05144622880ab0ede1442a3dc659289d51e620c84171f3a12547ca547780fa02aaa3ac3e907891d0e7cf874309f63e72a39c0e1020d51c604080c1013d51be996836928311d0e3a181430262380c7918759a4464cba3a1c743018251aa3a1ce6328d603247cc8451027e3acc24e8f9507b2105423d875b0eb21d0c367839b002202aaa36c0db020d51ae0a18e02a8d317dc355546783a60bda2cac0830b294d5e0259356a8cb0064010807882c7058c14842b5802e007c03c42a5856a0a94312546387a6113423d479f8f3e1df42aa525180960e4492854618be6159291fc2b1247d517e15890cca8bb021404385b6a8b715041d5545988a202aa9f2c239015107060e093e4a8af113c055545582a24922a29c6370d1d4b9608892e488c7030485b445d88ba118c2db545187e6146c249544f8bee1ab2a19c46b07fa11a49af85fb28651eb618e83570f5951361b781a0a69f18a433b4e6186b2076c34b473f8c9e0d7416f907d223d119e1a3934e88cb17dc73086aa8497119423385b68483090412585b68e230f3c038873f0e22103c04f5331897a03e2100c07300ea4cc20fcc1f90b2e080299bc3f1266d14fe29f82c4a897009c05d5449835a057c0b954478e96464400383b68117022c12080baa88b00e41ed9190a88701fc05447af8f5e37640978de0a883088411380c7013d34de25e8d36a87f022489b543d9b3a04bc6a2543b81a203daa1cc56f189950ae294852b16a22d542b98b52a3bf50ac6d783d91b79351e6a391df1aad50de14b816ea86b0304a19c081016d50c601f803b044d50bea178d7f071235aaa17c387071635b2990c5290a5e4c82651c36f0d592d6e6518b5aa60714ac29481d32606162aa16c433013d1d762eb875d27654c36177930d05e9351e0dc81b31a8d50ae1f083dd1b4d50a697f9154a84f0bd408b84aaa84b044c17a54238c3612aaa10c0c3048e09e2a07d40f19d604ec68d540f827a503aa0fc01f00ba027aa0ec2b31081506e0e782f4a833020405d5417a1b60692a07c14119c150369d686029ab7356c6ba81af1ad1356e0de81b31ab54de637280f8a62704ac69e52d38b421cbc180522f80de431e03682f69cfb01d403b82f69b8b17fc6b9475d8eba186c2eb9379245d370607c8d8ba3961352651c56f16bd2d1e0868e7c91d30b94587475d868e0bbc3ae48418a5214bc863475d8eba210447483470a56362c3438dc50932328c5a382e719d204ec68c4ca38a52328a6c5cce31b16050c679866119d1362e6c586611b812106474940b0eba0d1c2eb92d32626363c1738dcd108220fc3438d0ea627073c98982f700ea045ca07868728125032969c5b30a5214bc11190c726d523a6a05875d068e084c17788e8968b328c5a28ca0994715c42b98ca29cdf123c38948e98a5639bc9b5868725a623a42b88b458af232aa474c529168a23a4173813f026234644288d38a82b10f4a09c023013d34ce02580471a6550461c58d6ea81b186c25284ab0d0e4c4ca06540f8c3612a2a06cdcd1b8b37143308d90a81714a42958584a813465c86e51118a5214ac92291111cdd501e216940587da0eaaa01c2df16f1214601e8850a8030fcc9b68490a7ff016c399839ea7fb0fb4064843109254fee3e493f9a1260bf29f3cdc7026204fc6878d451a52017c86853798d0e211267ad37919ea04ec6925379827e050c6704e5b86b2396a9b5cd8f071635d298acd490a6a3612969cd8b071635ca671cce319ea04ec0968d2527be350a671c143026204fc67193df19c104de09b829c9a1f371c0988d0ea56b03249b54e9182423a42863c1cb030d3a4608e91369cdf36441c58d789cc305442394e5b86ba2dc272bc1191cab16c427a4d0f9a8a371c09f81431a5233e4428c0dd010644da422c5b109d91d76658861f0b5616c43ae86a50d0e13b23aec52b0a5216146568ca50ade1ae46e646c986aa2eca2c0c7bf0f6e1ddc24792d30c01135e31a86908947177c321911e80af18f495a400b808e002c72b40558d921352005cd0f009239840258e89218e1584251938500164cd4748400b908a14c400580491cc24de47378d0f00963a24863856109464e142ae8e990a9a015c02a86610b021d743b384d7262a041a422c00b009239849bc8e6f1a1e012c74490c70ac2128c9c2855d1d320b1472d88451d22198442893e7052a03cc72a53f782ca0a42422c0491cc2343c0258e89218e158425193852669128e0258e8900923984863855d1d3215840058d0f0c3a18ec9bc82c51cde396c2518e91268e127c74288451ca94fd616293e527e3174c2a150c7809239840258e891a1e4fc40d2802902ca4fd49f790c7020d4fd60258e89009239849f881a500524cd474890b51cb6002c31d93791cde128c74c83eb0b15128e31d93f70cc23a1442884a3052a395299ac11126694fc60248e61216a396c0258e8900ee01cc9f88e91098a0f240158106a7e3012473081c51cde071c74c80730016))) (q (q (ReplayFast.packedGroup 6 0x2ba3a2c4a7094a18fc868425980e24db2128c2590b5e094211ec5e30479135e2e784d68e8743bc31c909c88e311c421e473382ee05a2373c083216d1b6e31493ce812702640f380928ab3077c181453fa40632ea238c5d9216e10fa15cc16d1e9d08a69e980f280531864255402180423bdc06d8228804300a40108077095e01cc15c947f1f350e6e1e2946107910ae6a4180288333161407dc5d1212100a602382b9019e00ac0148f2301ca0374759803501f63e6436d919126f103ee0148f2301ba11c2076c03907b24642014c0cf01f21b94023802100de0ae4011802b025604b40988eb31c063e7406f853f013e3e5421980391f321b6c8c8402181f6037479180291f3203b47cd8021019204b470140ed8ab20e6c73180fb01b63bdc06e8f23008e0ae4067802b01da3e5c0988f9d09423e5401c83db288a1b0c37286cf033103b60148f9901f6036c77b80470572033c99883d50dca4644a2280331f2a380c06480ec8ab300a47cc80fb01b63bdc02382b9019e0f9c1f983ed1f2e3e6c7ca9331288a1b921cdc0291f3203ec6b680c501da3e540108f9b0dce380c2ac86e10e821ccc7cb839128e20f6c207839a8e670314011802b07ce1184a3883c72832109c2fa935d216d156607d80291f3203140108f9b01b6156477b46e781f603740968f228043008400c811507e601e2076c0291f3203ec1f680ed28c914fe09893851f3900a601480391f2a03ec06e8f23094204c47ce4029805603ec06f86db01b63bdc06e8f23008e0ae406780290d861b3c36f80f701f212bc3738f970a7e398c9889443089208ac1e281a100ea1d1229fc0fb01b63bdc023802b01be1b6c15c86c30dce3e5c06e8f23025a380c0108019018214fc7cd81150e230fa403c453f819e0ae407d80db1dee00ac06f86db008e1b0c36f853e8dcf03ec06d8ef7019e1b7c38880f88dbb01fca2b46db879e0f841e98fa11f2e35b41ec83df1f2a3e6c24d93750c49066698880f9089212bc1e240fb9d66066407d45618192158236bc40f08f5158601182a58862027a07dcef70ac2011c07d8fa1054a3e6c1f18eb3006a0ae436e45619dee0a947cd8559819e14fea4180f8854b03ec7d08eb3006a0ae40678029005635b41528f9707d211c47cc83e1033204ec77b8e03008e1b0c36786df01f203dc25783c5089214fc0d0822b015e398c05a93828a7f484c08b947e88e3008c759813b027e380c7ce839f819250b2152c04b057203ec7d083d71d6600d436186df04523bdc38887a6845306647594209822e519a07dc0fb1e9e3acc011820903323bdc095813b027e3c8c7018f9d01ca08a47cd82a507be0f6c7cc8f95085a4c8a152c047006a0ae406791910db603ac149829505de3e1a114c047006a0ae40678023092a3e541148f9707a20a9404f806d23221d0c37284e9095e03e2152c3d1081e4942114cd6d00564dd424b8624843f087c2d48228841308241fb8f9b07d63e5c1e780cf08e21b7c99840fb9d6603ec104cef70333038429f40fb9d660ae40118019005635b407a85611f2e0fac92b8f9501f60f6c1ec8f9b1f320a9486281170e661b9c37d82091cc611841e380bb0a9a15741158f6724260662104c3db1f36006401583d91f320fac15290c50e661b943699375004600a46b6813b1c0643541cf844908b6117c98885b71e4608240728183259e06121cfc019218a0fac015839e854b0f647cc80c90dad03ee2b08f9707d63acc0238035057200ac07d9375218e01b436186df0ab235b415282f2a18f011c01a82b90032431436e8733822e156606780f501f203dc25790e724250e7e1e284e3092103ee6b685611f2e495c7ca8eb31f3603ec2ac839f1f0e011c01a82b9019e1b0c02d91910dbe1dac36d844701ee0b8426c439f8a62011c01a82b900b61ccc1cf840f218e008c04f86d78276380a2acceb3008e00d415c82932676111a07dc5611f2e0fac75980f5019e00a40c382930516111c36b86df0ab2438c2ae9213290603ea2acc029030e0fac6b6858b0ab20a9292bc3eb005215040c3828b0c7e4ccc31245619d66011c01a82b9019e00a42b092571f2a15040c38293267603aa92bc047006a0ae401483912686111c14981870a62495a9a1c04705724cee8c886daa4af016c399839c8e8b0bd4909456187aa0f447cd85611f291c462608f9e8dbb46443724561805215040c3828b26864382238c0470572008c1f88f9526ee1c4470142b988e23e1c0df8fa1036e3d3c0d88f67035600a46b68561290e0ae22b0c4710ac20a2c870456180523acc2388f87037e3e840db8f4f03623d9c0d5933b034a11c47c381bf1f4206c47b38d6d0ab61894072853f82563c8a238c6dd1f4206e47a78029035614fc0c181870ba606cc7b381a103c208948eb802308e20bb229fc1ab00521b747d081b31ece06940dc8f4f004601640678d6d05260a2c07782a527a63acc2b080eb1f2e1b5c36d87450a7e3e6c08b874309d201c41f783f31f2a3e641c8839b081e51e4a3e453f8dbe14fc77b80cf26611b7601481ab005635b492b8eb30dba3e5c1f594851ece06b47a794810c7e0a942ac9375272a162aa40d1f9030e4cec9ca525781de495a36ec6dd05260bba36ec0e90a7e3bdc0d580cf01d61b5c36f86dd1f2a4d0c9988f9aa6870fc408b9481093647e49a182c327a6) (ReplayFast.packedGroup 6 0x174c2a3555b8bf24a42aaccc0d00ae2c92aabc5730c8a1992aaac5d10a8d4e6619b9398a5570f84955553b8a4e54eaaa9c40709e147a6015802d23d1107623c841caaa34cfc094554f880e45caaa6c35703be0bfaaa5c355254d0e8ea388154830700b41d18182a9b3536489e55498bc25502aa3c5fb080e16daaa2c6470cc947ae18e91eaaa874e4430347798b8205b42bc87750a7218443bc554188f21802128c1db063e4a24133872f0e06050ca7241c5838a0942797c12b1e5d54fe839941aa9971594a65856a8f2b178c38687770f2a4ac489e553d8bba15cca71553b8ca21e82385c23b0e16154aa4dc5bb0af25034a4d55398e1a1ddc11d86032563063495851dd83be09948ee82faa95f0a24a5755378be2195c2b254af83c652baa9ac5a70b6a089aa99c26721c554c60f4819f02d154be01f803b043d54b60c6856488231044303552b804e00ac0944c498b7e16ec624552993460c7c4ad55278c2a1682a92c0970b9a07f2a91c07300da09c2211c3fb0845548606380a0aa3f3b3409d8e24aa3b17342d0551b839e09c2a8cc33112f1545e0f2828706820c5aa8ac34124f945e62f09178a9cf0644a7354e18ae6180a5b2d4e116ca0b7c5e654e185ca5382a88c33512b5461e8c39510998b33646628571199d544e2bc8cd2887310a421c85b6aa23460c18b550f9e5e04b470b550d89fe119a3bac5bb0ee9542ea2e809eaa1351040418226aa0f031c052550587e2163a84ed09d062d3c9619a833114353a76792813f1d39540e2f18602aa0305e40b454ff86d25312717c05b0ebe11ea6f1ce2f027e050c6f14e9d82623a72a76c56d02d61512792ceb902563c92580cb0129da2a02a79d4f316ce0b7c5e754fd80a60f0401742b9865e0ae2a7dc6210d5a53e62d684f4a9ef032437354d3a1ca094c12d8fef8392534a3b9c7730f1d3f96088810484f7074413d4b0184ce097c5804f019fde3c042608fe4a9eb15cc660418b8bea067c0b4818b0ac953ce17382e5163153c6027804d02b553be065827aa9db099450754eb8b5a13b2a74d3e10b1a150aa73c6450bba15cc2a9924d0cc953962e081fca9c744f49d69486a9c30b9c58b54dfa2a21514844854aa9bb174c10685450a96536e1f89100a9b34eb433154d785ea0b02a6ac25b29a7030c13d5185a30e46120c1c54b27c2060a8b9c5fb22e553461ae93d6a99f07ac1b48318a99b020c05153958c5652e494392a6a5bb14249ca42218af218ac2dd8a8f094609743e692dd0441532e1f5858e8e470b5411d870d0e4527fe30c89fea4ef078c93b410f821e0412a64c5f504a6492c2b254c78ada180aa62c1eb21dd530e1328a8ea7b3048c9ec54c181b60412a5fc62f297a4eb4a5c54bd8af24312a5dc64f20f6123c88f859b234952e62bc9486a96f171c12f812d03f945261459148a18b178c86254b5881a00baa59c40b09d9521e3249486a1b3100486c54b1807e01a401e806705ea0aeaa57c17502d152b62bc94aba632128a969c67125a552a60e9858e951f177c2dd84a30af22a3aa53c5df065e099c39f5207865e097c0ec9206a94b0b7c1ad8fc2a9470c8c0ef91f322764692a50c3230cee1edc24783590c9e46942cd926ca93f0fac1e2519584ca4652a4ec5e90ade4312a4dc6330af252229d7d3af0c05526601281e328814bfe1b3948925fe128a19dc33b03b209848459497a40e1c1c3e1526da4da447a96bd38d22764b5aa4ac56f23e9522617086490cc91e7e293879ea50316f494054478b7a5222999c1d1266549461e89250a773012ca2352ad8c864ab290cc05324314e7e32793b8a1ab16f486a50c58b7a4312730c31f1cc1144603f85108db7190c36d52b781b64ada9b9c5eb273d4d9e0e99372a6530fdc9b345998b324ca283fc5e320fd5236141948ca4b317c492c53d78bbe4f5a9a1c3e3268550de0d69436a69b03249a6547d818e51f2a32c11128c94db60e6936ca9270fd4880474386861d0a049c403012551be060946ea66f073499b545b87e2516aa42c1c72909524632c92c882df06b40b745378b7614da3dac5e70f694bf60e492fc948f16f452352378c7648da3d2c64b0f491e8e0e187a28f0b00f43c244638102118a045c0c30115002e022800aa8330304a0c46cb8cae1b2a947c63d251d4eee2ea93baa4cf0f94933520f87ce483a2abc3e50aad439601f90e4a91f17ec05a825aa7730d8c9dc9102a91b076c1b182faa4b3195c92c5483863a0994a41548b866609948f69352a5034a049eb52578516495aa44d26d27ad521e1728664a3d718b48f5548386ae47743d654818b22165c99351a9839e46a2a3fc5f50acd51f60e4820f04f551e60e8858ea8cf071417a5465898e041aa30c3df0d8550b606480a4a73718ec2a453958baa1a429bbc14d24514afe0c192bf030905c60d9853502be05c290ec0c30176022c90e40ad802202b29bac1cf25d60bd29b6c541030d4d0e33084d8a677031c373533981864922999d36f01f6163a998c0c908664cba991d25d0b094b3e1c58efa811f024404785b6854b03241525257851200ba921c1612671122e062848aa40713d4092802ea1cf0ccc17391f3248e490a871c31f273510761fd841ca1ab099c93790c7a24e181a862c2650c054246296852b0c3e132c7b3c3e7078d3d3e2fc86a50c3e16da6b6c6d106be)) (q (ReplayFast.packedGroup 6 0x2ca6269851e920318b4a4448fd8ce2076c2e085a0909306341088a5a8ea314dc30b839909a6129230bc62b277917ee3b8859c8b3f140ca29447787de12b2078c39909590016002831b06c6192414193270b3a1bbc39080f115d60b94a5d82d50e6a06341c6825d035e11dc63785fb1092299c0f0861713b511de18d836329761d4448088fd0506520499385eb273e447c2cf81db0f92424c9538119025a04c48998c41084211dc23c826a81e342b40784849800a0be40f9834e84530b9416b40f18c920c6c00286ef09f60d8c14182f9069a0d3c31f84ef1092046426d82fd09521cc407780f105561f3c114911f22aa17ac63c484986c60a0c277811905fa1cc43e7911f165245542f595fd241231e446488cb023a43dc0cf94ae901b133c32d85568ddf192431495b8832b1ae49394005a14a00120b9d0932a9500161b1831b0c9200141a38173032a1bba3b4c5730f691bbe251911f0bd62942002d0a5000a18b418d83630c92065459d4173a14a1da20afc15f0dde05ca3b4c31b291a1cc43e781db273e17ac2ef80050c5a18ac1b182830c92167439095f318e62cec46088c30a0e0b9416a818d137e13b4a59840d09de1bee2da92572a0242a230bc0b504a906563e49093254e04648554005ac0a0c6c32483630506185c2ce87710e424c9cb0382e5258a521c16b82d507c606cc02384b50df60d1c26a80550ed200140ca880c8df70d8c14182e5063619242ce872105aa1dc496282d70c2e12d4023948703660f8c99384d500aa1da40028849032b1becaab8194a783136c9e056078636523439887cf16520c6c32483630506185c2ce87710e420b94962948705ae0f8c25880d91b81581618d864906c60a0c30b859d0ee21c8438b82e129120a7433382d701a20f8cb01c4b51b811f1ea2e87c69677128c88f85eb167558062f5850d0d3957f62f695fcab730a0c1b195b8abff3b4c09781411d524cbc6f742118cb617d42b24203840608442db55fd8bd62b5a0ebc1d704ba4e4a2acc5ed0ab1560e331860109a6560a8a4c65b2582452426552e385c24b8aa7cd4f923111b060ef8329012e098417d86c129c941fe2b9819120fd4ea62fa93a8abf713dc94055f98ae62752958d2b105a9511e2ef9446aa5b17c432b952cabef16f433a55f5877e0e5aaf9c5df0bd631aa979d2f30f7945261449149078242a2af8c1910e5a1c8416a55ef8ae619243bf87710aa60b2433255eda3f61c3e387912ea99307a4a6452818bbe4a02af5c1df0b5d57a685a8252aa3b19c40ed83fb2a39579e0c88552abcb15cc2a8478b8c861e2a963c63906864b1aa93c32903b61704a9355e3a12a128aaf0c52b0b0a3732737ce6f053d4c9e1b285ed03be4c9a3c3d4eb252116be2f783fb0f0d08962d78224a96b50640ac50f7a96652d4276432b8656076c2e590f6abbf077c1804ca18af23282aeec61b0a52439415e55db988231bc23c8cb2abaf575c59755d9a03e40ac3308fd0abaf2d2423c8b38abab028ca66808709e5574e0ed85df2ba3099c73086fd2a49573e32c8624ab9b569c8679188aaa3196427684ef0b621034aa855cb9cc21bf2ae2c5cd06b257129d8c2e70c864ec2ae2c1db2b8957261548624a567076412f92b2ab8f41ec37e558dab1a13d2ae2c5eb07f64caa94bd15b0d2145968b29296a983097c871410d821a5302ae1c35f2b6d570619a95c08d1f1ae434755c18672299a0fdc1fb0579567eacf8a6304be2b9aadfc33906423022adecfdd0d0e3f5a5a6c33906622d32addc123299d185e3378616ab735204a5055b78bda447aadac5df0b7a49b29d8c32f0f751676396859c8c2f166430b87a10e6216763e593b08b3316742cc55b3866a1eeaad8c35f156956be0ad8157011202ea509ca13169a0cbc5334a1386660cdc50952f98bda0d7c19c92f9223d56b6a0c8154ab570d5c57651778bf245daad4c127024a44daad3c6590d514d560389354a19317e486455a595ce077c8d28bb0ab473bac09d8e4aab4313dc8b05589ab120c62889c36d22254a5e19b9296a47b17e496683452479567e1338265140948f6882923ca98b0d0ca62559dab3a552a93ec36d24f9567694392c4ab37566c962477985ce1de2acdd3a30f5148f61b5923ca74719249d145638be2158a966c5d70eba4b32a81c2652a05566632c8ca2a9b317742b9864529b1565e2e7854aab270994ac9559585ce520aac9c5e30c0d5646020803f0a951de61978778a98b0daca6248e985ce23a2651c5f919454b1632492c4a5ab149c96a471b8e361f0a94bc35b252d3cae1c58f2aab1f076412f9524a15f51740514593864619b41aa82830caa164c8578676ab1b4524ac5c5b10c4956260f28350aa4f549c180514985124522ac3d2570c4956162ce861505f5560e23a851cab0352bc1a754c9833e5322abfc319062a0a1c1a8557daac63e2aabdc5fb08dd150e2b683990a8555e60f58369062955de14394ceaaeb19cc3595573a27649baab8c3fb0b4155be02b834e8e4f17bc2d042eb8e4e0baa955d2ab262107ee0b581faaadb076c1339289025a5392ab5c5e1172d55a602880530ad5559e2da82228df3064c37c86e4a9c31774a705565831a52ba941c95704be25aa31ec63d2505558e1c08fa68aa717742b986450aa5558658e805717cd557e32c84caa73349bc8b29398aabb) (ReplayFast.packedGroup 6 0x1784286864d225e1f343bb87cb0ee22ae45ec83fb0eae11e422a83af08b2167c2df8601037a1d4c31b8889110a221cac98a390bae30642bc8c0d29121b1c36894c09573150c60b93bb18322ae489e8a39068e2c945bac2e70c5a199255ccc1924c2305a445d08321f5221e133859e8a87306c601959d110e307460b8c1916ea222c55c85f90d5a1864314863917ee191c2de84fb215a13b45f485a70bc211e427c91fb0f7e1ef48ec87530eee1dc43a8841d0c02150c606488b9832305c2de888a96eb16f41b78ab911172dd42f1949a910f221c8568be8910f18e45fb864d0a1a17ac9118bd90b921a543e486bd09f24a5231ccc0309f6300cb0c8c0d0c721124443888b09da13bca5985a70b6a42a4b0f84db095212942ab84cd21d62d1c8a8c1790a8a05a48a89088ac3f586431d8c0cac33300c31c844909b6586430c84cb099e155c07f84fb0e8a13bab0ccc0309f6300c26d8531094a13f427695fd958e0fb428e4639a9da18e4601559da4462f62aacc63b0a8953b68528be88c73305c60d85bd0c714bee32793b68c73306c31c84fd29d918e660b8639183a2dd4a68833925f553b627c8bd88c73305ca7686592b322ae431c86a918061abc60c8c1b0b7a2dd4a4dc35b2ab149862b6857923ae303231cd599157253b41a98b752b3a2f6460b826506a6306460192612ab2306c28486af0c72526a930c5bb0b7a303460d86350d5e4982acecab9182e567460d9163180556762df8c192ab352fc13286490c520b949d7948b273215b4aac8a38a937493c592949b181953b660b85df0bc63074acc8ab8a6cb1b8c37b9364a98301f4054547f84264cea8bdc62d0e2e1dc498e94ed120136361a2917e999b13ec28e4b0787063f720f7c0a3299a07bc18b4a85804601b4079485782d607e239bc56d2235075e39b81d7000a0c846668cba8e6f075c39b8005196a54cc534473783ae1bee2eb86b90f8907fe281846683af0b9417c81d705de0c840ff834d2bf907fe0eb832105f219cc31b850703fe0d24b0c862b28fd07fe283800503ae0c841aa828303fe18b4315885510ae2d8c5ab897b215a52cc2779223168204648548b370bc20bf40bb85bf08f20b6e397911b0eee4efa0ffc1d705de0b941aa82830ce219240ff872d0e421dc416d82d705aa4b14a4381b307c6587425c84b51b1a1e820ffc3212a9604648bd41d785ca0d54002828305f2192414986fb0642075c1a787370c1618ac3148b07150a488c856822b03b6479c62d8c850e5e1cb404b85cd2a3a1c0c39081ff0bce057c16a4737800a0c8417283550506192439b8a8509f658848f384ef09fa1cb408c94cd18b61c84ace809705ae12e47134ccd8c521cde172835505061924b0b96150e3e1cdc3d582db05ae0b541c69487035e0f8ca60961c83af13ec37d800506420d5414181d70c5618a466e8ccd215a425c02b8c8509de316c2b685e1023216fc23c82fd2c1b180449cc7770e5d075e37d83210d66075a37dc63f05ca0d5400282830c92141c233832128fe18aca59961f0e5a1c8416a818d2c1a54cc49b893913e61bec663560d9032206c4ae8a730df713bc27681210df551fe1728355000a0a0c3388649215a5884257961f0e5a123c39087710e6a0b5c16a92c5290e0e340c684d3096a15b458084a525aa499ca3f960cac430b941aa82830c92587c39687210ee20b6c16b82d5258a521c1f181b32c39587e957954aac3b37040018054a98312d42c94b07800a2c1ca608a84ac3715b4480561586465852ab9d57323cd586600296192a66331c26b8cdcac332a1426b8a72ac2f18a496287ab2c2b424c35e91a50b2e19da0afc1ad02bd578629495e0abbb188caee561386da4f6aac7c3352b1d060e2e88182a9870d7ca6156018c9a580231ec5290c7931262de8c48a2c71abc8b14a8b8c562a2ab08c06f0b1d583e2b88cc6ac1b0014668953314f5579ead780c302b546ee8f891bb2bcd57c614195f123e1458e27f915b0d1613b430c91628ac7195c2b1522b839a0aea31cc6392455582635290cf0d514a5e03a9296ac0b15cc2b88b52ac07173cac8516ba99a45ac05141038cb6147426584cf077a040c94bc06d091945e62de8c5483af0d540eb9093255e4a9a653d0931653077c17d459f8b7e45e20ebc7ab16524b12002c1d7000a167c27f8913a0ea169c83c459f83ae001434986b90b3d1bbe1f1805483af244c27d86ef03ae0d8c2518cb292271bbc0eb83630c92447c25185eb213231fa0ebc9130a06075a489c1d7000a4a5c31b81d783ae1bbe19186ee83af1f2484991e706c6075c19092a70fb2299a0ebc7cb0e420d8c141864905ca0b540c69605295e580c31581d71226329a0ebc2e52c0a001419087cf0e761f2484983632206075c1c656038f961c841b182830c920b9416a818d2c0a52bc16b87710ce2521c962856d07c6015cb0489130a4a1e8406c96029227244c48884fb13ca582ea5990a909dd58263e58771258a521c1f1872106c60a0c32482e505ae19c465385250f420364b0484b5191958262578dc0ac0f078c0d05605800a1a4c17782e5064257f63598fd0aae30e4c1d553f18c764fc2a46c5df0c010b6e024804705b552263008543083d492e02b924b2725514e2df9540a77b12a425684e507554db60b0936ca4131724ab84c73875612b259dc1192265)))) (q (q (q (ReplayFast.packedGroup 6 0x13ec4f784ef296624c449781232152307c5e386c119b64ae489181190ab22bf40f4828306c6169c203840118fa17ac181911f03b61f2453e909305fa0c6c192950902ea2d7a360d16319b2448c2008c5309de04644f79161178e307c19c84f906aa4a9c89d867b0cf218c45af862f1986172c2e48a7d212e314a18ac5bf0bc60984aa1952485d70c541754137826e301c93782eba44632c41758cb90bbe30fc09b8c0706421b0453281db2ba11b0617586b90d9232dc2eb87c485d71b2465b8137180e23e447a8cb11e5a1eec57489d91696488c61f82eb03fe2992175c5bf03be563c36086fd0e061c1c38487390f360baa4eccf2d0f762ba46588137180e4be4a4147bb8bf21b2465b87bb0e5e1c0c4ec8ca306de566430f865722ce32c409b8c07187e31b453281db04ce5492636cc3f195a322c65886c9196e175c0f092cd2a8e41dc6368489076a11e48174bb387ce0f223ddc9d90f761b2465b8137180e328c1b795991766195c64592a7195a0464277878909ea1a1c636907722111b2609b8c0717660a0c3648a650b96076c1969223187e13e433d87b7091e45da8f0c56d0f69441632891048d93164433986c915d22764864c6bb26c11b2609b8c07065a4a843648c3f09f2478433d46c9a54204dc603832d062a432457492d71696478436450c98b22432430f8ca313b147863db848f23c14a862e492a0a73f18fc2d8840d2b0d426eac584f48c2b18fc32c958c8c27194caf8460f8c26182c30786152135440e29585290b15164609b8c072206165c2c88cb906464e7c5d95103826e301c1969102a71358643db5103997204dc603926f22054a869118c3ea20732e409b8c072542166c2f58c6d1766440c39887c3271219ea9e6c62f29414a8665c8137180e1ca495087b720f658c488f52a1826e301c0ed8a65271a4a845a5532586b21ca639493cd0c1a4c929e6d11f0c121ca2950c137180e0cb436451e1a3e22eca8bbc31505f544261da8ffa9e5b04dc1908c0685d70a0c14085e304ca540cac9838d04760f840d982ea994b16f433b47bba6c22762364d1f30cf6329427c9097187d1a3e2b58565072a527a18ac1370d92301a0fdc36123e206448f0823a826f45dc4ec81fb06d258cca67828705de2ecc5a582df1e5a07ac18a813706a204c4ade41fb826e2994574825f254207ec8848cb90bda2ecc3dd83430d1d464ea2e809c8f7732e432785ed026e299412f81d922ee32dc2e5911f0f2f1f343e487030d7a07f40a1879683f72ba4950813714ca097c4ec963322ee2ecc0fd836d06263e4c1439523232652945a541fb97664a8409b8a6504be32e42f681fb0d1f1cfc5a541fb997217b45d9864f254204dc532825f03b245dc31f82870d1e32dc2e5911f0f761f3416e870303f51a3e3478cb8a54304dc19a8a64a47b0e94256517797660d7465c9109a9362762882c5e7221123ee34292a10c0523de2058396826f04dc65b834503ca44141a983110c422eccb1a8b4b11f623dc177944706620d741ad89d919722ba49e6923d196231b42449177187d44168829447ac6a2d2c97cc2df1765441609b8cb7068a58d45a5910505de0cc47e15105a20a329409b8cb7068a42cc4ec836d0d7104de09b89d8a4a713e42e49252826f58d45a5833d0c6219cc5d9827f293632e4327812305de1ad416f835d1fba3cc41b4944715d21f2c97c8717026d526e47d88f72c25511e1b4949aa20b44141a28cb7063658d45a5863311f623dc4ec961319722ecc1ae944719614416882963516962ecc17782df2c72175c35c86370d1958e665b86b506663f42882c1e51766441461f963516960bbc16f833113b20db41888621279a31b42448cb122ef11e47e35105a20a58d45a593bb196e0cf435a8bb305de0b7c7e85105ac6a2d2c9dd8cb7067a079447d88f717660bbc16f8d7f22ee4414188836d13b145deb1a8b4b05be17648bb8ae91962522e1ad948aac6f020c0175635aa2e58ce09189d88d1f0d0c349863f0a061a3a34ec5ed06be1a72b18c64f176558be0ab808902b558b61908339185158ae31f803f007a0b02a6bc63f00d200fc01e806729ad25261338948ac5313f435d86a4ac4f1aec93850bb83ca0d0485d56258c8a19245e256178646585a8b2d27122c94ed632383b50bce4ed2aa0c5e12a81588e1f583c6abd719c4af556218b6a10f2271cfb30a6a3d5207fc61909c603fc26747a58ae21e92b0fc32306b249b29dac571276950a61ae9429290d0dfe2ef86430f7e1ef43db87770ee241ec301866506fe128ab0cd07b22ad56e627c927eaa8315e4aa04c1b85ca306aacecbef000a2e72a76cc21000a2f22a65c4fd17b55306002898e8f1b0d743c6549b95d2455c5d953c995520d8c55e5319818e4cba178c1d905e14a5630c84d08dd71d4c375526f86c62eca930c56f13d5483ea68898ca2cb161483850eb8ade1ed2664c0cb0919307632795b8983745949374c198646553489d934e982f048ca8b4c0da48605eca654c038c8a16f42b993c897ef16f42a993c70ce92fa61b686a897b3190c98c878a964b17842f18ad895731efc3bb90c49473186427685ad0d5926762b9856f199122262fb8468910b0fa41e4463984ca167a2a1c3af1339115627d84ed09b6557c907851c875f150ca76854318060ebc8b18c1c875f18e45fb8543182e) (ReplayFast.packedGroup 6 0x356630d84ad198f0ac41774c7da60614a46e68db11ab214d463e8cc6981f046c08f913696c7331c6078b6295fb074c57e4c1f8a5214bc60f458b8a5214ac0e9858a99d733ac6ca84171b2d162e1f8858a9b2319148734d7d80d201941384d039ad635240fa8ce89a0334041c38d029af335742a78d869aab10c41d54d2b8a5614b426283c899f714141d54cdba3da47ca059c0b308dd33662ee85e118f5322e2d2850720f21d742d885290a5a186c15884a9277a134c28d844308c6322a661cdc51b8d32e66ac8d91052a34aa65bc5290a5601c40378588996314ac2969622995b14ac6564c8b8b5616c4237852b191636f46e58d0d08a231ec52b8c830c565362656cc7d191715e42b78cd498fb14a429594f5199531b62ff8d7898a7036c90a4c3f8a5214bc1068c1f83920612607c16d1501301e6aa85351b55300e1f784a8978f33b40968d3c96bf0384a1f4b4b87e6124257ec3f522052ba609881431bf529f609f81431bdd29961f991ae948f3ee47b181f51c890c4eac4831293df33ec09d8d2a93b3097c133883091e74bcc33e48c38b9218a42b993c323f51fbe094802521ed1e7e8308e93089e41623cbce8f08a6415238dc62918051afe834905d089e3a5a02fc05f00c613a2239c5f707fa11ca234c6590e890e161fd937286ff17c432b956886f70fa41f9846886f318a42de85df0c860dfc1c2837906f64eba1c2c37f0c5216f42ef8643094652ac3e68385271d0dfe2de862906fe4d3a19ec33d19490a7e38d829e85e3172c17843af87d24cd4262802b07890b46327835d23c5040e19b85cb06be56dc12f81d90f2d03fe08180ff05a20ebc3cf86bf192e14344f8908718fd1afe3f788c302461afc87f89d6918713bc27f88ef11e6461a3f7c7ef0e0e275a3f7c343068a13fc93986850606190c2778123024a049c18587ef0fda1afc4ba91372a8e255c4b582e72b651e7e66e89f30e0f048c85543af875e275c09190ab19650ebe8a084fb215a136c09182cf0c7e0eba16cc5d302ee5262168c0ff05b21c1c16889d68e8b013c02984d08963230c460802e85a3448c168840709610b4630c863f09f6448c26d918b0c760b4495b84a68e0f0b644eb82d9020627cc360d0ad0d7f272c28689be896313ec26d82cf075f12a4252828727a64adc36042cfa28213ec89184db2302169c2d882cf0952129c31d82d085b303fc08182d922c213ec65a42d981fe048c16c84ef27ba0ebc9ed42d981fe450c16c445b8c860c0a16cc36905b2048c65584b10f921af447788f32306461c18d845a89632b9c8ab8bb088b7421c635850d1912458496084f725dd0b6609184ef09ea13dc20083af05b2013c0268154875f13ec47742d9a30e461418d835322aa1f2435e86790cf618c42e48a4706822cc207fcc0509f6223c4468103184642b45f5850d133e2fe407f94b309de42a4276840d0b6216d42d384db0c76129425482cf24ae45248a842cf89b613f45a390d1199a1334036845a81ff13bc27684db059e0b4425280ff0e890b4626d84ef09fa2b1c03a83e521a2495425442cf89b613f4276863f2bfa1292081c2cf02060db460282cf02060db4447888d16ee458c61082d10d420c0c1729223224613ec5ed840b273e0ce427c82ef069a3f2a168c2cf02060db48b18c21075e0b44a7c8bf885a30b3c081836d06de2aec938854306a62ddc1688beb0322194c88287830f021c943d882d8875f0b3c081836d06de2aec5bb92710a8606448b18c2105a22fac2f78339075e1df435e84b085b30c0c1728629258a12e416c44b1a996172422ad34f06050ebe5bb8653220a15545fc83ad0e0d0b4685682cf0206101c2fb82d1262e11ca168c2cf02061bf493883ad06da2ddc1688bf90caa17dc1b78abb06a6150c85f85e9032215543be87830d7a1afc39291db23c628ec593928f181e0ebcaa994b302a20f241f393f2875f13dc93f90a518410b4620385f706da472427a909902a24fcc28c8c048207267c08184072246275a081c10313e2458c4eb4103859e040c25884ee82070dac4b587ed0fde19b44c58307061a049409383390206042c4e583030c520b941d782d10d42195c7e889e9254606447bd43af93160c0c172897505de35f477d84b9097e566a168d13725bd040e4c587ef024e1fb40929137061a1964312863f12ea0b7c19c836b24760c1c33989bf05de399c7e884510d461aec7e396290a32146c0818454859f0b3c1d782d10f0e12c627d89d685a312c422486cb13961fbc3f689e913ae19441da91850bce458c4f8866d224613ec9119077136213e44c5810b13de40cc78a862905a60b4425f879e92631a1c35d44b1896231ac2fb90990d56140c35d44b1a15a26fa1d7c99f059f23d460288f5125e19645fc82cf215a2faa167c8f5180a13f45ed9163184213e433686cb075e179c1da84490ca212bc19c8b77060618a484287bf0f7a1e043b88555258a12c4a9d912309f60b3c83b9032925f1ab447cc5ad224523d609194fb22251eee1c483832005116e1f390ed091a116c2db471180a61c423a7c5ef05060d5432a8191220a1df43c190930d7e1c948f8910f22191ca62eb86908e1313d42d692908e0f1964aaf84d1029e471a37ed0a50d750c0e18182ea8d83155c26640ad80b61b1c3a786d1015a0ee20fdc5e903f515662f687288607)) (q (ReplayFast.packedGroup 6 0x35bc0d783831b3e04d411582331a0a01340b781ad00760304040802f107202da0d6cbc702df02746b78d591ac600d402481af0706367c09a82331a0a08aca2a80c10de504d66d383b3057e1b1c36885b10b4a09ac1c481f3026a36c46ca8ced08c63414a218d3d299a0c1c21e8687069d04d6294852f03e607d498f8d4c813b1bcc04e8d05039e35646b18049057e00d4294852f25fa031c6a681ad026a084ca3f82711a7a08ac03f86c70da202a209ac52f0a524bf46a68d591ac605bc3788d95286e07cc9f18083026a34f204ec6f3013a04f46ca46f3827633b215fc3cf0de505be6ac8d6302de0afc01a80490dc21b14698852b0a5a0f3c3798afd1b5e0f5c6d283c9095e1e9a379c5290a561bda0b7c16f0de635ba0b7cd63035e358c02480350a5214ac36283cf02de49146d746f7a48a477a379c1cf26110ece294852b0bfe0bd62c28dae857f06cca058dae83ef12bc295852d097213046d488851b4905be1e78d9707ae34ac6d240d3842609ca04ec0810139004e6828095008a004c15f80d3029e34c46d680d11a3a065c36886f702de0bd46b1419780fa14ac29694590156369c22484531ece36920b7c0330de6065c0b78d84832f1b8c30f86230a56186c0d882cd032e1b1c07e83cf095e0ecc90c8da481a7033c69e80d301aa3474698803d009e48520b7d45f1b2a1e148668d4d052607dc0b742f59ab2251ca088d84857f16ac2d982bf04b6251c12b42bf9a0a367c15f807d05ea1b4437b80130a5614bc0d48d630f4634c406a80d105a634f468e8193036206b46c287851a991e8e6828d9f057e033c04a804f0f4634f490a80d3007a34723d1c04f1b3e187c2d586ad01621e8c1ae881e8f47303c1ac85c786ba2a6215fc52b0a5e08ac11c82be85eb14ac29780a927ca08ac15fc1a91ac509ee2b8856f060502c605886b3143506263019127194905b61aa89a481631d7453d82bf06a60bd431185290a562a0454b816d2c560d0c2a18c1514820d6c4d28ac1031209ec61f80b084f716cc29585c7128e09eca478d8f1af2155c98a45c78b5616cc496825683132a043ae8a9702da0d0c53d82e5184d05b63ae816d14f60afc1ad85c682db2a0417a862302da1e8c596892b12f505b6297875d0a5206245408af50b66188c15f8353063229ec17a8b5702da206c4ae8819181d2d5e29489151256279a57aca7b05ea14a460a816d14812a5e53d82bf06a60bd42d986230a5214bc1888c1514820d6c5608a97031205b45964a978b5616cc311861b2bba0af460f825295030afc1aa8a7a857f0afc53dc5b122462eda15fc2bf143714a429585851d25251e295852f03860692495c92b00a216ac2d98369236224aa15fc2bf0d6524b62318d029257188c4a347a3ac562152058c5b30b56482c311852b0a5e14b485a82b704aa094c1ba80b102a6054498346b5807a14bc296808901ba00ba302c3070699171e507852915ea0bd4297818902da2a5a299c131025623ca15fc7a3057e14cc1a1875d0d6a16ac2d885290a56161466882e51b462c146658c271506335418185c723ce194c2ee82670e5e35d43c08777048e15443028d0d075a113c23a846d19051e8e17a940b19a2363a299c5330f461d742948a730a5629ec17a852f031235245b1856f0b0a363a3d1c5330f4520e60a980e68f4714a43ae82f50a5e06246a48b6304ce35ac13d82f5195a363a13dccb704f514ce16f82e516cd0afe35a82f5125635fc6c982bf0c361d7417a862329e631f415e42bf85ea35fc29982df05ea0afc31185b3062e35fc49685ab0b62169442a919e857f188c2d983171afe24b4295861b2c560af415f8c0f216a20e2299ca810a6634bc17a8d7f125a14a4295852f06ea053c0a98d3b285e340403f87a31abe02a436886f314362d5c5b48b2d264218bc6a5957302dd286e31185290a5e186cb1582bd057e4bf4629453395020bd46bf85b30c4614a42d2852b0a5e186c1668d5f034a42d40e390db057a352c6ce8a1b16ae2da459685332ae52a0617a82df1afd24b60278051150124ae495892d0eba3c92496c33906622da2495c61b05ea188c15e85290a5e24ac03081850eba24b2495c6230d6a16cc4958317191619ccb164c8b8c4616cc35a892b062e186c17a82bd064230a43ae8c7d983e50ba495c33906420bd4311962b0b6624ac5608311181e0dda495c2f50c4658ac30d82bf01ba44dc044852b057a42d42d585b304aa096c60f875d18520da44fc4839a56e2a0235ac52b0a5e08ac0d4883906e6358417a8d8305ca1ad20b6c2df02da352241cce550a5614bc11581a905ea20e46ae8d61060e0e1c6af4839845614ac41c81911256303c4f64a819a5e0b346af46b599aa2f3c0c88b0485eb4c0c74986b30d6a0bd46ac93030b5616cc294875d05de31f4a9f8cd11aae35d4580825508c633e40fa8a7319162a0263ec5a521f51ad69858c7d0d6a1ae4a0446b5a6061ad4749cdcd19a332b4294852b0606583c6684db79d260f8c1f08db69d274c3c6e14dcb8a5214b4a0342f585ea072c9ad42f58a52072c42082af283a31f4296861b05ea01d41d593d1281d371615788409b2f0f741f18da89ab314ac29793ec928f303ca67492d8672251a41cc877125a064441c4c7d98fa072c42082b30c36509a63ecc7d0b4a35649d986b318f935666ac86870d65) (ReplayFast.packedGroup 6 0xe4687a92d103410bd685e9271079509c624f862484d7081c93d418f8c3205be27d80f7a9d61a9206dc57906f102ce0599045089e4102059c45308a240fa03dc03b0a5e14b4135405b800e0e64a11404387220eda009c6f901ed001e0098007092a1274021818f19e9010ea0580db281616940098007092a127413885b1088601ec01a805b081e010c2bd813f01660f846b98cc31a6a06f424080472365036e03d8013000e125409f8dc680f7016c0098007093a345c03d858b02dd01ee00980070a5601ec85f84db093a0bac06d8d2880f7016c0098007093a345c24a8d2504e2103c68f807b1a420f4c17a84810eb6051468d838b1a32162c69481bd26ae37143c242f580b6004c003849d1a2e14a429585ff0b0a34a20b7c38b1a3101ee0098007093a063c24a8cf480b7004c0038495093a33d4021947f00b634940a28d1a80b7004c0038495027e04f46cd40438026001c24a849d0fa5001e00988450a5214b400383f10a020eaa003c00705ea01ec00380430366016c0b78d5905e905be68a813b19cd010e02d800705ea34a40218841055e04f46ce4135818604d203dc0430a5214bc97e8d591ab5016e00382f5283a010e6ac8d46800f004c42284a1000e348c009884502563504021816f19e5010e003813b1a45001e17a8013108a372c6db86b500860b7425080070772015402d8d1f096e349a02dc04305ba0ee402a813b19de12dc67b4007908a004c6e58db705ea1ad42968529000e103c250805b075601c402185b305ba16ac2d8816f28e2027c236807b08f600d409586c71a7e33fc368945688f714a468f8d1119fa113c36e86d10daa1d94363875f09aa136401b88bb08fe12ec32f877480b7010c0098dcb0faa348401a8054800f21140098dcb1b6e16cc35a800700b611ec2508d1e88f7372c2508d21089a349a02dc8450026372c6db82f50b661ad4021803500b61d7c09d847b086e01548db87d5090215cc37b447b8026372c6788cef28c633da1dcc035006e00cc41c8ce08087356440c40078026372c02085290ede1f5423d875b0ebe1d9426c8043000e128468f80350256016c69f80451a662d7c68340078e7a4d5c00383b90ae2239428288a28fab004c6e587d51b651dbe26a876710364ee46d946b5802621146e585290a5614b42ab83e5217e11241d584af0942103c21b881b19e204ec69045b3802621146e585290a5614b46de85b30aae0f9485f8449075612bc207881a8b6721142d988b519f116ce6da804b002621146e58db7094234a401a876e85eb004c4228dcb1b6e14a429685b305ea1ad46e18cf9094210dc69483ab006a0f946da804b0edf01543b780b30256351235ac013108a16cc17a8dcb1b6e14a429684a10d6a36246748d19086e00d41d583e51b0e012c02a84bd1a5a04ac0598d388d6b004c4228dcb094221442d982f51b6e1ad442280130942234a428c5290a5600d4691866110a11ad600988450b660bd4294852b008a1ad4330890f04f6248235accf30d6a342a469c8450026016c3b593431a4633cc095816f1a8116ce2d985290b4a14ac29781ab11a606f40df81b9036635ac6a48d5d030a30fca0b48d3835614ac2978d8f036206946b442f5908a0bd445ac0130276128469442f5908a004c17a813b0942346217ac013108a372c6db813b05ea128469142f58066004c294852d0cc20bac17a84a1236e012c68f4851923a09ec485483999ca507467447d5896e36ea3e9c7d31a8604ac69247d3826204fc688457b9b7204fc6904043808614a42bd85710aee1f4c02d457b808614a429589070faa15ec02d481b87be11ec8da84d49033012c0248d648f4706ac8a78d468f0b00d401b8d128edf370c69b8db48def14a42958c4b189a15e4622450f8a5650ac287827b0af22d62379c0d51b811ad621b94708a1f14ac5ad942a8767036c17542f587ca33ea15fc3d50d8d09c6294852d0c36300c1d541979b9a31b46df418f8a5214b41f68d5482df14a42968083086e4a7c9c240b3809e03840b7409d8b6243f2009c5b109da027468e85290a5612646d4801307c60bd2009c013016609c46d340b3813a347472b8d3d093236a40fb8d0501ba11d46d680b3031e34c4027885119da13548de8196831f027468e81f71a0a36b422885ab08ea16c42378da901ba02cc30f80f5099e22d426a80450a5614bc3b087670d9e1b7c8c880fd01f206ac00681a50152063c6b142718a3236c2135c04d257507d608a83f309d106b64f589cd076a270206dc5290a562d12009c5b109da36b400980db1b5206b404e8d1d0c3e188c30d909b266233b40fb81f51a0907de02686b4835b12bc25b81ad1b4907d66d6852b0a5a07d48488c5d079a114c6d241f59b5a11240cb876f0a1d06b6295852d1765036e04e84991a39004e30f86230c36426c6d38dad013a347401e80dd093236a405980db0ec21b3c36f8013009e2d7c89b8d0500f65162009c09d1a3a037430f8d31099e03e446989c702de1ad40098cec81b7369c6d6809d1a3a0f7c26a81f70166036c69840b39b5a027468e803d0b5616c4295852d095e07dc25b8d311b4a013c08683cd016644da04ec09d1b0a50443799313027a51fc6ca416f8a5e14b401d9636813b4c4c04e813b027e33b49988daa826b091ca2a409d81d200d4311852f0a5a35646b18049013a))) (q (q (ReplayFast.packedGroup 6 0x52c422d88068a8f570c19e44bb867a12ec8ab886e897709d423d890d003201940348279067a00fc3e687030976224c8a28813240e213c297c343296112ee181833d04ea1f343e490930e060d7c3d6884f088252c4409845b863655b2192c643067a22344258325097509d60148933067a09942ac8029127a09d422d88170c8600a4499833d0bda530c9d895c31222214c3e6863f0eee185a22dc029127a019c034952f08b622541a0885305ee0b9c7c84275805224cc19e8275122214bc547427580ca00640348275005224cc19e803f0082174c947854b0a8e214c313856d25fe21ca30bc03f008256442a485b9298d164620c8fae8ab31a4c359452f86ce21ca25dc281264d116e321831b067a17b4014803d007600fc020836503be4c9c34b95b70c1a09f414087a90f92214c849928f2c560bfc48882dd0cca04b409587f2888300640328069068e09e4a97433d803200a43ba8834865700fc020955485e717642de803b007e010410f953504ba111422084f708ea431cafb4149864e036a0a3c01900ca00ec01f80690bb2079413c822281b70d942ac402981b61a4c2c880db003220a40a384f7005218a4afb87b720f6455c430414781b600a4339869300ce0194034806b028e103c24986b10a5e18ec2c787e502921b220a3c0db028e22820a4c5792371051e032806b01b6010401d82f281b7201431d8029007a010427d90ad094e120426981470f6e036c83d832a828f01a4035863b0b1e18fc313803d007600fc65295f7067a05240a386dd10850cae46d912f118d036e3db907b0f7a1dc4014869300ce0194034806b0c861e2c30b80da805323bc00c88310656235c01484810c7613dc484927f0f6e41ec8ab886886570cac856883911810cae25d832b007e22a4425880f01f6176448485c31082116c41f4841803220c41b38868907f18c400c88310bda4b5c936888d06360794a18455983be156225dc32b0032019403488a9101e09e401f80fb121218bc31f875f003220c401d821f21760c6c8fb888c8657006401e803f107e18fc41888a901f62424317832b111a427c143831b2c56097c1af84ba907f006401f88311152212c0ec80fb0666422c12f9497121120663148631109d1fce2b686dd9bda376a35ac27f0d691746083815a89770b7466d44b186ba099c83e94d0895700fc02085d10a95120e2ef8602826f177c89e40db89762352014c03d0082136c2554019826e20643ba86dd090604dc01486930032005c00d801d00d201ac359858f0fe642b445e84b101b623223f9c40f00ca01ac224848d0fca13ec24087f3107223542bc88d68fe71fcc4884839a25e1f2435e88050c4e1e1627c91fa8dbb04dc27d803d00821b74486863b09591b7629881370902236c36e848300520074034806b0606163c85688c7078a0fec23c937324d6247a241c483244622b2241c13700521e1424188a5103318ec402c4fb0a5d120e349806700ca00f401d8031003a00fc020806900d603ec28284a7087e120428d84830b1e242446a83c5097641c4826905d0afe49423c2c137244600a4321878509a6136c40287a90c2e22a2402c89f005241ec89790ad11391e1601e804109f6129a09bc785026e228214dc2e104fe0a6a3f9c57912651f9601d80411c9e413c20b906a8fb70a1ca6b41378fca04dc31580290c8600f4020877511fe1fcc84c84f723f61ef43b887db0cc6134c255863f107e240443047db8fca1f6c09b47f38eea23fc45b88610fe61f2435e95b88fe700a42f58643276d04de09b80288fcb00a409b87f30f0a00a43498065007600fc020806b11ce228423d863b0a961ac447f852f0b4e174c47784930c5213dc40285df225209745238479116e45cc3f247f38ada010401f939b11cd1f76172838c8fb715e4477478580d6019401d80410a020bce21f9099092100a601482f3244622c2297c03d008212b2179c029126e01a4035878508f6163c4a087d50a5e0a4c4a08067007a00ec01f804100d221d417982e11fc23d647638e1b1ff20a5c20d8fcf0d0e3fd2297c0290a5e21523c2c029007a01043c288550c7e12b427d89028fab019c032803f008201a4035856d0af24e6c48b4785805224dc4a089450c5200fc02087852bee1ef43b887d5273615b448088748fab25044a28629126e1e14afb87bf0eee16fc48a9541119e1f4e85689028f0b103c49b894100ca00f401d804100d201ac27b84ad120618ec85689150b1e233c246857908f2411c20d8e428d6b14948df4029807a010401487850fe61ad43ee84fb094e134c8b187f72c2e1f6a3c2c03d00824d8465186190dba145c255476f869e52c2014c7750ede1e1401487e48f0b019c03584d309d25664aad87f306d61f6cb0b87dc8eeb00f402086370a0612b23b7c06700d61fdcacc84e9005300f4020802919451d7e2dc85c30b7a5644484475b8b7a19ea39ec73d109e0b7c437473d85ca0b9c41d46f9807a010437bc63f09591ad635a92c90dbb00f402086d58c3212b235ac067007a0104035915d2592186432c84ab0a2e13a232fc28124c916ce6f0812d1d41162e32c84ce8af7220c23d88948a5f250443a94d703ae0a1c44c44d9878e134225dc9170a1a22f2240c03d0082136c253447b8c6a580a236c051009a16d42d6825a88870f94ab843b9818a0f9c230944b078d) (ReplayFast.packedGroup 6 0x1949a791f31219019600b87b70f86123c39d82fb071a09f416e962a807b01941ab803c80cb00fc02080170c7e15242b684ab03b2097c00e83370b9600ec336888d10f2178c30b93cb0f22182c35e86ff05e2104c33d403d803a00f4032957310d1019600e8629060500f601f8041002e18fc2a4856d04be007419b85e30c2e4f2c3c8860d194d00ee3ed8016805300644ec845b101d007600b87db0eea225400e803b007e00a418d831f043e205a014c775127a1dd444a88730052006441a81df234a123c39a83610fb900a63ba8019106a0994499401d802e00a43ba8041251e00744994029803235f200ec775003220d4132877512220064032806900d6163c13c877510e601a400c801b034220d401489452a6e24942b781911ed1005e3ba8019003601a42408017003a15b401e8933115e0cac488856f0882249201ec01d0ada005c01f8041007a019c9cd88a480cf005c01e88a9003a15e4456403d803a15b41958067007a203c4038579102500f600e856d0656006401e8831105615e4419403d803a15b41958559007a178c318803b0082435419d8475087e1414473403d80ce00742b6832b0032019403482790ab21dd401f890913b20d4415c401d802e156401f801d007a22a4033880f23ca03ec484403d803a005c2ac8775007e00f44578067102e479407d891080cf0064032806904f21dd40a38546807b2ae49a9401d8032005c2bd85590eea20d44188827104a18c42f093cb0ff6051c1a682f2802f15ec00c8017104e23042f18775119217242ac803f00824d4c13287bf0eee180c2b688c7297a4e6c45e4017803208b4418847900ca01ac2bd840f091a1564033803d007e010403480171ebe3b6c14a82ed1fbd005e2408017003208b441884790bc21dd441a85c900ca01ac2bd840f091a156400d8069003a1efc3bb86010ada110200ec5c90c6219dc33a841b08ad005e00c822d106211e42f08775106a17242ac863100ca01ac2bd840f091a005c05d803d0076006c00e803f008201a40d183c7105e02cc11a822f08a639047708f611f0a106c11b422f803208b441884790bc21dd441a85c90ab218c4032806b0af6103c2468017017600f401f8e591ca208bc72f8237852e19f42a793c2846b1dd400c8835007638e420d88c3106508b611a822d06a608dc032806b0af6103c2468481002e006405d803b003a010436583c70166105c6eb844d1ba108de1a984810af6006400d801d00d201ac228844f04721b2c0d183c71f0108b611682350eea24cc2e484810ab200ec02092d7111a08dc22887ed06da38c420b902c846f005c03280190af602ec11b848106da1fb211bc03b008239ec20b8dce846b08b42ac806500d615ec207848d002e006405d8067007a01a430382351ca20a541768e6a846b08b43ba89330b921564318866d00ca01ac2bd840f091a1fb43098235046e18cc2d787b7271a19d4ad0888c8c670064032806904f235c2309c77512661724032806b0af6103c24684810ab200f401d92d7111a0db4716813b1da9181e3ba89330b921564318866d0bde0194035857b081e12342408017003202ec01d803f0082353c7af8e591bfa106c3f691fb0f7e1edc90495eb046e22341b68f5c845b0194035857b081e12342408017003202ec3ba801b007e01a423c822d0c0e353c6a98e590fee184c7ae944d1e9609e41198f508c2716fc11a82370b3e16bc3c746078c0e0064032803d00d209e41328eb68c0f156400c806500d20a54303827904ca3e22303c06700d20bda116c4790b7e0194035857b081e12342ac803d007e01043368631045a19dc33a845708363d7c14b8eda88af00f401d803f1bce0a5c6fe422f80760104740841b1ba508b623c85bf0bde0fec032806b0af6103c2468481002e006405d801b00d21efc3db87570eee181c300856d045e115c68483ad0b5e158c11681a31cbd08be23c85bf0032006c034822f046616bc0d08d66890300a44818029126e156430987bd0ee21dd401489450c6213ec014803d00821204253894111c2134c3ea86470cc5184e01489370eea25149a985588af715ec01487d28af700642bd8633106515ee2bd82650c251a5e1b688f48c67156431686130af61dd400c801b00d20994173883526a61ef43b89557105e068440f961b2a6d184e3f6877512660c0c2ac82e700d2019c17b8613003220c4434863306da2234a5192d7121218ec3af463390d201a400c801b034220c47b786cb0322246a309c01910620d6c434457b80d2019c17b801900ca09e401e803b0e7a3ac409d8e008ab31dd400c803f0082214c40e884b0b7a178c132883b06b6213c40c873d0c9252fc9cc93af10861ffc2b6955c8a8f0d34a97452f8c5a0b9caa244bb8052006441b856d0ae254dc417447b86aa184a22dc01913b209943fd4441834254da19ec68b0bae0d220fdc1df03f50c9631992ca84eb00640ef81db0ff502ce0598e811d06113473f402984ea11ec19e84bb0c86151c3e687c90e06424c1af80291212116c192888d088252c40ef880f063652dc944445b805212ec00c806500d209e413a833d007e451440793b10a5e212a014c4bb00320194034827904ea11ec19e8029007e530c22d857b228a201c9d8852f1085116e19e84bb29860d7c32185470f92424c3e6870304ea11ecaca88430882)) (q (ReplayFast.packedGroup 6 0x198a208c62b0e8e1dc429c866502d60b7415e42e185c21924333431583b20c5218fc5df03b6099c1ac831f1cc2112c995878f08211fc61ae864f06460a0c19dc33b29021edc9c547e9866e076c99247d780ea4a4a3e3c1cd03a608d23e0c5cd223911de23b84a88f6b0d6488f909525d91eb626d82ea8e67078c399475583c2581a382c1cf0396087a376c2bd05120682375c63b095119e60ed88fd0e5e0bfa009c0e90951003e0d793650da202a4006800f002507163b781c48cc3035425c80f88c1f0c848f8460b83920af2245c3e708c2122a225c1db0bbe099cae594e4847b077c19185e304ca16f4a9c872f0f7e2ca43068ca48477183c0ef866d0b7a178c132867b0f7e1edc38687770b42123c11e823b2b26540caa6844b03664aaa2f7c3a501de00ba2e5c131025e40322e2c033007238d470986611c65170e0198037007200d47568ddb086e3aaa2acc033006e099c0fc453b8192123223ac0830251108e1f6848c85f70c8c1ac911f0f92424c35e86790c1a423a111c35723b9052e111814b244622aa0a5c33909f217240198035215a4504462811908461bac0a54223844624ec1819163127e192c85688c50a0e1f5c29d88110bae3634233907911222134167831b06b20a042ce88d90e8e11d43f882fb0ada1f944858177223514ee019803704ce0cd48b381f911561c143aa853a8a7b478402b42fb8b760bea29dc03300720fec2df8479083d11d63da9139225d0cce2df8479291100c6036803085f700dc01c856f0a75088e48e82fb066624a43218223124600dc23a89190bbe14f42a18359223e1f343e587c90e061c5c849855923d6202c1a388468a7b0ccc494822312460d141a1880b108e529c43344758446248c47584ff09ae24143158039006e171429e87470f26426445f861712310cce111892322c623aa111c2231016172c19f8033066619dc3df87c10dda1d4c3fd88bf006a11d4211814b1676229a23ac4f905f50cce314891c844723ac19c822305f7488c45342238446150c2e18905053e211c31887fb117e172433b87bf0ea613e4211429f8ba607941a095170302425ca8442238ff622fc111882d0bde0c8c0ef83570b86241414f88470666182c30682fb0e5e425c23a88a686670c8c2e18905044620b414f884700ae15b440187bf0eee431448c429f864600dc01a86310f5a0a047374223806e00d419985430646088c423863105020a7c40242238666150c19185c3120a1fec3f481810ba6078445f8039123216f43ff82230f8e026c45384f905e244b49c547c78072001c47c87c68fff18fca6e47e9a51e015c0f094db2725170e2e191f323a61ffa199c333108e0d04a7f87e8866700dc3188333100a1ef438b931d10cd201619986311007329448c4423806600e421147ff806e00e4317853c8ff742b44754017802e29923fbc017181d185600b86148fe7005c9cf4711802e1c423f7c01723091fb600b87ee8fcb005cb0547dd802e42a23edc01721ed1f5600b96128fa7005ca7e47d1802e4f6a3bcc01724ad1dd600b92028edf005c8d4475f802e4f9a3a5c0171a1d1cf600b8e908df3005c8c146dd802e4532369c01722951b3600b91468d93005c869468f802e435a017c017005d01e600b80788b231a3c2c88fb7082e3ec22c8c41b0b211a3e7068e09082a381a33ed3c906ce0d945bc40f181e2001a220c90108821ea2319c25928a100761ef801c857f012c15f46178b765502309c62b276908a63248228890316ec24046078b864f320b6c35d02d916be2d6868e87c718a45fb43d18c560f8a021c3d1008500f6143803c80330fa400c457b8bbe2c9215ec63f05790b0e31f82c28ab30ca4ab645478c7e2a2a25dc6712a4d12ae1aa9394831707a40c544818bba465223ac66d2411116e316877888af17049d544418c5a4e8a20ec38b2ac5104e32194aa87c7190ca5643c78c5652e219dc35d29750cae1fa933285e700e492842f18b7e1072176c20f2675004606884c100224de2160d52906460cdc4a742b987023f4214bd38923f509d600b95a9233108e61a184d6846f0d3c1a88309046b18fc16040118da61d2c0558011076d08bea16809f042e5172116c0e1029e1dea0d1c28727a5051e038806f0b1901ae89a947080d31dc4390864905c2240416a856d2a59019e27c8cba80cb005c30e960b09da0a2414685a706921a42020c27f05c20c9201fced3027638aa01ec63f06820af201dc38b160d00c627e932e805311e45f2401d897213548e587a68037005c02791d08033131499a802b0791005e00c8031003620ac00b8832803700c400c8833003a18bc00c8031103e01a400d81a10076208425d96150f56521a00bc01d007a00ec00c803110420c8c00b803f00824dc494785b9005209d4032934e807b00ec00c803110420d5440f4031807601ac033806b0076010400b803d10064a3c441801d29620c6c8f987c30e761ef43b887210f6e224c31785250fa219b401894d710b209f432482e504520b54a4392c50d9a0e340d783e3096a0152035c01d002e0c8c1ab806b0c52535c13e8b290e621f0c33c84f70df101ae0358041002e4a3c486801d294621ba035c03b002e1dd43b7403d807600f41ab806786b6216201ec03d04be007419b803b00ce220c66d885905ca224a033c03d03b2097c00e83370b96) (ReplayFast.packedGroup 6 0x4cdc99189af144a18143518891011e0fc43bc8061211128963659101143725248914a178936285c5088604942f499c2b1849b0a36278ca6e89ea917f056caf380c3117d278e4f1889e9423015c4f549e38706278a505c38b07023ea2503c1db25a505b60b6897d06b226424f5c4fd29664ef22add4df0ab6059431249e3aafa277e09f88e69133099c44c49d98bbe33624d7c63b247926b62fc8256934b18ec91e802e933b18ec9bd49638bf209524aac267142e0b9450849498b4e559a4a3cf9f1e461444731494584ca205a494c52d0755153eb02857916a102b64948ffd20323ddc80b90091d9639cc11883d70a9e114c01a80ac9283241c80c493f8c6e12b249ec397005d246e48d8fd506fa3f1a49dc11128e5239e47388a4925b24b449d87bf0f6e1ddc247954d0a865274591493ba3e64d3c5aa49378bfe3e4c1c08f8692672674a898cbe925b2a442bc8a94925718c46524929809601240228e5c924b0724a6a827292470834139492187ee463248fd23307ee23ba475c7eb11d5247601a803900663792319c51b0c65246e1c083871ff9245e0aa890691130e0c1c58fda817b41cc48b40b78186207413680b7017a009c04683c91111232646988c8923314d467248eb82aa23ac48383cb1d1a419c82984530fcd245e12c91a109d12456a9b93f72181244623583e911d5227e44f890f921e17fc76a813f206d243e76c813f2079227e44f8fa6921b23a41754907920e278c2b989de921740641be903881e3186c078490992123f5478882cd1ef924264848eff05923bca484c2cb05a63dc2483c57924c1241630e84ac91ab0fcc06488d50921240e2d496208a5b14b48f448ff9e6639c4288900490df0304040886f265922be0608081265a02ec4578ca291fb09944b2847912c523de439928d2645231e4638fc707123e2247ac26512911fae3f384790fd523be2c68585039a565a475c5f708de11ac20283c8917b011c45e47f588a63f8a3f5c9b3135e26b430989a88fcf270c4de89c112e236444dd47e38fd61f8c3fa87e10c261f9a473c38b07063b02472ceb1070e3aca470c399000e086410e820b0a8a2b1c2db48db8d420c1431248d78d3e4d1a46ad47b09d1234e0de81b50376233c7ac48c99192233e0d593f5036523260db81bf1ea5231e1c3838b1f3123161c583871f4123061ca83c48837001c6dc841b0a6b00dc29a83dd27fd22fe136836f08da01e245ec04b00923bc2028c051038601e245dc5a903d2078495f48a7914e0baa45bc11728cd2076026881c916b22d483583d720a922d61f083d320bd22c67c483811f4922be35986a102ad22b67c783811f5522ae1b7815a915301340608078914f15cc65048a59d620e0475a48a39d7604ac79348a187ee13a244fc13f1d6906262de862903112276144828b0ef21f4c1cb489984ca282a44ac5a329d1224e13382651401224631f87c721821632446c25d07124842441c38b1fd90fc631083f12ad21de41c983a524b615aa40bc817158921e62c6837f00f121d6771813f20c521ce93384ac90df328c05d486984ce01923fec26704ca1ff2433c0c90925218608881068217053c085485987d2131408884e890ab18fc156862490a7083ca9041b390a606cc0de81af1ee506ce4298f6503663e3a429c1b1037e06ec7b447af808a113c1e980ac8b67025c4ac4233846605043d74233a3de16ca007c233001d2146096812b1bdd00461e9844d0021213e2298010909b21344278e4b082a38da427c4170832412a426d0491c8a106c832484b8d7e11442268e88908f06dc0dd8f5490870014181484187120e2c7e3483f85ca12c21d0c3a1005d20ee04d8078907313ec3ed41f1a4b207c401383c4906f23dc0174835854e4332419c63f2b9120c64c6883103fe25da418c9a10526175c3e293b305de0d5416f82eb0d5e27dc1ba83030c9e177cade81310f69005e0268016905f0f7c379482d8c3a12922a0c205042a092a122c437265d080e0b0824500a20fc42a090e504061b34563410f81c2043a415c63f25151bb692181c70dd920a676b812b1e75209e2d2868a852b3d8414a8fea904b04c4410c12b1dcd207e03a80f308ed1ffe28187ff0f8920760618078903301440e380788bdb177c2f68a08890f178c2f085dd15a11216243848500f1205e5738479159d204e23c8a4a8e33389c09d8ece864b0c9438c908c90233014407c02917ad202e7948f410bfe3d22404cb9306c631c2403c8072b56302a403d5b106ca0d8c55048058c7e0a1c1a1909c90070c1c85543278c620c9c60e41858c6e129205fc289030901960328954804b02fc05e802500de0682393c2e50cee491caab42ff83be0d9417f406590121c9c31b8503100a29648b084ed00ca28dc2d895cf144a200c5394727900e1c9c5398a7109da100452284f91016458451b480b8fe22892393ca710cda1a5c9118a37148a0c8c2e48807213213b42778a4d07f204641a78a2509f236641aa954b1ffe1cbc1b78a0703be1c9a403c4fb14c12016841880514e645a45304805a7660c6c8528a4d0a0618dc404850d225e1f343c08a612286450427e94b314de29b403287e5146e04649de83490ed2428415b8a6b2a62281a401c00514dd1ffe2d384f28ff7102c3f945398a065542259d081250e4bb2225c6470efe1dc496a85510966))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127400f85290ba64fc49f0854b07ee163432b80e2803f023c010849f0e52007c35d402d98ce11e461c401f89ca238400f808f0042127c08a802d007a4502071c11521e24cf4138403da1a207dc01e81e521de1a849ea403d81c623aa016c585003e008408a946d093e023c269820f02aa241c3f1874b005a1a84878827101e60a9c4628fcf028a3fd2016c51b00420454a368585011e127c00f84e5041e0554483890b093a086c26987e301be1ca401681ad056a01e401e8099189219ac46281c50c12121c47e940c807b06ac04f8109081e4d440bd803c856b4c143f5421b8b0a061a107d0d101ba23ac04180e303ca43bc350836d0729038e21c9123055a4d4200fc08f0042127c394801f0d7502ce4ea89d3138e26e430982ea803f008424f84e528f2007c36590c12a6e0594879401f8d5e008408a946d003e24244578021022a51b42729479011e007c063890902aa085c10780df0d5e09742698907287a1f8c03c876f04da121c01681ad0166517404c86a31892180c3c987710c120e1c1c090008167139408a807903561abc28d849d093e027c084840f0b5a0ffc05986a121e209c40798289005d02ce35689ff007b1f9c17980b2805b172c79e401f89ca008408a808f003e20740e488c0803f1394a3c8021022a51b404780e304360454272805121a20374a5782c5005a1a841ca801f056a1dbc3f681c900790e5609491230b624f52016d515005a0e4600f8128858b22ac13c80610fb5038ea36806f00ba09bc071821b82aa061e48380ac81c7434406e81a7295e20e2056c0ad1c52051472440ad8282050c811402d82b654543f64021811e008401684d70d7500b601082591696023c16280ad24be4974274887324ce0f14039863f004e00b41ca81870212087a056c02104b2023c99480ad0222038c46a8391036502b604780ad01c7038c46a40ad80420b1412c8b4b011e235412c8391265203c405681b382aa241c41840ad84b202b410d81b287234cbc16cd3bb0d750b16010808f11aa085c0d9d0790d7500860109140821311c404f40e381e251c443794190d3e1b54214935c815b4d4408380ad0046038c350809f268e11c2056c1590211008627284e701e2023c46b8083121e0b1431d88730042195c1bf85630b064cfc03c89a501360b62010c5d30c76020c272851b01e253a41d4941f265e51c416c89a500de4c140a3933f0d420e4447b8021027a051445285ff1dbd00860d980210bfe02b2162c08f11ae23e448781190d5e139428d94b32246488c4f583c50b6a4d4499794710c32189c31f925d260a0b144b18585108223de47b813d028a3ba247bd023027e3b42420c8f70bfe2102487c8d71213031c3ac48f78d5a0d4c49985bd067232943db87c3091e1cec1c6890704ee24b417392ed280523ae89188e78b4e4aa2112c5a30449238692e94b30789235e04788d591aa050409e81451bd12356a8f813f02863782460d535224522fe1b6815a914715e42b98c449113100404f483190623d140958ee8906304fc0988ea68abf497c2af43cb82224e1a082c5ff121222244c640df87d20f2a047c0df0c6e1d7423386af011e0864082849d022a03cc5a3928d09d24344878925f0d42055c4184105811e0864105821301be1abc12c85d70eba18dc08286a328ba16dc04f8429095920c63578d8d09a620c2082c6af04b22d2c3658759020a4ca40ab911b265a245c4518383121d22b608a9238906320c44e389b913aa184c4e9408f811e13ba104d2eb26aa13a2047c0df08ce023c9ef8208811f175c35784670eba363431b86a30d42023c99f881f02521894274836f20ea058c97589488413037c3578259169618dc3659329041211dc274811713c522262b9898890531b2c2fc95e884131b2c31b94dd20ea11dc57184ac83ab0b7c5cd40df81be1aea082c259022213a446a83ef0daa21bc35681590b5a505408240df89a6139c28d84e503aa127c24e82090426087410c928d01be0ac407782ab068243042c28439105201ec08381551077241c9b54829a18218943509465115e1faa21cc0ef08ea448c27e93e90b6251c494e815a81bf03cc868834d168e00ac06f88af06260f14860815511b64c8c2d8843d11d508260ea8209087245023f5c585122e19ae44488ac88730adc50d849f05560d0407784e509ce085410284390cd316c4891449b800e050c20a89188873189434f86a128ca16dc04788bf0251082627390d122810756272820903aa0bbc1518891054618fc07884e50dee235c21c41d58412086410e821301e213940ea849b0c7e08d443988f7264603ec1d2941f0ef2517404186a31d3a0e0c473813f1051126e0ea82090432082c10e80f109ca0d3424d86570be21b2c2db83050b5e4d1c0e388f70c76163a24dc585028e03ec997914083ab19a42728209043a082c2af8219042603c428d84e709a60d34335849b0a8a236c21c869f0bf24d1c4378309223205640ea87e310761faa21cc20b087223822afd5370ac623042af466ba2821b5448280f1144a24ba1f8c38b07063f52104c0f109ca0fc4335820926ce52a41518657268e4a3a335c3f105de19a631f8a108c1319a4304866a87e345041f88a178b4e448a1f8c0f107e2241436a8a17144b18144198234942f0fc436a892e8fd7241c3f5887487e303c42729267142e) (ReplayFast.packedGroup 6 0x29485b802728ea0b6400f8259014a42dc20180230dce118c05f849b26d248b496c856326d24b6495281b2817f21840aa402d8a365002012d223019a00b401281f701de12643d1815f054e19a4138935b0d42018405f81ed0fb5057e012802d03ee03bc24c815f0a56195c1bf93d5017d061e0d484291c4a04b479a415f804a03343d184e5093a00b40fb801f030e09cc88085f902be1a844ff90b5039222ec492415f89ca440424c815e830f009406687a309ca00b40fb80ef0932061c2c689210b0a01844ff863d017d06a609781450435061e06f8025019a1e8c35784e5005a043424c849d0c6607dc0c389ff216a232431f8a1729d1061e01280cd005a12640fb815f8c7e22840c340cd804a07dc31f83ff01be127415b82b1005a126431980cd09ca057c35081a92202152448387e30286390c0a18e351c76386c20a81ad05d20bca0d4c1a90b1a161450b93e083531524483866a82bf033401281f70c7e19a410740cd804a07dc01680ef022a126427486bb00c60d0c05fc7ed09dd009601280bf03ee11c42f886570c7e21cc2b1856b05764c143474025817e17c432b81f70c7e007c365849b10e600942b5824304e5009605f81f7005a1b2c2f8865724be18cc31f801f10e6158c92e856b0b06057c27386af10f20d3c066836b0049057e05f86570be2497c0fb863f10e615ac92e802d0d960dfc35d8685068614ac1b8824d0b6e26bc3f940bf817e145c46a80bf09ce057ca0d863302be4d9c00f80bf0d5e0d3c0fb863f0a2e03c446d889f070616920afc1f7017e18fc28b84ad03ee007c05f86af069e0a1c11a89210c7e145c0788633268e236c34f90b513c609cc0f58924817f4da49ad81a902be4da40fb863f003e02fc48f86ba835324c40af86f703ed057e1f784e9022e12549b481f7003e1aec0af84d7017d057e00f80bd07de13a408b81f70c7e00b49528495265218cc04786bb07de437424a88c122361a8485a8802805b00b41e5849d093221d421f402d83ee18fc149801f0796126401684e50d5e06a4129852b0a9a195c2f883ff2182328c0718277054e0a2437681f10b5e16dc2ed85310abe09cc156838b04ca3db40af8f56855b20c40a18f9c84a706a400f802d0d5e07dc1e5811528da13940778499093a18cc31f80df26ce16344908585220201840d581c729d2169c2d4839704a627fc651863d055a14d42afc32106720cd451f45358a6a0e2c4498fcd089a3f1229ac5911f2a0bcc7cb42ad915e05140a18e2084a70aac1a7816906da58bc01741a983ee0f2c016811528da1abc0778499093a18cc31f801f055a037c0d482b105660a9c9ad9305116e54fc46981ab0fd622f412986a10c4a001c0568933067233ac29a8d4a84a756bc12981e9106d0ab6272863f0a56195ca9b90c127aa328c45081650bb607c42af41a98d5a07dc1e5802d022a51b43578499093a18cc00f80df11a60ab44ff82bd19460a2413981a91193231c05689330bfe0ce42c88f971f3e484c2268b7e855b0f2c24c802d0d5e1ab40fb811528da037c46986330c7e007c15688d70d422324a17862491af056c7f780ad12660ce449b891a91a703bc24e863f273622840bc86a1106f53c4b1788368d5b007c356802d879600b43d148c9983e038a450c49d0a52038c9cd47a3822a09649b487111142158c0fb8499093a18fc35d891f114e02b2016c1f70c7e0f2c08a88a1093a0adc2a48259055613a403193690e2203bc24c88c90d420dbc08386250f4634cc01648c9803e02f40fb863f07960454450849d056e1524158825926d21c442b188a70cd523160e9935a85770aec870933712090f2e1e58517118a23522d2c5a5028604fc6ee48c58796007c356c6af22860d3a1e5c3cb03ee4da400f86bb0a06135c46243cba6d24d6c35d868726d207dc31f83cb265221cc32b85f10d9615ac651944d24861f9a1e5c6bb0d0e03c40fb863f07961a844608477011d0f2e0fb801f017a1aec34382590c7e1b2c1e586210d3e08d423b90b509d20444ad782530b6a41d21e5c68701e218fc35683cb0fd523169ad80be918320cc88d41f783ee045424c90d109dd21d628d81f483ef488c0fb86af0a2e007c1a888d4887315ac92c8165218107de0fb86bb087223520fbc93103ed200e4208875020a04220fbc01f0d7607dc1a48803003e02f431986cb2652278a2d2ce0d02763ae221ec5a50b6210f205fc0bf21c10e8636683a1127902fe05f82ba915f40540a08e3e9157050470648a5860e0d3a444c6470c9219145d14841935611e44dc4839859a003a418ce03070e38023f5c5f90d4617dcad741758d2e1f940ba834d0fcf0a2411a41758d2e1f940ba834c8fc740f41c08ff48e975174444468387063f5a309c215235506e646488d31e9a06e47c745cb8f663a8c0968de8803f172c00f84718a2e11c22e5c01f0937145c49844718d7610e634193b28853050c0988df6841f083c138441b8ba653a21ffc52b0cae4304107c2ab1159007e00f90ad041d0e56472838b07123afa162d0bf0da90ad60e8881c843705046fc420f8dfa007a0fbc1171cfa13a20e2cde702863b7a084c1091d6d05ee3bb9592827325242764109827e3eda047d4b3244631ca016c4890e96023c016849b180d023e678841b1aa100f679f90190272418a010c207042e16da00fc021093e)) (q (ReplayFast.packedGroup 6 0x4e0c488843308c9102604282f50d5a063c996801f24e2037c27b84d308121fac28486f68fd7007c93880df0fd520c628386f78d7e1bda204c08505ea1ab420484fb05e91026042801f24e20964994932f03590bd600f927110060fcc20482c505e9102600f808501ee063c938880307e620c485e85f70c3e4e0c2398409013d20c640183f3003e021407b848d1017109c2764803803e49c429093290d1d1fae35f89b88d5b10cc3564797a4e202dca3446bf90961e5c35f471b869e0d3410c82348b2304fc2c843ef85d631bc38d8c68831f488c0429471031e02140aa932f09f609620c7c08528e2007c04280f7265e055207bc25901921482042d223003e49c407b8085031e51a41f780b79222091c139935525d602da3f1c3f319910ba6174921f2195063e3f184fb031d1f8e0c7849508ca007c938808501ee4ca437ec0bd27e219aa354c52109ca33220c7c01f0bfd0216042818f07df119484c42a987e60aa20c7c08508ca0fcc07b801f09121234938814709de1aa48ae921f260a49cc0c789eb07de0b62354d123260a0b642d682538d560c1c1b84085810a13ec00f92712652176a042c01f0a42096404280f709de4264914408581ee4a94354801f24e203dc12983f7265216342c281c70a0e125424b93e10836168c2d486a512c61884448835101091bde4e189c10e3626f2129c01f0d5249c448880df01ee13ec12946a9803e49c448880df01ee148499492a50a42094e42086f682eb1bf435440f781ee007c938817509f64ca20bac0f7003e4d843f580f708ca007c2ed40f781ee007c938817507ee44049b382d882eb426400f936102ea0fcc2468cc9260a0b620bac01f0a42082434740f7803e49c407b946902ea094c0a887a3922211961f985150551094e3c480f682eb007c07b946906da42f4310861924e21b5423b90bf02ea11942d3868b0f464404490889104a51e8e00f80f7217a186493886d5217e05d423285a70d1611dc563946906da0fbe19e8057114905d600f842881ef007c9b0927101ee1ab40ba8507265208242ed417587de03dc00f817512761ab424b87a30fc649c42c293610bb61fae27d82088fc74d84938928f114a56bc355807111291e8e00f92730d2e0d3207bc01f02ea1b5407b43ef82ea007c93893610f4613bc35687e307de0d3c947858509f608240d6441590a2105475447e3803e1ffa1f7c01f0f460d3219ec33d0c6e0d320bac01f092a1ecc939893b07de1f8c24680c500ba4c1445f8175069d1f8e00f893b26c2148412c805f09d256bc08b817511491ece24a84ee8f5f53ac355433d867a0d323d1c36d17d21bf6355862125c11bde45a8f1b1dca4154834884f1d1d021647a80848ddb050409e8dee8d5b145424443d787ba0f5c821469f88a63a2a161c77905851a3e121813f04ed19ae483884120d519a64ce8177134918f648386339c9e04ec77745ff94fa568a2edc2ad027609da2e5c8471ff116460a28ed28b130e047d645838276384208fc11f0ac70a34017454981060c2409445358c7e1812298ce4502763b92288c5ff209110a62148eeb02623aa20f8c12b027a3ce20d6c80b035a04ac0f844e787023e4221fc1f5093a10fa238c7b30b9604c40a18dd8885304ac09f8f46882b04ec6fd4403a0be0bcc82743ff9e3e3be42ff8f1a87e301841d043cb85a60b347ee42c99e263bd41648f04869757e41754291a7ee0a440b3825485d3091c86542d9911a48441c38f908583202c0988242814302847db42bb893e083a156ce111c9e17fc722427784ee3af2154c7d709d109de77785ff1dc9094e4a4834a848741947de85ff20dd086e109950683ef0fcc24941b386a20d3c31e93d5050e14ac0d941f19d7a17fc77741ef91063ee20f6cee502563d020d9c1970f8e16220d6c80b02563b920d4c12b1d790666abf834e82bb3af4082c12b1e5103ce09f814502623a82071c2a924d1007e00f90ad0df902fe05f8145115502fea358f9c810b02146ee81411d6502ce24c909881433c647f48f8310723a2a042c13b027a380a01ec14f25c900b604180a0804b0fc4458401f803e00940169223299900b605f811528da127c00f802508c600b4349808502aa00f4295925f0cae430427480e3115a0a9c3578287016603ec92e9475004e42dc9f1806f25b20b0408280f32031041646385ff128d02ce05f8115093e00f4860946d003e009423181550d9614ac32b88ad050e497c274837104561abc153854d010a127401686930146541c01394750582231c47f894700720e2c1348fc50f5e399a01ec0bf022a51b400f802508c605540428499005a1a4c059815f23ae241c01e80f3025e05147a240f3a04e3cdc2888e768167037c04280bf022a51b400f802508c600b434980a50146541c12c81470046055435780f3019a0b040598941120e251c0cc826712a102ce0a38155093a127c34988a127364c1435090b50cd6231c0828946810b02fc08a946d0932127424f801f004a118c01684d307fe0214481843d02be083c8eb86210d420c640ae80b30d5e0d3a042c0bf093e0ffc08a946d093a007c0128463014a028ca838259028e008c04281550d5e48fc079834f056e55fc9cd883b11b5066673b844f202102fe91180be82bf24840cc40cd850e07ba05fc0bf0a2e007caea8024817f0094016801f04b2) (ReplayFast.packedGroup 6 0x4b0c04184eb127a140c3128289069902ae01e8499092a125c91184af00fa09dc1ff80d10f4e1b8436c80eb05260bd4257827707fe1e9c36f86e5006a06b4997806f07fe011c8fc81b901550bd61b0803c815702ac17a43ab807a126424a84972446126c1d59471035a53349f884450986196c235866a875700f424d83618932176a055c3610d8501f624d803c800302ac0008e111f6a3ecc03e8e648157393c82f904f00fa3a62000c91d07ae06f400083aa80fb010c03e93810155000600586c700021b0c36887490156010c74243ab9dba04ec71e4383a65e027c043c08709e90d8607683dd20d50b0606a80f8817b4734235409d84ca07ea01ec383007a02746e4403d870600f41b083ab22fa127c16093df01ba02b41839515299a13b42d3856101790b061d5838306c2127c16084f30b4e15821d5c361007a0e0c8be83ab09ba1a3c21485ff265e1524037814727a6163c32d834d0c764b0a1d5d17d0706493c26e86370d1612b42eb83ab004e028c2ff41c7a5b2071c2c245cb810a20648a945bba6363a620e3c1c722a50e0e422803d0d720e0caa888db0f0d158624e820f0cb60212104c6292251047e12e82088237046c08f454f838644fa18fc5bf063d152607285488a6b11a430a4405880a57d2299c5bf291114462f195388a1318d447d44f183023032273c6310a65120e31888f288e71774461446598e211e462141ef908207ba222c625267e152221fc0790ef21f1a01ec03d198e0d8401e80f1087e137401e82ef0c7e0a8c34792c1248110fe1c186b92b9e0a8c1774361a13245f4244433d898e055201ec03d09dd09b693891890b460212121c14319f1041e30d8826814311ac2628154807b028401e917d28e1028605084df09ba4264276917d296649cc2d38489007a4cbca66941f00de08641368107093a43449b8843f25b21afc1bd824284db52cc8b084ed098e1fcc19e4107a4e6056c29a8360807b42648be8489014213b42d885a72966137c136849d21a2127c107884d056e10fc32d9371007a1614083426d814249cc8b084dd067a18fc136443f80a6130c3f94409851205a2201cfad1df20b2c7c843fd829e0fc601d84e71f590286050815107e10286050811521a218fc15586b909da16c4ae740a1823a048484c84ed22c245f4a5985b1091213741f8814f07061ae404795cf06de11a44d2877902ca0284084c817101e0bacaca95d681430284084813f1d36394476188391d5d0fc63c386b88373233c0dc4391898e056a1c1c6810d750c2618487f70c490dee63784f918550d86911927329660484302826d046a507c3bc42f5a09e14447d942c582863932156d553241a13c2137c0fb10324b640b483f084db13b4091808f0b4e16d419e90a3069d094e33e8253184e0d845e742538cfa2c12104c5ad0b6a482c3fe41f594163e341c18fd8829324cc0fa85790ade1ee466a8af90292150a0fac1f50ae6153c5778543029233020fac7b9199630440a48af2807b228c01e41c5a2424494241417d82fa26720d3c26504ce280a0c7c26f04da01e2079c18f034e03cc0978ea2834f04f40c7c18f01e63b320c7c0f302563cd20afc15f104a04fc752415f90423d0a09cd47f268904460e2813b027e38fa07bc5bb0b82019205bc0c52491007e5748e4b025a3d1a00cc01f0166006201ed439188d007e91180f7003e00649f5803d018e02dc24c849d24e20ba43f186a90df902de3ac80b681ef006424c801f007a03dc91186a881ef006424c849d003e49c401e82e903ea10fc37e9361041102de9b095ac807b488c00f8019093200f407b80b6820f172c20140b7a65e13ba056c3910fd900f691180b7003200f424c849f093a045400f9271010a48d405e83f3091a01bc02e84ef01ba43443f6915d034e13bc06e87ed22ba13b43ed85ad295e094c05640bd8486050c15640ad815a02fc44c857910d102de00c849922b500f600c849922b6006424c94eb003e4d8400c8499093a49c43528621007a0bbc982935b254603bc159807700c24da405b848d0a4102de22285b502d21b3201ec01f0d560db401e82d8810b0fdca748584807b006400f8499093e1a2c1a6834f056e04e2016c69f20a1008e21884228033007c938802d016e008ca3492a50032054c23987a2804702dc00f802d081204440428107004600f406380bd013d00f60168111003e02140c78107004600f405b86ad24e2057c0d640b7803e00b40889271016e0bd485e85f707fa0b141bd922709d110269b092a485eb021400f802d031e00f4277418fa43e4a9449d94b4816f02140c780c7016e00b20c7c803010a202c0168085003e200c1f9853b217a51942b086d4816f0444a098106805b021400f82f5005a02dc21d842b0a1202f62828208816f00b417a818f003e49c405e946908ca02da174c3f7220102f6042818f05ea00b405e86ad003e0ba493880df09ee134c41840bd8d5a007c174927101be13dc2698497017a1bdc10b82130d1900b604282f5018e063c00f9271005a42f4204808505ea031c00f802d217a187c2fb818f0f2e08bc290479785521e5a016d2230059142690f823f1e9d00b600f818f05ea021406392710fc6148499484ef010600b4429899d0cd5057e0af8147013d102620484310da91026162943285eb063c042801f24e20bd420490bd0c3e))) (q (q (ReplayFast.packedGroup 6 0xbd62d385ad0e950a461488fcd07163e7a100c3eb04022062174c2e705be263215dc07700e60aea159c5290c764cfa10fc705043e0acc17b42bb8d920e6a15ac4a707da4a62148c389070e3e32146c5bd257909e63dd8fa306fa3eb213bc2771e460e1c790427787123caa137c0dd015909b63e587710f9a47643a8425584aa0cfc1968a3484ab299c1948c088493290c4098a62848f2f5c62180051705019e0338c42848705040a28e4a847f164409e8eea846f10042038488846b0324997407180e2584210dce151be60b346ff420f833e0952106c65d0ff505f60be89f4841319343278ba0840b048c36e41f789f2488c5eb41cd8b7a177c3f441c988ca32d20d9d237180106662e486da832f078c017409b8136302205dc0bb25d9063e1b487d082fb53044d141498766578209cc3031846075c5e541359816075c5db4109995230040028bac8137026c65d4107996a30140028bb081c7190c1ac82810bf64202069ccb3180a585c5d840c3883a1a0cabe40bb8e5a1c5c8f540b385ca0b9c58540a199be30a40eb8bd0813700145da40998b621cf427a408d85062ec2042c36d2b4d01f63f889848077056c1838154800f0d641af8aba8003000401d852b000e0e6404282e900fa02343ae82732b320264343843d043614a429589070486371a04cc75d04e630fc30f8623020e1a9c24c83492a7e08d2046c5ab0d76462203ec5290a561ae445395e0807700ec03e90988117038c764403b8076000431b807d01161964046827325925664aa8408d81320004046803b0116196415d807d0c6e573c48284dd068e0d14106899d1251026601d863700fa022c000808d0436196415d95cf0e8a021417486cb060a41d4aa887fb2b320424088408d8076022c32c82bb00fa000404285d5039a04e48c984708117065401d407d8a0600ea028c80917c900ee00084df09ba00ec40e81c9009a030c3b7807d00a2022c99c818f016608da01dc0510d764724000807d0892021412e84af08d6131426183c305d200ec0468099057651fc4ed8a7d04121eb2046c46b07860d2a03ec051010a000403e80bd29e2030c05a8279124609cc0e182050116426424a84050fa21f74204834c81171e24028407d8002014403e808b018602d409a94210a9e09cc0e8915302fa1aec0468499003d023642888a71e91022e028808501421814183863f00a2021423583bf0986014c0a480a080fb084c0698369069d014602880010d76137c042807d0116488c420941b0365022e18390cf23120dd203ec0510002097418d922309de1aec27b94f91082276c4ee85df0079014600084df09ba01f402680c300a204d49bb95e7031e048c1a740518002137c26e807d009a030c02882b501161aec04695a702ae066426384c5042a063c2b485fd2439023606182470176023427a407d80021aec26f84dd032e51fc0fb863f0136569c1c894f125860d3c0c7807d057617fa03ec34f00021254275807d0bfa184a04dc0850d7600040cb947f244607dc31f809b0bfe1274107884d09861afc615409b8002065c452820d042a0c1c04286bb28fe07dc31f84d309ee126424a84eb00fa4a34309809b05d217f429888a707de45942288e9883ef048c1a6419780021aec26f84dd02aa0cf40ac804f032e4f541a7818f29f20dca0cbc00102b21aec042825d06360d341b6819683df159426c419782aa131435f8196839b17e4069935e838f1774ab541b983f631e20d9cfed070240ea0cbcc7117262ce42ef873e82cf11e408840eb9dda04ec726409b847e09242db40999e3e16ec7a4408580020fcc911936e807b16f4863875a8077177c2ee89ec800300f424d803d000200ec0cb83f309324ad44f7403b80020fdc8884029851a0a241a44001807a126c01e8001005200ec24b84950a024cbca66806f043a08642a592d8807700f401480010932125c24a80990cb60214961850325820d3493882a306ea00ea04cc3f711de4d9c2c28921083608da042c03d092e1254014865b2586140c03ec65b069a1d142758121113a4b02014c03d093600f4000816701d6125424b83f7256a00a404c80850d1223bc2a5865b00fa1892042c03d28e20fdc95a849909ee134c04287890986196c37b4099a692071c0f7408587ee00f495a81b30f12087410c81ef0a964d22014c00107ee00f424c8167256a00a41d1849509be125c1fb850b0876021432d81b30432026c04c80fb0b96163c030865b02ae0554268946f078210fc1a640298002131c01e8167092a040442c804f092e09b426f83f7256a12640dc947102b211ac35f815d03da0bac4a28c2b17260da40eb8028837312541fb850b085606cc1cb82190136082c04c826f087e0e84146834c82cf00f400088c5093248020a4c34d0c4a0a243ee40e38276387201dc03b0157160c75e407d839a08640714001807a02ac03e827701d606e42818495091210140fb80c500ba125c1f98499256a31243c4811d024613ac3ee92db2392112425780010986117c3128167051216dc14881490c6509de01e807d01560fcc24c92b501d612240dc92db0c7906e624a849707e648d49cd82770b46169c0dc883284ef122496d81f700de0fcc91a939b0836168c2d392690c4a06e626192f481d7140401e40ab807a125c24a8499075602ac263885900fa040402785db035a) (ReplayFast.packedGroup 6 0xed49b1907728be3f4a081cca306de22241b085dd0ae6040c3b4877d0efe1e0484987930f6244f45ba90ab0232552c51181ff161d040e2ee86711726488c855850307220a0c1aa82e52a66122408c936305fa292ca2f872d03fe3f5408195d686c331a45d792232156140c1c8835505ca122461d936308f2517c7ea433d8f264e72118c32104622ec4573833d18d508c61b085732156046421d872f0f0208c43b491f5159d0d8657282df175d0d2e3c99502858f02d403390a5058d0cfe19082df85060b9411142c786fe195c31b850320ea43043f281650b5d0b0e25c84b71e2901a613f806884b30b0c5f240b580ce1a5c05a4249aaae0b1c22542478ae6521a0e4c013053904ce16f948a816b019c9118133191a32cc62085bf05d6589c65785dd0ae607241b780b518de576c3b4823b8ee618020e4ccaf18122ed457595bf237504ce0339223026607245f98c0517ae2dc427c865505d6589c31491fb0a861ef42ee857307c61dc422582c70cc907260339223051a0bacb1390c9039108c65d0823b1725072619686290cee1edc24795a5065a18a433b87b7091e1efc3bb87810f7a072416190990f1213dc08c824705062a845d791cf0aa608c4a704247abbe0bf455095ef15c907260e491f1174208ee3b48bae83932b6c3b48ae4826719b43388c0882071dc431685731202112c5d0408d86ae08ea033c06722620232033c103011a048c03386b90ffd019e0918cb5188632ec033878904b231c40e4848907f61adc0998a6922561d4c3df875a826732ec0918cb50b7e545c5a78bb725ce3d0416f827f0f7e120c3a981330841082631b85030949041e206840b020d040e04687070205041e236802e8207023412381070412040a0e1c1c329dd040e14381232b7644cc3c486b704e6567c244841d1f72576c0818248820f091c509808d024644cc3c4820906a2041cabc841c8667048c9ee87d08653407c78684b92051091e046812304b244cc3c495170d6e08242448107083a0da417582ef11d23f747f6835d17622e0c23c8b92820f0d7cadb87cd0f921ddc35e839b093632ca046d223020e02348528bf317ae302c5f285eb180a204489787cd0eee1f0437d8a3482131e043b4410785d6023431b805f214a140c252839903ae1ae43e285d7176e57cc1758637020e2e845c98a23225e1f348ec87530eee14dc08485cf2446091c04b83fb06650b0e56791f1172509560c69104811b023406d41f78ae60622075c2830b7a0cb431882df09ce4992046c08d06a603ac6028bf310fe30242ef85bd0c9a447c3e687c90eee1af49a98b2103ee1d6c93f831b04aa3004925928f0302078c0f383a50bde0b0a075c0eb01360baa075c0eb0367041c17540eb865a02341a985bd07661f2435e875b09ee424c2ef820924da183495782fc811b023406dc13505d5034e1b295e305fd0236175810705d6177c0698c090c5216f404680db0f161f2435e95f709f20cfa06dcb7118120e8c05a9099100e57ea046c2eb1812017c36d80db0119034e175809b05d6017c314832d01a602d404640db86c202d605a92230f12553c08e87d70ba1034e2ef85bd041249b41a593ce811b08240468c05093e2b9a046c4970412201c88f87c90d7a47cc2de896901b606cc22f405f81d6017c3ea80d321560464075801905d6134c6448c050c8e02341a9836f17622b9c1cb92a705060b94396847b0e421dc41be8caa811b03ac00c8c0501a60eac531832914c6301408c90a520ea488c3658c6b07f230f465585e70b9a149c0468a06875703ac069863700be0474090850303fe1b2c40f93df265219a404740d381d6017c3ea80eb0032134c06982ea86fb0b540c695370ada18220ccc5eb03310aa672d813484eb172460c40eb832a03aa12ccb4d2a2e5702075c2eb00be096435880eb02461e248998b4b04ea13dc24c81ed2bb60724314828d0c8657cc33a87b720f60fcc88f427584ea0aa219fd223048d0aa600f82f509e503ae3588259070603ac911825907061ac419f909909320aa418d813d2bfd0aa684c84f70f12046491182a92a9e0bac40381070756026a19fc2a90d620bac19f853f06fa0e8c1b0862925e21edc83d84d908ca0d2c25144d9a0ca1264298443baa9a10ea1caced302563ce213bc395025609da24fc08d264d126e63786391881117e146845f01b613e45eb44978bbe4ba21cdc497073630f224bc92b0eb613e4597445f851a19ea20ec41d15cd11161a28728887f0d649fd869a883b2bac20e8ada887b1a74ae3958e87d70facb00443baa962a82215ce2b0286409220ecaed159e1c3c4b444098e621f0c3ad4405a8fe031c9dd932e81d703ac162849920d91006ab7834c85730ae480143ffa8de1c6a1d0c61f07410fce1a987d08787391c34383c30e310fbeadb83eba12a0bfa11fc591047e40921ebc7e509da16d40b443c3828204f46f543bf9e7207c40988ed3093240921d9d12127ae19345d043ab8b7a0eac33d860d0c221edc83d912115da473c60543ab8cf61edc83d848f05fa302c60293d716e10e8e29f832d06c32fcc1b08c0a8707488c1c143a18c461cf484d439ba4a62d221cbc32118090e46281891287131afc45c437d8a7e019c27c8c2f0a1a30aa1b0c50d17c90d2e4048c1d0a1a2e8219fccb519121434635433d8e9e32aa17bc8072005)) (q (ReplayFast.packedGroup 6 0xf602f80a1007a03ac5fc8be30b7a0ce45fd934f0f7e1d4c3bb85e10b7a488c5ea84f908f244ac30b82f10c0228cc1cb8bf481d70cb407591412446046461884f925ce2e943db8355091e4a9a075c32d0b7a03ac1b786cb09fa0424314934f0f7a1edc3b8848f032617848a081192a962e8c42f885d04a9064e62f8247172104261968ba718664504141835509f24b9c08c926281d716f419680eb269e1edc24791410232552caa68a9e81d70cb446e88d915be023491184f9186500f602f80a101d600f418180ff0c8e18a419c84fb24462f6c27c92e716ee40843de82e5069a1dc43338ff30c7e134c15884a8807b00642de803d06de328c36586190a860ce408483b5047a13f45ee84fb224612a427c907727d6415c1619058821316f45f68b6d0c521c9a01ec5bd02120ce401e934f0f7e1ef43c087690a86195c365835303262a6403483ab1511064e36583530b7a4d3c3e1873b0f7e1ddc132859f071a0b9427e8b6a807b0ce42f08abd04ca488c5ee84f908f200f2084cbed15622db431482e506b6099419c91ed194903ae02f80a1065a03ac08483030c5213f40c98bc310d62e645c484fb22460ed427c90850fca41dc806820d0f7d064e141833d2c2d042618186290cae1b2c651835302120596141819882132a9c8a09223023209d45c440eb80320594084828302ca0d5414284fd0fb20d5407582830b7a0cb4aa592650e5e1cc431787810f864e2c27c8251185a31345248b330a7a311a084c10906de328c30c862109fa071c2de832d228213ec8918119023a12941fc81070732064c9a787bf0f6e47643a98781091e14dc25d82c50ed22e1c27c82f0858b2e5c5ca8a1f0aa60634399419397362e2c27c92e7225a0bc2084c5bd065a4504911811903260b149a78c190f7e042455242c5865a21b44388aa9171613e40464193953a30645cd41658b7a0cb40c9828302c90a163148199858e585a0b2c6cb06a60dfc32b914109f6448c08c87e50b5e49940b286272181064e36583530cae328c2f885bd00ce2aa431491410756046432f8a86814302840c981991932327c5ff88df11c6319464a89d9065a327412ac6290ae6191465281890f7e1ef43c087710aa6154433181af076201520ccc19303320df20f1c1e329be05a20ccc1930142017c0cc8bf917c6150c5fd89d90b7a18a42b982850f0a488c5ea419985f609540cc42858f6e41ec8ce87bf0eee1e043258551089a523212ac64b065a4504911811907660d8c5d38253058a2e420cccc91000a2e8a0c9c0a10332064c66b8c8519ba179c66f85730ed21dfc3c98cdd2446514c62d420d869a0d3c3c08255295d064e02f80a10332064c611832d2282488c08c8bcb18aa552c27c913b25cd064e0c98bf10a86309c31487690efa1af4911878517c1064e1968193050a0ed427d9123244641dc359905b202613e41a688b304190b1627c847908e50a161968193228213ec891922320ee314427c86b30589064e2de89d90cda31ec46888cd190619443148573031219dc3df87bd0f021ddc3b8844b0aa61804aab8663050a0a0c0d894610dea09940c94401a01e402c25c8f06874b1f64aa542978ada5582050c05f01420a5c64c8c9f17fe32742de832d0c5219dc3db848f0f7e1ddc3a98c650bc24504891922302320fe45d58c3709760a0c27c84790c2e0bc452f8581191e0e5e1cc8396852f0a5c1becbfd1752001464d4297852e2fe417dc84317490a5e17d8be317f618a45b7887d09f6448c91187e50b6a16b45ea84f90f0a0a5c94087bf15660d4c3bb837c85f7177c359832d09f6488c12984f9204a0d341d5864105f5094e61980051701028602f819904a602821cdc48f06ae5614af5425384a6308c613864707362fc2129c13907e616f4359914109f6488c08c811d0802075c1d28252880358b45e78b8f10ee306427c87db155a40940cf958106990fce64181d7173d0b1682d906d0982114c78e814d1d29066602f81990d66450427d922307e6143483682c5046a14821f9d59d1901066602f83f30d6613ec911833908022fac18180ff03322f6a200c3390b7a177c200850d0db641b427c8bdc88030ce45f68bd306f213e42b68579204a10045f343f380be0cb48a0811906b21934395850d07660c0c0028b98876716f42ef912124da1f2430693f88757448c2d695690ff50e96141832d06a6488c8a08119254e1cc43e183a50b9245e21d2c32d24ca19ec31484f918b10e8e6128c21112e18fc8a084fb22460484a5987e50b4e1d443bc8c1302f215142ad83d6873718a42f085bd09f6488c5f084f90f0a1efc3de87530eee1dc4178912b2b06185c1cc8a410ada4fc460a43978ada4fc2129c32d2282488c08c8c5909f21d6c3df87b70eee123c1cb8253254d0e5e2fa894309f6448c91187e50b6a31641bec19f234e167a1b0c40b09f6207c9de8ae327be129219ec355058f164cb0a84b50e3e08a211ec769278e4d3a033c3570479017e033869700bd08c61ad907e820718b4a9e40b5a35a1834a73405f80be429405a405f858e02d402f8c8917e6321c62e8ba10bba0bac2b99223215630bc08c83210b7e11e4b06954a80bf0b1c05a806700be0bac0818c050a862f942ee85730ed2488c3bf8bd7101e0cf2081c23106de328c1908103176231ac655835505ca42ac281839120ea) (ReplayFast.packedGroup 6 0x474090831b0d0a02c40758347020e034c5fd8a33107e2dba083d4b317c2226c52087db0ff61de41338097110e19743c895310dfe215a069c5ad07f21784897850d0f9a1d5c3c0877702721da42a180d308f2167c22c825d023e029c08340d3945e2dac06984b082732f744438a3c81d7448c2d685b507f20e4418d90ab023a13f4283863706920d8409c80eb17f62c7c5b794d122f61f2a09cc5e1184e2f8444d8b2d16fa16fc23c87db22f605dc3c993bf223503ae2f0912f0a1a1f343e587570eee03ac23c83850b3e11642a1825d014e482c083c1e90fb503ae5ee8b6b22f62c6a058c391063613f485580a1020e02c41a38273299a03ac5608aaf13fa143413380971c1d03ae27e813917c203ac520413989fa041c286837306be09947d440b189fa041c855811d22460e4431b834901620d82083cbff15662f540b982652b8644942cf40b1a156047428380b11582208c55e8a890a1a1f6c31682e702ee1cdc5ec40b1a156047427e85e10a0e02c4323810717c2226c59685bf04ca1f6c31682e702ee1cdc9d7410789fa02c489183f90bc219bc897850d0f9a1d5c3bb837305de0d7c6d08fd901a616fc23c90b10b41034e1728b6a8163309c5ee912f0b7e11e40bd87cc81432fc45f68391063602841a38a31107e2db2050cbed072242ac08e850710f61f9427e91230c6e0d2458e836102ee18b4173911b16da15b41ae8412800f00f402f916300be00f4003813901420c8418180050a0e119c27e8b891732571451440a18606190c00290ab02322e6458985eb0f69001e02f803d0142222c00380d30a0e119c31b90ab072213f4a66831b07e6083c0eb80b122be146c0b38b8e816302c415582b70c4a21dc083865c841f2a0c62c81db04ce088c443419fa49a555a069c5070c6e42ac1c8912309fa046408e831b06920d841f985e101a6075c5c78b1910ee16fc23c87e502ee446c2b686010eee2eac3d8852e81a7178462c8943179e16fc23c87e52a9605dc16d40a180be00f42838637000e42ac1c884fd0232034c0ff80a104a60c7c52e80051441028605091230b6a0fe418d85df0c9a143489787cd0f961f248ec87810ee2424c25d820f087e552c13e8a2b0ed2200451387e5033e5402107c4fd29664ef403282ab056e1d44875881514ee041e3f2819f07ad0286050912307f20c6c2ef8359223e16643e486792126552c50f40d381a60e4418d90ab023a046427e91230a0e18dc1a48361020e2c340028b42820f041c2ef850d225e1f343e48781212610fcaa5827d162a1da441e8b110fca05dca984107967a001458540d3a4e6448c2d885ad0b6a0e44342831b2156047408c84fd0bbe18dc149828106920d84069820f225e1f343e4877721260bf418083530b2e041c0bb911b0a12156c8d3420f8f6a190c3278ba681a71ed4050c6430c9a3182003c4fd0142141c855839102320c6c1818139000e190c2cc83ef15a62b7456485eb225e1ed43e68a932a3a119c50440a189fa42ac1c881190636034c0508b01041e2b645668a0f0b3e076c111d3912a49083e10781d7171e553439787030eee563c2cf8a5681d711e418a40a187220c6c0ff80a1041e088c2df823b08f203aa11dd5951681088eaca8b36841f320c62c84790b7e03ae1cd878f2b25034e89183f907220c6c85581190af6141c11d846701a608f456195d31405034e89183f90af6034c07581d71536083c89787cd0f92424c25d89fa841f0c7c50040eb841e161c2df93a081a7034c07582230b82294a11dd12307f208ec11e8adf151a190c3da423d81a6088c2df8c32847719341ac911f0f92424c95382ff05fa0a04543422383be0d94995420f985a03ac565420d9c5604b479c41d18a9e0744a9b41e983d2083a0fdc933198905961aa8164807b00f40f1d0ad00bd071e19c8ca483330d7c2e341738c8619345fd41658c520592084c6290c86587a075c36507d5028658281d7155900f602f80a1007a03ac5fe8bef184217840848abf06de1b2c612854309fa1da42b9819917bd04265f78c250c8e30846128265112e4504911873d17be167c5bd87930f360d6c17287470ee21cec1c683a306622caa075c17318c6325c64d85e1064203ac1b786cb1752324c27e83550ae630d48a085bf08f204643008939254d03ae0b98c9715c203ac084417382e631fc49a83030c8e0c848a084fb2246071c08c87e515fe0dbc5e486cb06aa552c66790770e5e179c1da8ffb0f0215541a795650699071e1ab864718fe450489181192a9a1cb45e4872105060b943a782d5199e063432b85ae82e700640b9836f19461b2c30c862109fa0c840e3828306aa07ec10681e30ed21df43c190930e4a4a9c114811901ea055a0f1d533119629548a084fb224604643f285a70956078c63a420d99020ed427d912326c641dc9f59035206212e478741fb924e334ca99914109f6448c53c81190fca169c2558cbf03c705dc0f141c7978a2f345ce81c7171a15cc3b481998b7e11e411d417381d60c840848afb15562b5c581876922821df408c81728213488c08440eb8cae0c840758aab160654cc8a0912324460eac50681210b4e16d42d7834d24865102075c0eb0506088c1d58b6481d7488c075419380d21cb2084c265064203ac30781fb0e5e31e462787770b3d03ae1328b9d171a16fc1cd878f0b3d)))) (q (q (q (ReplayFast.packedGroup 6 0xbfe0a4945c85f7052422e42418292090217ac149267d0ba60a493ee85b7052496f42cb82924e0a164c14921bd0b160a4937c8577052421a42a9829216da14ac1490c4909ae135898a842b08544f9428f84521bcc962424b86725442122cbef15ae0cfc5ce419f833e0912124c6292bee1ef43b8866d0bba15cc12483e2848b191412242478eee5522122c5dd2bc9090e4e6912f138108de32d94c90fa64ea2117c4072af50876a688980842f26cc23c89c080e34a3c0384215936a11e44e2421386725462106c1d30575038e18e80e2811b0c8c04641498b6213b428193c5029103260648382829313ec0a441f18ae2151a0f6c06300ba124a0d0d2430fce06820f2c8f52505074615482ea835b4bdc223406b85920b2c035418f85d225b4172897682af055c324864f13ed055e4c6864313210556121842a829726ac27c89da825b3dfc1e58f1281670e540f882c48117000400c403b80760832043c5b3136502064a7895d129a00144ac407b8606262c4f98005133d00a632193a50ccd0086177802124e600a2035c2d31ee900ee09781411bf500a6035802906a2084c010807b00762d1c04540298076013c014807b804201ac01d8b4700f60d340838395007e13f498c407b80762d1c0358021121a01ea01dc06b004200ec059803d004200ec03584af010e0b1c11f808128fa08dc16d821722b2091a043c03d004200ec03584af020e020603d82c728fa031c11f82c7072a3c347698f5b2662091402387a7036e406c80380ed0dc900ee0358021007a12bc01d918b0c3e196c26d85230a3e1334065949309420f9c2828cc921da08bc230814b02aa056c00590d10c0a4bac1b481072056407c7e881bf0ddd00ee01e806b01020d341a8803b010e45841a64087809a063c043408180422d34040412b89b6039e27d851e81670d341a882130117048c20a4087842a12640e884cd0c3e15048ac921c810324347e8407b85f64714045947f1fa101ae17a806b0c0a00841f8406b807a008409582f5069a04b403d84150852471404381010a464cd43c480b300d61afa03dc03d004204ac17a834d06a204b40f2803b01ce055c18284150852086410e83ff010e0304040947100f613dc2e1828f0496112493a93a703da4e1420784e1252a22a420d81ab0b0a06b445a90b908fa011c78b412d968e00ec09693df21a20a54291851f00ea01b488b8505091904b65a3918b0c42533c09642fb827a3b22096cb47052a0552095c12b00420bec17a412b921a008401e84af1e6204b409581311c3a3b247fb8087168e12647f68f05105e3fc217dc60507e10bd601082d885c34cc416342dbabc232e428742c78dda00fa162c12f1d510b0e75e813f1f790a5626d918b099a148c32d83b88147465c0514247818e091ca85428f82aa055c26680e700f6092ca374285882e206a04cc4f501320bd2043c087073d046e08d921680430084167803c8417082c10e85b681cf0a3c07342778c32133a128c0472c39008601086b8805b09dc01641d593be030a059c2510166075213bc44d08a23a1a13ac0c504e9052e2e2814a840308042ae814684eb1184161423384663e6a12ac35d0c9e470497d423786722862119cfc91e1239d441c8f7883df1d7412a419986b20662083c331020d058e7e5813f1d7d008601e802101e7101c83a909928f61e240a885f7080e11bc28c86ba81e315cc2bc8aee804303c401e8659004218dc0798b4709a2133c24c88ad0a1e32c43af40f3804218dc357803d01e219640b1836d01e612a423b84ad050a00045a4416380420bbc357803d01e21e1c343850b0912575c48d40f1804200f432c863701e603c45a384cf27be22b40aa886f19c503c607980210c6e00f417786af0cb203c48af84ad08ee573c269827d2156046499f878706a60db4351814f27ee14b4142816309da459c0f7831b000208dc2b6830305ce18b430487ab21261c5417e829d102203fc14a41d1968e126426740f38a06008202dc3df00a9008613a8021029e00f49e28786804309d45a386bb058a0db4351834d01e6145c1b6834d04660bbc01e95992abe008413b9107018e0742010c05b069a08cc177827704e64d548538020858b1c2401e42c387ce1242142c6372776135c4944275807a19648c586ba84d70b94181425d888e4bdca1d425583ca175c11288e70b6d094e80e84bd1e1509460598b3c848f031c135937c820f0c8419c8b2a81bf037c083423d8c5a0b8211dc4b709823c22051c0a3150a02920f1c1e31f15088e70081431f15083ea878143026237d20f4c1e9027e04c474f41e99e5e3b120f1c13f1d6105ee1c58381028638120bbc1771d8a04ec70b4177827e050c6ef417384be296a0b3c471060e378a05ac57305ca0d6c05a412185ca048209cc697000d04861ad838c823f450c003411d8f6e41eca684107a3460f32075c6291835034e2b6899c81630d7480140a186b617a4959403d800e450c02f402982461be49ec400783c600f402f9163000e00f402f80a117d613f45fc8c230c9a14342f586950f961dc49398bdb18460c0c5fc864d111e141c31b90ab0722448c3f283a1023a1a142d680b1069242bc51d80290ff6025c21e8abb16ee19741729531055e3862058c63703fe2c9c1b08b7502ee1cda050c05f007a001c44580a10a0e42ac1c8912309fa) (ReplayFast.packedGroup 6 0x3be40138f2900c23efa013c0171f76009c0228ef906f60ee403f80551f21009e04f80371cca51c401386e90ed61b9400b8fbb008a3be402380dd0092016426a4027806e399406080451df2009c027807701f21e9c1608fad08060b4c0678ebd1e523dac91f90c30b2a1d542314077802e3eec02283b31df1013e00b8fbb008a3be401b8e6502a23ca43308fbe802f00dc7328027009e3ee400b8115022e3af408280371cca05441f8404f808a3be401b8e65004e013c75e8fbf00ee05447d683811f22045c04f87a70dca1d3405580c1028a0ec204fc37b014901de0ae804f89320372022c0371cca053479491fd006e39940228ebd02a63eb41bd8153029a017c2318b472b4e545c0e84045806e39940a68104806f00dc794837b01ba011477c814f1f5a3efc0278fbb00be12bc0288fb926620ee41f8405188a20f7c26a87610eca1db46b68512809f00dc79480451df23efc0a78fad009e008431f80dd014e0dec24c8ebd015604f49988fa31f72114402f84c72b4e02f41848050808b008431f80dd006e3ca41bd80451f220ee49988fb900ee3eec24c8ebd027a3e8c1518fbf00220a547da84c300bd01de01b8f2901ba01147c883b926623ee4010863f004e0dec1ef805f095e13543b086df0f4e3af4861945f106a4c32022c02101ba00dc794804506f6015403b84991f7601fc7dc93311c2205047d182b7108e027c37280fd014b12bc02f409fa88a0df203fc3df00be12bc6c580fc80ef00dc794805500420a4c12e8ebc80ab0b7407a802101ba009c16684031ed6015475e80ab034204f4126824f1f460b14a6684eb0291015606e837b0932017c26682eb0402486a01bc1a9008a0dec06e807700fe12642508f551f22017c7dd8fb3006e06dc25783db00a90266155829480ff008409782b11f4501de08c802102ba04bc15b8fa280c312e4417403382c25212013c1d300c23af40198fbb004e3ca40a78ef91f7e037400ec01d1f724cc4055406180663eec0138f290356074c0a78ef91f7e037425c84a11f660f6c128403380e601dc1bd80dd09323af40198ef909d2012e2578021052606b2019c0271e5200cc0709334809310cc21b8fb901da3eca013cb3b023200cc024807706f6012c0058e65004e219c8ff4027823206ac03780771f7201848ff802708924c4436886c7006a00e406e837d1d79009e7dc807f014a027c01383c5095e026477c84c51f7e3eeca2c91bd09a9026606a80f90dca0e1c9a58fa304323d52030c3d907be3ecc3d98fba809751c48fe4033806647fc019806f00c20262019c0dd0396012c7da806f265e38447df80331df206ac26081d302a2399422994770da21b8c15f87a702e1074e02482dd07e1072e02482dd07f9012e06e81cb1c22103c7da81ab00963ee421682f31f65012e0198fb500960f4c0e98e2e8397103c7da843703963eca0e9cfb5089a3efa0e5c1ab05e505c69ac8fba80933e440e983c30796072c7aa803700de01dc03986c91ed601240d586c50de203741eb932f1e5205c425081a882e33f047aa8fb302e207cc05243d79f22072c0e983c301ba3f041eb843709c50f5e7c881d307860f2c0e58f55006e01bc03b80730d923dac02481ab0d8a1bc4a24829300410f2e7e0837b07c20f747dc93fd1f650f0e7c883b99c2202ac8ff814128be3e8a1d9c0fd09723efa156c0c505590ec63888fb486fb12847d9437b89f60372161c0072a560df4a3a41458022518c732840f28e103767de82c3028a04c40a18fa31e523844a2f80dd06f61dec1f8437b85863ef40988f29028a3e8ca2f8f91004218fc0a18e11076239947df84ed213245f42d382350d163ee4290845106f50ec616581510b110eae95b82cb01550e8e1d18e6d1fd6113c7f343a3874639a42268e6a874711443fa437f86fe3c02130c1d904c214421d0c19104be0764391407987ee01e40e9922a873f17a40c8870a8737006407343978ae615bc608421582ca08520d6c1ad0f4d0e560279204871718dc18a436586da008402f8659258d0c7e2e0826702231c0c3bb811081c70d64071427b8b7e55220e4c2e712a9038e07184d305020c742ce87170c5a0b9c0e4426f8c52190cada4263807a26a210ac32303be469424787350e5a1dc409086292c2e521c13186ee83cf09bc2544199a68206620afc35d129900962838637004a49e208fc2e70051044622b816b0a11009626d811f0d5e146c2839223022242b40f384ef042a0092088d2230d5e146c28384db02be1b04088850d09de079c4d484790049044626d815f0d8209ec91184d30bbe141c27690ad0b4e269c088897108ce20ac4a8831f1329044631682e700520d744c0402582221014a66932f08ce363491783750049079e27685a703ce13ba13dd0ad1381057e91186af0a0e09ec24e83c302be1014a66932f08ce3634917837503e909ee27784ed127e169c0f3d3df01ba20ac05640f181e209ec57b857915f103c657980f115e106660cc8364832f079c0cb4385885e1094154437f897a12e47f3437da7e611ac2f9888486cb2ab41aa8ac086c3192497142e183ae28a2129c2e1016508ee200823b04a509264be8543049226821a8cc7f04ca2b5a105c0c5245105260a4820a869b052491c43498292215219ec1491159080e0a48202862b0524ae74271829209c2182c14921b1)) (q (ReplayFast.packedGroup 6 0x2aec3148ac109b6557c1d6813d033e150c03493c1156101a62248abb157a18a4560813d09b6557c1d6819f0a861b2c1a9939913fa49c404f83c1077a19648c58a9906e201a40a781531512147431f80bd27a612a404982ab0a76061a083c673020e0cdc02b89fc827b2af41728a98825f13b407680208253099c0244067824e019a002c96f000a25b208dcb472315009e18d802681230d0c11c809f216500b6a5984ef09da0a54048802c822f18fc13640e184ca0002016c02d01c102f601680bc80f300b403c4115805a065a087c02d023504160168204820700b424240ed805a1fea06cc02d0fdd033e01687e4813b00b43bc4067805a1dd202ec02d0edd014e01686d2809b00b4874402f805a00ba022c0cf0d2e014c02280a5009a150c5b68ab1016a2fb2026c045014a0134029806700ba0d5c1aa8a9c80cf2b5c1a881b91739017602280a5009a014c243805d01b22a7202ec26500ba07dc04e8b9a80a7011405286cb06a60db41b780670abe040c2f8865700a603b2081c8930be2195c5188b6d15621e5439c812117d9019e365836f06da0d4c2f88657008a02940108293009a03b40298b6d15622fb42f194bf04ca0a5c0c4405380ce014a076c2451901019e03380d981822b52029ca9d00ce2e72026c33906422fba022c6af009a1b2c1a9836d06de17c432b802103fe02ec02980d9008a1cbc12c40d9943e28040728a30808b1e5454e80451561014e1908335146101363578053009a02ec5c9404d8d2e03b402680e501762b3a026c04d0042040c06c8abd015615b402b8396820702d455a404d817601340228ab104622fb2076d59900a1014e01081ff00a5039619082df05d5017663b833f172d014e34b85430176293c63b826721c62e5a026ca1f140202d4529402d81ca0144016805d009a141c28e404d804a00b6026805300ba11ac0728051007a1f843fc80ed09f600b2072c0e508d21ae402e804d00a611ac1c440ed89f203b2031c253047d0176081805d00c6488c856848c8207488c0f640f384e24382076d2230fbd039626d839481c74d8c25484a7099618ec22140e181ca158c094402d805a1e7a06ec2731602000206cc35b06aa2af206bc657087103560b98adc81a7125426740cfab3200f205dc5f7215a02ec02f40c185060c8c2de862902ca5854932871f0f56521c2be828e817b18fc3bc8294817703cc8c440ab8ca609948fa839f0efe165c1a540a7a92a1dcc24040a5a15a1aec8e4805e80d34d4c03487bc813f146428b8ccc8117041c8569141244613b408c85a707f2022c6408c57184a0c0c23c85bf0bc201f41408bcd16ca552ca41872f0e5a2c0c3a987770e2e55242b6809f03f618ecaac853302d604ec14c409f8cae328c4fa408ba4464504856808b165630845f78bdf16f6192403f856d0af215cc60985430c76195c17a8914811752cc27685ad2282046491190ad020e470c5b2809f0cae1b2c1a982fd0e5e1cb43bb8721014a022c05d8b9d171a2f240b585e10c2e16fc23c87c12a922efc0698a2c814b2d8459f8b35162e16fcaa486492561027e8e1809f16c22cfc59a8b1716ba16fcaa58573048e1cba04fd625013e2e745c68bc9178a15cc03f409f8c5a0d54aa584b30e5a134c38b851d053a03a415a408b85021b2c1a9819305f901fe2df8b75275a552203ec02112ed01de2668277101a1292009c9f713ba27cc4ae807713ce099c2e0897b05ce18b4009923122e2475c4e889c50ada191c2f093ae802727cc4ae89b5012e25ec316807713ce173c31a82670b820cc40128507002605ac88d856d00fa07f42cd94e3132101f6380917b1321004e04b862d05ce099c19881f90e021c5c00982a080ef25ec22d89f680c3075c4c5405586aa267a028c05f003901261398000806f190c071402783b20c7a00ec98513ae00744ed83390b7a0bac35d82e50c524d3c02487bd13ba1dc4938955713a9007601b8953004e01444ee899900aa276c00e807c80ab0654028c999130a01444ed86370a7226644c2805113b6275c00c86370a06079c85540518642275c17582df12ce19cc0b286bb2442271a01bc9d7006e26644c28045aa660baa01bc037008901264ed89d729a21f2435e801d272d01164ee82eb13ae0cd441f8984806f275c01b89db008a259c1b594c505d61b2c4c2897302062752022c33513ae1704133804506a6261402489d50be2195c130804f85d61ce4090404993ae41fc175404593ae1b2c4ea82eb016a261201bc9d704ce07cc339803704e61aec00040378d764572013c5031b190076911814a802f1864252401594fe000600e8f29002a3eec00b837b01ba126475e80ab027a4cc41658fa31f7e3ee47328451137211ac4eb800101164b9416189dd1df20c1c1178fad12ce35b41b386e32875007606e80151f7612640d44015802e3efc00a84af09723be40868ebd02ba02ac09e810f1f4608b41f840159f7e134c00b837b138e005401384cc802b0eb41bd8fbf002e271c2698d7b1aee03740138ef9003a0bac25084cf1f66190432c865b07b627744ea84d51b821d8c00a80d701b21d041ce87a50c561e7200ec0dd1d7a00740ae402781ba005c1d592b71cca3af40ae80ab027a038499884751f463ee418380511f59005e1bd80371cca009c7dc8275002e01141bd84cd00bd009e00b8fbb008a) (ReplayFast.packedGroup 6 0x3e473c86e528e21d3436b402b800602cc01f801b07d200ac17680c700ba02147ad402b803600040d781bd036a3dec81580331eb5006e0058f0d00063b4c01a8047003639e4031803f0166406c01c90290d8e11443688e2f23aa02bc207826526323e8a00dc02b00063b4c00d80392036145409f902480730f648038003092a08fa00dc00b1e1a000c7698035008e1b0c01f80b300361b7c231802102a21e9ca8a84af000d00ae0018ed300163c3400e804b00a1006e00182cb007d00364e784f92446098a001c003001a007424c802102aa13b41c1922322d6033c2d380c724ed0036001849902aa0324290400381ce002c194901f1e1a40a4023801d00be133413b80030942401c01c83db09aa1d843b386df232203f40d582e3284a3f42001d01f00163c34023902502aa04c479c8083094a0a941f2901b07be13543b087670d9e1b7c07c8003001a4644a2c81ab00ae39e408988a88017002c00d802b021a039c02f402b8036002c031852300a1006e005893b077d002e03c901f095e010c80383db09aa1d9c3a687610d9e00e4015803b0036406c40d847f081e51c40058e7900b602bc0d582690456441c7d1401b807604ac00d901307ce219c01d8079008610cc05a84a6807701e480f84af0086401c1ed84d50ec21b3c00d9013005638ac142901b00e211840629377007501c601594771cf1010e03c901f095e00ac021840f103602ac80d40438036404c1c98079203e12bc01584430c7601c480d83df103613543b0804328e238ac20c902509420b1a038c01b20260e4c221863b00f204ac24580430ec2018c03884a102a9010e0959029003a39e400d9013099212bc01586cf0eda4c4405785131e7208ac349814f021e0bda00dc079203e04ac257802b07aa13543b087490086401c053901b0156006c17540ab886210b40aa401b814e406c2578079203e0f5401584d50ec21d241db838f0086401c1dd8767277206ac2bb8057003640ac000945b036a3d6a053c4af005601e480f83d5205213543b087490776153402190070ece1d3406f847f035615d4844902a80f301e4262812b005601141df80a708d60074638814f01622e4a053c14d256e0b2c1634079898e04ac00e83bf0042018c138814f019500ae03c80ab005501e607380d28057029c01580d3089240a426285152026114c73c820b055900ae0698449205201e40738fe501ae00ac80d9475089a404a03cc0d3089240a403c814d1cf21144229901b20260f9c1e280e70a2a52ca03cc0790165029e06984492052406c291844d014d034e00e80792052035c80d845101a5035e03c8062815701e405580d39cf205340594079a56e01e424c80ab1cf205342774079968e4fac95b90290c7e01e480d844d08a2404c73c82e902a6032e15382b880f3039c9f5863f00f2404c26482e906920a9c17595d906560b6203cd2b72052114c73c8153029a00ec03c8278816b2d1c31f84a4815740a42248453014f0ebc809409383e604a202bcfd1036e015c7ad4085836e3f4203cd47108c61764213820705f60904a0c4071a03e12bc038902502623ce4252808309aa0a941ef901a80e312bc80f84fb09aa0f3c1ef92b52035015e7e881b1037606fc7bd8fa320564db4101828b01de4382027c6592315006e1f680cb0035011600e802fab3200bc57380450d2e00b2022c2eb0042566455083552a66030450281ff15d500be01780450d2e30141ab80210cb22ec447888ed0c1e0a0c3968721009e0c0c17282150c9208a423d82d5196603d4655818d068e119c26780d32a6e137c24c807100f1013e5d8959914c6567c8718302808b0ce4190804f06ca3012017c0210c7e566432c8093008a0c6c19c8335009e0d945b88a3505d6175c05a854305b617c406b828b051213c41e0802f022a0462027c31b0042302493e95c0808b024c022869716e10116010809300ae01141328697010a013c51a86bb08ce0bac09087390a161ddc2cf8bd6809f17c41ad82650cb21e5402740858a8602d4175405784ca566493880852b4e00042a18b7106a609cc05580a70ada015c60040938126039208cc2ff044d024e010865901260b6a072c11901ca2ed208cc1df00420cb431f86590a6a0c54076811904fa13b418084f70811041e3b887470c7e1d42071c09f09dd037e22693b8817b18b41ac82e7082502b61a18287082101fe221950524d501a603480512b320072034c40f00fe01a405e80ad000e268205ec40f00fe01a43578c25017a2ff2034c09f00d102f603f86af015a12bc00389a2815b01fc207809f00d202f404f800712fa18a43c287bd0ee213e4a43899f0af20924277899b0cae0acc05640bd800e265a03fd36100fe49cc4d1407f80fe02f49b090ad132902f69b0899880ff01fc224936124e2582400e85430c320ed403f84af09f6037c27c905a80ff48849b0899680d3566426d80e3256e162a016c02d000e2582016c07f158201a455f838b005a0084049c2890a06033a016c069157e01fc56086370cb2140c016407f956a04bc05e8abd15761a4c0348abf020e2af455d85430ae61ddc55e8643026e27f4a868a8900fe024a097cab50cb601a455f896109fe04ba083c7cd0332128a05ecab100d2429455f4093a4462aba034cab5157a01a43498abb06f215b42bc8ab7020e06641374069957a))) (q (q (ReplayFast.packedGroup 6 0xfc00f802313ea027c4d985bf004a18dc6c690ad094a256404389c1042e0e641fd88870f32107a01fc01f004627d404f80250c6e0032011c01f004655d200fc01f00fa008c4fb805713ea00fc9cb87b720f6483a01fc4f90085007e01f84ff003e010e91189b2807f27d414982cf26a61edc83d802313ee42b4121403b868201ba011c023007300441cd4035a9da3372019c55f00e10046019812b013e4264008402986ba0b940144033806a13ec019403589f613b42d380cf2966426408084fd004203b432d9465199a18fc2529405084605e40a39558806713f484c84ef238e4a6a018d1c701cd003e030800b8d5e027c0058033001e0c0c01d898b00aa0a0c172864913e218a40b296150e3e0b5c4e580f5009d003e005809f0d5e003c01c80350066008c01f8031008500fe357809f001600cc0118039007e012c4b6403f8d5e027c0058039007d012e007831d0c5a0b9c140808b0b7a4d3c3df87bd23b21c5c14e80e9094e0e6429b86eb0109008e007800b013e1abc01186af013e002c019804b064601643138ca50f6e123c4c683a50065016604f800b001e0032025c03913e9010e00586af013e022a01fc00f006900ce005809f0d5e00cc01dc00709b6008a01cc00f0047029401080070c7e1964aaf8315095212942ab91a3077a027404686cb0be2016c0c38023199900d631f800c8067002c4be800b133e003c019863f013e002c006403380161abc91189a312de264c0998069005900c61aa80c080474d3417f400f89b60062006c1e72281002e34b800f01b2002c007809f001a09ac01187871472006466684a924460162011c09f21310036007951500160b7417c809f0f0e0034139802300323334a7b817b0185008e07f8a0a801b008c007809f296600e48c087872a2a002c2fc825b001a066ca77851d003209aa011c09f001e002c16e82f900d500362fc91148017003c018803b0046002c5a3815a801700c4019800b0046003c365809f0d5e2d1c9ef90d12966013c03a80730792163402189c9139a00344e585731fe9008e005800f006600c404f86af006a05dc0b1947f03a9002e019809f03d2003c018809f0d5e002c189861d0c420cf41a6944f199a01b4011882c801700ec0078159006600c404f800a8077003c06c803b013e1a5c84c923a8077003c0f585f90d9600fc96491750062027c01d8ccd018a012a021c0431e023c0c25b8efc8097005c1c29099084500ee8b7831b2592190430c9491013e1abc269801927be0c0c27286d5009600ec026c0211315012e5b086290cce1eac35e908523e62cc41d48b52807708f43d586bd0e2a00ec0b5804b0d2e27c2025c62d0cee16e4aac808e807f00fc88092250b1900fe1fb83f5199900ce1778031801e027ca8a80330d2e00c401f804d009500fe0079515013e0794139803f017e0ac42d2403fa60a1b9a018c09f2132027c17c800f00661a5c01f8287057a01aca59830b0d9654543c38039079a05a40188ccd29ee070c11189ad03c901ae3c390992336082c0fa851d003203fa026c089260a426405c404b83d617e4a9f8256807f003c34b803f013e4604a8a90ef055e0adc13981e503c500fe007951503d617e4a69817902fe1b2c2fc8829034a2492019c287001e027c8c783188063146c00c83a3137d00ae181898b12d627c40758956801f0db435086a306a6027c35780e3060e0c34018800f00560bbc0c7803502c63f2c77d8fcd04e2046c00684b91f9100ae186830706d60c1403580f3005633349aa92eb00ee3322007c09f06a60db407186af0d461a84018836b061a028ca598307061e0be4139824b014e003c982930b0dce00fc05f8271009a23d402780330476272a007c6af049609cc04f80f3052201e415e8ccd2486026400780bf0972013c02540a784e60bbc0c782911f0e23d407f407780ee040a018d2b7221600c401f40a3a86a02dc01f82711999026615d823480570a1c1a0951701e600ac11a8ccc80d70dac177930526ea0d04a8b932f00d5023631f8098810b2eec4c38bad01462f044318865014e2efc34b808516e6001c04695991545029e05191631781028e0558987175a028c3db878f007a177c053950d00ca03dc133913d0ada2ef4a708bb925b62e5444391671709029e0538bbe815700844c340a7838e18a45de40a3a0f6261c051835306b20ccc5b940a389462ef2042c4f9175a13f45c240838122008203cd2cf1ded01de0e7860a80af13ec02b4071869e000a033c4f92bd9003e11981410436382c6f98dd5001e37fa015c06703de1acc01582d880df0ce4001402b80ce07bc359802b058d019e035822500ce1a841b682d90e0a4d6c073801c80d708940f788e70d4a448c35d4067a2da4a12031cdf11c3e12f4711405d86c60a0c327833a80b7053c008401584e6005200fc01f0bae43e200fc40f00ae016c2ff801f00ae008400e805727be147a02dd4cd014610a202cd29721a1015e31f92788097069c06a404381ea0dfa01fc16711a900ee316829a8073014c03340358042084a019c06f041900be017805e8057044c10f401b80d604b2008c4db00ed002e0c7820e8007004400583290022407c0058f0d00063b4c0688dc10022407c00183df00c6406a008c0110056404a008c0032052018c80d803f003601640058f0d1da6034422684c10022) (ReplayFast.packedGroup 6 0x5944ca400389f6002c3d7400180d2002c00080e706da196400c804d0cb201a4005800101ce0064181862906da262c269836b06a6195c320896b13d20ce400292c50322000c3d489750e3a478a000c06900164574000800905de4c14a8a951a8013195c000800900d21a5c005865902ea00c4073801b0032262a000c06900160fc4034800b00021a5c177951503c901a632c8050800754541a086a10005018e4c9800700222f5a024c063009100ae0348bda800b00140154035800a00d2036c005049501ae002809a80cb00140be4063800a29fa01fc005007d018600286b680b700144e14059800a263a02bc00513e901560028cb280a700144fc404f800a2baa026c00513e1012e0028c96808f00145e44043800a31fa020c00515fd00e60028cdc806700146104029800a333a013c00512f10096002895a803f00144f24017801600e200ac0050065003e00286b700290016002800f0d260652007c00f000a00bc00f8005002e302a00fc707001d005e00282f901b5004e91189b0801f0074002c0051115003613980e0800b003400283910686008400583450025003604f80250c6e013c0064005801e013c002801f0605003e0028303002e0d0c0074017800a0c0c00f809f00220414003400f8042007a002c09f000a45fc007809f000a005c0058027147600a40208a150e8604141bb40418c86005c007809f000a009c0148a092b861f2c1af85ed09ae0194315811f0e420d7c321866f14521ad41b084b50022296a014c4d700ca1494321866f14520b941ae930114ea00a450a827f008215b45ba84410f5241ec38e878d223e08a416885eb097e0634528915314b5010602a827f06ba0b949808a750c56190c33787210ee21ad411482d1258a12d44244029947653fc4ab4027802e003c00582e0801f027c00284d7002e003c0138359094601943e58643020e0102013c00f0016075c04f800509ae119c2eb8359010a530c2bc8221017a0784543400f813e00148bf809f000a135c00b806501ee003c01380370052287201bc2e506ba0f42014c5792986190c05694ff0f9653444fd40278042003e04f800509ae005c032800f02be0102007c09f000a135c00b80650c86057c08b84a2800b002c002809f0d0a20aca868017009e0202002c0210d0a1a0418d800b004e003c1778375006e00144be862d05ce177c321866f29a20d7413f873f00521f2c1e88d81082609543d0826922f6011c25a88810ddd00de0138681013e00dc002400f801e267a013c6850d020c6c00b809f088a255c013815f00ca010654781c907a1009e4ab894d29a21f2c8bd894a802f010c013805b002e0c6c3408685068600844c5804100b225d2020c97513c2010402b8712802f016c0138043013e005c31f92dd0096068c0828743100a042c026862b0c7e262c07f92ad09a626c44e584d703e653342528443066a025c031404d89ae278426b81f329fe09cc0298af08097027c02d80170e860d4c26b80270c8601840428cbd009a0b942f2860d0742012c5784061813e016c00b874306a620ac2dc8287004e190c03082e5178607c48aa4061813e016c00b874306a618fc96e802703e64c044f494ff04e62bdc029c0cd04be02fa026c09f00b6005c3a1835309ae009c0428cbd285245543e6870d014203c4025d4ff13c1005e04f84d700b6009c177804b00a6005c2c2806105ce0cbc9d88fc31f9e03c41b4804d13c209fc19782e7013e0c941cc8025030901865898b5316b20b9498040538c5618b45a9404b86ba013200bc027002e014c9d8804a80a7190c5898a9305ca56ca00bc09f09ae016c0f981eb0bea005c30c861d0cfe062c18b80530551005e013805b009a4b74021809f004a1a442d485a309ae005c104844300fe06742b540178c42005c188844306d203fc34c87cb0e421dc4a43856d0ace0634168897480b7009c005804f00f501668bd80558f96015202bd07b00ab03fc3c64027804e0cd441f4027813e009c1a9805900aa021422d805680ab0164013835f00aa07ac041895e80b3009c005805a80af1d0c02b405580aa1ec4013835f06a607cc321800b00b60244010818f12be25b43168b752aae15b44c4911b0382016202ac02706be170413385df013e002c38187770c0653842b68579010a135c88d831b02d607e402a805b809e05b202cc5f5124a4dfa02ad11b0c6a173c0f980910382008404b898912be25fc2fa82110ace0e9c0c182c8804f170413385df0086190c04f800b09462a3c0e287cd0f9e02142b6857f0afa1c0c39d84d722360c6c013831f02d60e342ac81dd03f20b9c02a809100af00844b64055812a2c2442d82b70d8e378c368813b028611c41ba81510152394a021c09f0016075c1ac81db00aa177c13384a3151e1f34042804309ad015600581d713160be4027c011000d012e010896a8087170418d8110807f1acc00586ba8047008c01f8043009626d400e86290b7a19d43df87770ea642b44e282f10c2e09ec1cc89e70ada285c91a404b804618a42de80430cea1ef43b88991290e0f1c2b691d713cd010e91184f9136900fe01f8023067213e4137835d244625fa01fc5df02ae008c31485bd0cea1efc3db877720f61e2c251835306f25344ae1816d0ada15cc4c4895f01b2049c09282371306143402890ad0439008e00e801fa446)) (q (ReplayFast.packedGroup 4 0x36000835312d21edc83d93d72242193454f801100022a8408e8969009d00160058035000a0072005c0170001001e115800c800b006402f400380ca0022000c00300020072001c0010052017a000c0030002450c856800f060600a400289cb13e600c400940038052001c03d83030066003c005800324460dc4073802b09a6585a014c033005200d60088044805300440078339196a00a401a82f901fe1e343e486bd08a900d600881b2806700cc0088bb08067262c0039143176100a600792230519003e007801100a9003e0238029009a003c34b8038801f013401e8029009a00840918693182e55dc0074029805200d41814029809a02ec021803300960154005936124e201043a780288013002402940318c52019a004c01d002e0132002c05b137e0ce44c08009132a00144e281cd0c0e0c9c02e8951137625c40c080fb09f2269a002c009001657340024009937e016c034897100e2271400580090076024c0184071937e260402d833906ba09bc4e04069930226fc02d813326a625943db800920f653444e2403d802200f2018c02f0046255a017c02f006201c41b8806880e30074000c001001605ba034c003003900c600e800b00120052017c139002200ba00dc5bd0bbe042200cc36d000500261b58002800b270402d8981136e) (q (ReplayFast.packedGroup 3 0x4d400482eb00360002004c2eb0c52488c03187850f6e41ec5b894d10001001e02280508007001ca8b81230005001e0108002800b000c017800900160dcc8a186b9001e001c002400f800e00b2005c00306d200bc005800d807a000a005c6b900290026017800305f2005401e86b88007000c004802300010026005801c80070004001801f00b2002401b8056800701640048003004a000402b806d107d000e0018059053e174c0138331001a18ec8bd8056801b00241ae87cb27ae0002002c333000a0084006800f00de0184037809f0209003e0108c17001d00360028341001a00fc06e400d86820034007c03f0091) (ReplayFast.packedGroup 0 0x800d003a001c00180050665001e00382eb00d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29366 : (runProg 6 (evenMask 217) (s29366,get4 s29366 0) p29366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h91 h96 h106 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4132 u91 91),Z7739,(R u1 Z4 1)⟩,⟨Z1102,Z5062,Z1102,Z1102⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5566 u48 48),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2880 u64 64),Z6818,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4397,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5189 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z5750 u124 124),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨Z3197,Z7010,Z3197,Z3197⟩⟩,⟨⟨Z532,(R Z4667 u48 48),Z532,Z532⟩,⟨Z1472,(R Z5309 u120 120),Z1472,Z1472⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6058,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3530,Z7243,Z3530,Z3530⟩⟩,⟨⟨Z908,(R (R Z4955 u15 15) u91 91),Z908,Z908⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5445 u91 91),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2690,Z6497,Z2690,Z2690⟩,⟨Z3789,(R Z7615 u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4198,(R Z7763 u111 111),(R u65 Z25 65)⟩,⟨Z1124,(R Z5093 u91 91),Z1124,Z1124⟩,⟨Z1948,(R Z5582 u120 120),Z1948,Z1948⟩,⟨(R u121 Z2938 121),Z6842,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z277,(R Z4486 u48 48),Z277,Z277⟩,⟨Z1314,(R (R Z5215 u48 48) u91 91),Z1314,Z1314⟩,⟨(R u106 Z2180 106),(R Z5838 u48 48),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3244,Z7058,Z3244,Z3244⟩⟩,⟨⟨(R u109 Z640 109),(R Z4699 u124 124),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5333 u48 48),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6146,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3575,Z7332,Z3575,Z3575⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4976 u15 15) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z1743 106),(R (R Z5474 u48 48) u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),(R Z6589 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3837,Z7650,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4288 u48 48),(R Z7800 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,Z5114,Z1158,Z1158⟩,⟨Z1973,(R Z5691 u48 48),Z1973,Z1973⟩,⟨Z2999,(R Z6871 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z361 68),(R Z4538 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z5234,Z1338,Z1338⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,⟨Z3341,Z7119,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4726 u124 124),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1531,Z5372,Z1531,Z1531⟩,⟨Z2602,Z6274,Z2602,Z2602⟩,⟨Z3633,(R Z7387 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5009 u15 15) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,(R Z5498 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2757 53),Z6674,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3878,(R Z7687 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4342 u48 48) u91 91),(R Z7837 u111 111),(R u68 Z162 68)⟩,⟨Z1186,(R Z5172 u48 48),Z1186,Z1186⟩,⟨Z2010,(R Z5722 u124 124),Z2010,Z2010⟩,⟨Z3072,(R Z6970 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z424 65),Z4618,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z5283,Z1398,Z1398⟩,⟨Z2273,Z5958,Z2273,Z2273⟩,⟨Z3424,(R Z7160 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R Z4923 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R Z5413 u120 120),Z1564,Z1564⟩,⟨Z2659,Z6414,Z2659,Z2659⟩,⟨Z3725,(R Z7554 u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5043 u15 15) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),Z5531,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z6738,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨(R Z4080 u15 15),Z7710,(R Z4080 u15 15),(R Z4080 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4168,Z7748,(R u1 Z8 1)⟩,⟨Z1108,(R Z5069 u120 120),Z1108,Z1108⟩,⟨(R u117 Z1913 117),(R Z5570 u48 48),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),Z6823,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4403,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z5194,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2077 u120 120),(R (R Z5798 u48 48) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3204,(R Z7021 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z544 u91 91),(R Z4678 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1479,(R Z5313 u91 91),Z1479,Z1479⟩,⟨Z2388,Z6077,Z2388,Z2388⟩,⟨Z3536,Z7252,Z3536,Z3536⟩⟩,⟨⟨Z915,(R (R Z4961 u15 15) u91 91),Z915,Z915⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5450 u91 91) u120 120),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R Z2715 u120 120),Z6514,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3803,Z7637,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4226 u48 48),(R (R Z7767 u64 64) u111 111),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z5098 u91 91) u120 120),Z1128,Z1128⟩,⟨Z1957,Z5586,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6846,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R Z4498 u120 120),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1319,(R (R Z5219 u91 91) u124 124),Z1319,Z1319⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5842 u48 48),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7067 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R Z646 u78 78),Z4705,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u14 Z1508 14),(R Z5337 u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R Z7342 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z969 u91 91),(R Z4993 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z1755 106),(R Z5479 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2741 117),Z6610,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3858,(R Z7657 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4297 u120 120),(R Z7807 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1164,(R Z5135 u124 124),Z1164,Z1164⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R u57 Z3003 57),Z6879,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4546,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z5254 u120 120),Z1346,Z1346⟩,⟨Z2235,(R Z5860 u124 124),Z2235,Z2235⟩,⟨Z3355,(R Z7127 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z672 14),(R Z4904 u15 15),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5399 u48 48) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2610,Z6358,Z2610,Z2610⟩,⟨Z3642,(R Z7397 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5024 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R (R Z5504 u91 91) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2761 53),(R Z6698 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3882,Z7692,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4354 u91 91) u120 120),(R (R Z7841 u64 64) u111 111),(R u68 Z166 68)⟩,⟨(R u32 Z1200 32),(R Z5177 u48 48),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2024 u111 111),(R Z5733 u48 48),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3077 u64 64),Z6985,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z440,(R Z4652 u48 48),Z440,Z440⟩,⟨(R u32 Z1412 32),(R (R Z5295 u48 48) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2293 u124 124),Z5986,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3430,Z7168,Z3430,Z3430⟩⟩,⟨⟨Z859,(R Z4931 u15 15),Z859,Z859⟩,⟨Z1593,Z5417,Z1593,Z1593⟩,⟨Z2663,Z6442,Z2663,Z2663⟩,⟨Z3730,Z7576,Z3730,Z3730⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5047 u15 15) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),Z5537,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z6744,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4101 u15 15),Z7719,(R Z4101 u15 15),(R Z4101 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4177 u124 124),Z7752,(R u1 Z14 1)⟩,⟨Z1115,(R Z5073 u91 91),Z1115,Z1115⟩,⟨Z1928,(R Z5574 u124 124),Z1928,Z1928⟩,⟨(R u57 Z2922 57),(R Z6828 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4409 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),Z5202,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2081 u120 120),(R Z5808 u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3209 u125 125),(R Z7030 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1495 u125 125),(R Z5322 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6106,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3550,Z7259,Z3550,Z3550⟩⟩,⟨⟨Z935,(R (R Z4965 u15 15) u91 91),Z935,Z935⟩,⟨(R u1 Z1663 1),(R Z5455 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z6530 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3827,(R Z7642 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R Z4238 u120 120),Z7777,Z35⟩,⟨Z1134,Z5104,Z1134,Z1134⟩,⟨Z1963,(R Z5676 u120 120),Z1963,Z1963⟩,⟨(R u57 Z2953 57),(R Z6853 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z321,Z4510,Z321,Z321⟩,⟨Z1326,Z5224,Z1326,Z1326⟩,⟨Z2190,(R (R (R Z5847 u48 48) u120 120) u124 124),Z2190,Z2190⟩,⟨(R (R Z3311 u120 120) u124 124),Z7107,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z4712 u120 120) u124 124),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5359 u120 120),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3596,(R Z7352 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4998 u15 15) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,(R (R (R Z5490 u48 48) u91 91) u120 120),Z1771,Z1771⟩,⟨(R u117 Z2747 117),(R Z6626 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3862,Z7663,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4303 u124 124),Z7819,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,(R Z5144 u120 120),Z1176,Z1176⟩,⟨Z1986,Z5701,Z1986,Z1986⟩,⟨(R u57 Z3013 57),Z6895,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4551,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z5865 u120 120),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3385,Z7135,Z3385,Z3385⟩⟩,⟨⟨Z745,(R Z4910 u15 15),Z745,Z745⟩,⟨(R (R Z1552 u78 78) u96 96),Z5403,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2634,Z6378,Z2634,Z2634⟩,⟨Z3671,Z7506,Z3671,Z3671⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5028 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),(R Z5508 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),Z6724,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3919,(R Z7696 u64 64),Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4359 u91 91) u124 124),(R (R Z7852 u64 64) u111 111),(R u68 Z170 68)⟩,⟨(R Z1229 u96 96),Z5181,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2028 u111 111),(R Z5737 u48 48),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6993,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4659 u48 48) u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5299 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6006,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩,⟨⟨Z887,(R Z4941 u15 15),Z887,Z887⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5424 u48 48) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2668,Z6469,Z2668,Z2668⟩,⟨Z3756,Z7582,Z3756,Z3756⟩⟩,⟨⟨Z1070,(R (R Z5052 u15 15) u120 120),Z1070,Z1070⟩,⟨(R u68 Z1860 68),Z5541,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),Z6754,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R (R Z4109 u15 15) u124 124),(R Z7726 u64 64),(R (R Z4109 u15 15) u124 124),(R (R Z4109 u15 15) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,Z7757,(R u65 Z21 65)⟩,⟨Z1119,Z5086,Z1119,Z1119⟩,⟨Z1939,(R Z5578 u124 124),Z1939,Z1939⟩,⟨(R u121 Z2930 121),(R Z6836 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z264,Z4418,Z264,Z264⟩,⟨Z1309,(R Z5208 u91 91),Z1309,Z1309⟩,⟨(R u106 Z2175 106),(R Z5813 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3234 u64 64),(R Z7036 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4693 u120 120),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5326 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2494,Z6126,Z2494,Z2494⟩,⟨Z3568,Z7279,Z3568,Z3568⟩⟩,⟨⟨Z942,(R (R Z4972 u15 15) u48 48),Z942,Z942⟩,⟨Z1712,(R (R Z5460 u91 91) u120 120),Z1712,Z1712⟩,⟨(R u53 Z2726 53),Z6553,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3831,Z7646,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4252,Z7785,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,Z5110,Z1146,Z1146⟩,⟨Z1969,(R Z5687 u48 48),Z1969,Z1969⟩,⟨(R u121 Z2979 121),Z6863,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z329,(R Z4528 u48 48),Z329,Z329⟩,⟨Z1334,Z5230,Z1334,Z1334⟩,⟨Z2196,(R (R Z5851 u48 48) u124 124),Z2196,Z2196⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7114,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4720 u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5366 u48 48),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2582,Z6250,Z2582,Z2582⟩,⟨Z3617,(R Z7361 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5005 u15 15) u48 48),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,(R Z5494 u91 91),Z1788,Z1788⟩,⟨Z2753,Z6658,Z2753,Z2753⟩,⟨Z3874,(R Z7677 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4314 u91 91),(R Z7827 u111 111),(R u4 Z157 4)⟩,⟨Z1180,Z5159,Z1180,Z1180⟩,⟨Z2001,(R Z5706 u124 124),Z2001,Z2001⟩,⟨(R u121 Z3037 121),Z6953,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4609 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1366,Z5267,Z1366,Z1366⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R Z5869 u120 120) u124 124),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3413,Z7143,Z3413,Z3413⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4918 u15 15) u124 124),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 Z1557 32),(R Z5408 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R Z6398 u64 64),Z2647,Z2647⟩,⟨Z3689,Z7520,Z3689,Z3689⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5039 u15 15) u48 48) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z5527,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),Z6732,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z3963 u124 124),(R Z7702 u111 111),(R Z3963 u124 124),(R Z3963 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4374,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5185,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2033,Z5745,Z2033,Z2033⟩,⟨(R Z3181 u64 64),(R Z7000 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4663 u48 48) u124 124),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1447,(R Z5304 u124 124),Z1447,Z1447⟩,⟨(R u14 Z2368 14),Z6022,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3503,(R Z7237 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z899,(R Z4950 u15 15),Z899,Z899⟩,⟨(R u32 Z1607 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2677,(R Z6490 u64 64),Z2677,Z2677⟩,⟨Z3780,Z7592,Z3780,Z3780⟩⟩,⟨⟨Z1097,(R Z5056 u15 15),Z1097,Z1097⟩,⟨Z1871,(R Z5555 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z6775,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z4116 u15 15),(R Z7732 u64 64),(R Z4116 u15 15),(R Z4116 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R Z7740 u64 64),(R u1 Z5 1)⟩,⟨Z1103,Z5064,Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z5567 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),Z6819,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4398,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R Z5191 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,(R Z5751 u124 124),Z2058,Z2058⟩,⟨Z3198,(R Z7013 u111 111),Z3198,Z3198⟩⟩,⟨⟨(R Z540 u91 91),(R Z4670 u48 48),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1473,(R Z5310 u124 124),Z1473,Z1473⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6062,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3531,(R Z7245 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z911,(R (R Z4957 u15 15) u91 91),Z911,Z911⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5447 u48 48) u91 91),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2696,Z6498,Z2696,Z2696⟩,⟨Z3792,Z7619,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4200,Z7764,(R u65 Z28 65)⟩,⟨Z1125,(R (R Z5095 u48 48) u91 91),Z1125,Z1125⟩,⟨Z1949,(R Z5583 u120 120),Z1949,Z1949⟩,⟨(R u121 Z2943 121),Z6843,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4489,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1315,(R Z5216 u91 91),Z1315,Z1315⟩,⟨(R u106 Z2182 106),(R (R Z5839 u48 48) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3246,Z7064,Z3246,Z3246⟩⟩,⟨⟨(R u109 Z641 109),Z4701,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1504 32),Z5334,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2505 u80 80) u111 111),Z6150,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3577,Z7333,Z3577,Z3577⟩⟩,⟨⟨Z966,(R Z4977 u15 15),Z966,Z966⟩,⟨Z1744,(R Z5476 u91 91),Z1744,Z1744⟩,⟨(R u117 Z2737 117),Z6594,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3839,(R Z7651 u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,Z4290,(R Z7802 u64 64),Z88⟩,⟨Z1160,(R Z5131 u48 48),Z1160,Z1160⟩,⟨Z1974,(R Z5692 u48 48),Z1974,Z1974⟩,⟨(R u57 Z3000 57),Z6872,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4540 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,Z5249,Z1339,Z1339⟩,⟨Z2223,(R (R Z5857 u120 120) u124 124),Z2223,Z2223⟩,⟨Z3351,Z7122,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4728 u124 124),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1533,(R Z5387 u124 124),Z1533,Z1533⟩,⟨Z2607,Z6278,Z2607,Z2607⟩,⟨Z3635,(R Z7392 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5010 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,(R (R Z5499 u91 91) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2758 53),Z6682,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3879,Z7688,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4345 u91 91),Z7838,(R u68 Z163 68)⟩,⟨(R u32 Z1187 32),(R (R Z5174 u48 48) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2013,Z5723,Z2013,Z2013⟩,⟨(R Z3073 u64 64),Z6972,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4619,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1399 32),(R Z5292 u48 48),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2275,Z5966,Z2275,Z2275⟩,⟨Z3425,Z7161,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z4925 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,(R Z5414 u120 120),Z1566,Z1566⟩,⟨Z2660,Z6418,Z2660,Z2660⟩,⟨Z3726,(R Z7556 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5044 u15 15) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z5533,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z6739,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R Z4088 u15 15),Z7712,(R Z4088 u15 15),(R Z4088 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4169,Z7749,(R u1 Z9 1)⟩,⟨Z1110,(R Z5070 u124 124),Z1110,Z1110⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5571 u48 48),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2916 57),Z6824,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4404,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),Z5196,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,(R (R Z5799 u48 48) u124 124),Z2078,Z2078⟩,⟨(R Z3205 u125 125),Z7023,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4681 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R Z5316 u91 91),Z1481,Z1481⟩,⟨(R u106 Z2391 106),Z6082,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3539,(R Z7254 u111 111),Z3539,Z3539⟩⟩,⟨⟨Z916,(R (R (R Z4962 u15 15) u91 91) u120 120),Z916,Z916⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5451 u91 91) u124 124),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R Z2716 u124 124),Z6518,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3806,Z7639,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4230,(R Z7768 u64 64),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5099 u91 91) u124 124),Z1129,Z1129⟩,⟨Z1959,(R Z5656 u48 48),Z1959,Z1959⟩,⟨(R u57 Z2948 57),(R Z6847 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R Z4501 u124 124),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1320,(R Z5220 u91 91),Z1320,Z1320⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z5843 u48 48) u120 120),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7087,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4706,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1509,Z5338,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,Z7343,Z3591,Z3591⟩⟩,⟨⟨Z970,(R (R Z4995 u15 15) u48 48),Z970,Z970⟩,⟨Z1761,(R Z5480 u91 91),Z1761,Z1761⟩,⟨(R u117 Z2742 117),Z6614,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3859,Z7658,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4298 u120 120),(R Z7814 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,(R Z5141 u48 48),Z1165,Z1165⟩,⟨Z1981,(R Z5698 u120 120),Z1981,Z1981⟩,⟨(R u57 Z3010 57),(R Z6880 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4548,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R Z5255 u124 124),Z1347,Z1347⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z5861 u124 124),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z677 14),(R Z4905 u15 15),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1548 u96 96),(R (R Z5400 u48 48) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2611,Z6362,Z2611,Z2611⟩,⟨Z3645,Z7495,Z3645,Z3645⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5025 u15 15) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1816,(R (R Z5505 u91 91) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2762 53),(R Z6702 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3883,Z7693,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4356 u91 91) u120 120),(R Z7842 u64 64),(R u68 Z167 68)⟩,⟨(R Z1205 u8 8),Z5178,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R Z2025 u111 111),(R (R Z5734 u48 48) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3078 u64 64),Z6986,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4653 u48 48),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R Z1418 u12 12),(R Z5296 u48 48),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u109 Z2330 109),Z5990,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3455,(R Z7169 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z864,(R (R Z4933 u15 15) u120 120),Z864,Z864⟩,⟨Z1594,(R Z5419 u91 91),Z1594,Z1594⟩,⟨Z2665,Z6450,Z2665,Z2665⟩,⟨Z3732,(R Z7577 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5048 u15 15) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R Z5538 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z6745 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4104 u15 15),(R Z7720 u111 111),(R Z4104 u15 15),(R Z4104 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4178 u124 124),(R Z7753 u64 64),(R u1 Z15 1)⟩,⟨Z1116,(R Z5081 u48 48),Z1116,Z1116⟩,⟨Z1933,Z5575,Z1933,Z1933⟩,⟨(R u57 Z2926 57),Z6831,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z225,(R Z4410 u124 124),Z225,Z225⟩,⟨Z1288,(R Z5204 u120 120),Z1288,Z1288⟩,⟨(R Z2082 u120 120),Z5809,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3211,(R Z7031 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),Z4688,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u125 125),(R (R Z5323 u91 91) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6114,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3563,(R Z7264 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z938,(R Z4967 u15 15),Z938,Z938⟩,⟨(R u65 Z1689 65),(R (R Z5457 u48 48) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),Z6534,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3828,Z7643,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4242 u124 124),Z7778,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z5106,Z1135,Z1135⟩,⟨Z1965,(R Z5677 u124 124),Z1965,Z1965⟩,⟨(R u57 Z2955 57),Z6858,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z322,Z4512,Z322,Z322⟩,⟨Z1328,Z5226,Z1328,Z1328⟩,⟨Z2191,(R (R Z5848 u48 48) u120 120),Z2191,Z2191⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7108,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4714 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1513 32),(R Z5360 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2575,Z6206,Z2575,Z2575⟩,⟨Z3613,Z7354,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4999 u15 15) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,(R (R (R Z5491 u48 48) u91 91) u124 124),Z1773,Z1773⟩,⟨(R u117 Z2748 117),Z6630,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3866,(R Z7666 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4306,Z7821,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,(R Z5145 u124 124),Z1177,Z1177⟩,⟨Z1995,(R (R Z5702 u120 120) u124 124),Z1995,Z1995⟩,⟨(R u57 Z3014 57),Z6897,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4596 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5264 u120 120),Z1358,Z1358⟩,⟨Z2242,(R Z5866 u124 124),Z2242,Z2242⟩,⟨Z3386,(R Z7136 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z748,(R (R Z4914 u15 15) u48 48),Z748,Z748⟩,⟨Z1553,(R Z5404 u120 120),Z1553,Z1553⟩,⟨Z2635,Z6379,Z2635,Z2635⟩,⟨Z3675,Z7510,Z3675,Z3675⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5036 u15 15) u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),Z5521,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2786 117),Z6725,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3950,Z7698,Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4362 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5182,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2029 u111 111),(R Z5739 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3158,Z6995,Z3158,Z3158⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4660 u48 48) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5300 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6010,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3491,Z7221,Z3491,Z3491⟩⟩,⟨⟨Z888,(R (R Z4945 u15 15) u48 48),Z888,Z888⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5425 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2671,Z6478,Z2671,Z2671⟩,⟨Z3763,Z7586,Z3763,Z3763⟩⟩,⟨⟨Z1076,(R (R Z5053 u15 15) u120 120),Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R Z5552 u48 48),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),Z6759,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨(R (R Z4110 u15 15) u124 124),(R Z7727 u111 111),(R (R Z4110 u15 15) u124 124),(R (R Z4110 u15 15) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R Z7758 u64 64),(R u65 Z22 65)⟩,⟨Z1121,Z5087,Z1121,Z1121⟩,⟨Z1942,Z5579,Z1942,Z1942⟩,⟨(R u121 Z2932 121),Z6837,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z270,Z4420,Z270,Z270⟩,⟨Z1310,(R Z5210 u91 91),Z1310,Z1310⟩,⟨(R u106 Z2176 106),(R Z5814 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3235 u64 64),Z7047,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z637,(R Z4694 u120 120),Z637,Z637⟩,⟨Z1500,Z5328,Z1500,Z1500⟩,⟨Z2497,Z6130,Z2497,Z2497⟩,⟨Z3570,(R Z7282 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z944,(R Z4973 u15 15),Z944,Z944⟩,⟨(R Z1734 u42 42),(R (R Z5461 u91 91) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2729 53),Z6554,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3832,Z7647,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4254 u91 91),(R Z7786 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R Z5111 u120 120),Z1151,Z1151⟩,⟨Z1970,(R Z5688 u48 48),Z1970,Z1970⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6867,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z330,Z4529,Z330,Z330⟩,⟨Z1335,(R Z5231 u120 120),Z1335,Z1335⟩,⟨Z2197,(R Z5852 u48 48),Z2197,Z2197⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7116,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4721 u124 124),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1518,(R Z5369 u120 120),Z1518,Z1518⟩,⟨Z2583,Z6254,Z2583,Z2583⟩,⟨Z3619,Z7366,Z3619,Z3619⟩⟩,⟨⟨(R u4 Z987 4),(R Z5006 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,(R (R Z5495 u91 91) u120 120),Z1790,Z1790⟩,⟨(R u53 Z2754 53),(R Z6662 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3875,(R Z7681 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R Z4315 u91 91),(R Z7829 u64 64),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1181,(R Z5161 u120 120),Z1181,Z1181⟩,⟨Z2004,Z5707,Z2004,Z2004⟩,⟨(R u121 Z3039 121),(R Z6958 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4610 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R Z5278 u48 48),Z1367,Z1367⟩,⟨(R u106 Z2269 106),(R (R Z5870 u120 120) u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3417,Z7146,Z3417,Z3417⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4919 u15 15),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1558 32),(R Z5409 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2648,Z6402,Z2648,Z2648⟩,⟨Z3691,(R Z7530 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5040 u15 15) u48 48),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R Z5528 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2805 u120 120),Z6734,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨(R (R Z4062 u15 15) u91 91),Z7703,(R (R Z4062 u15 15) u91 91),(R (R Z4062 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨Z175,Z4380,Z175,Z175⟩,⟨(R (R Z1234 u96 96) u120 120),Z5186,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2052 u8 8) u48 48),Z5746,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R Z3182 u64 64),Z7001,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4664 u48 48) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1469,Z5305,Z1469,Z1469⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z6026 u64 64),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3505,Z7238,Z3505,Z3505⟩⟩,⟨⟨Z901,(R Z4951 u15 15),Z901,Z901⟩,⟨(R u32 Z1608 32),(R Z5429 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2681,(R Z6491 u64 64),Z2681,Z2681⟩,⟨Z3784,(R Z7596 u64 64),Z3784,Z3784⟩⟩,⟨⟨Z1098,(R Z5058 u91 91),Z1098,Z1098⟩,⟨(R u53 Z1874 53),(R Z5556 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2848 117),(R Z6778 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z4122,Z7734,Z4122,Z4122⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4162 u48 48),(R Z7745 u111 111),(R u1 Z6 1)⟩,⟨Z1104,(R Z5066 u48 48),Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R (R Z5568 u48 48) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2882,Z6820,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z207 65),Z4401,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1253 57),Z5192,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2061,Z5752,Z2061,Z2061⟩,⟨Z3199,(R Z7015 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z541,Z4673,Z541,Z541⟩,⟨Z1474,(R Z5311 u124 124),Z1474,Z1474⟩,⟨(R u106 Z2385 106),Z6070,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3533,(R Z7247 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z913,(R (R (R Z4959 u15 15) u48 48) u91 91),Z913,Z913⟩,⟨(R u32 Z1617 32),(R Z5448 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6502,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3797,(R Z7620 u111 111),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,(R Z7765 u64 64),(R u65 Z29 65)⟩,⟨Z1126,(R Z5096 u91 91),Z1126,Z1126⟩,⟨Z1951,(R Z5584 u124 124),Z1951,Z1951⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6844,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z280 u78 78),Z4490,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,(R Z5217 u91 91),Z1316,Z1316⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R Z5840 u48 48) u124 124),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7065 u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4702,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u14 Z1506 14),Z5335,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6154,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3579,Z7339,Z3579,Z3579⟩⟩,⟨⟨(R Z967 u91 91),(R Z4978 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z1746 106),(R (R Z5477 u91 91) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2738 117),Z6602,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3841,Z7654,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4291,(R Z7805 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1162,Z5132,Z1162,Z1162⟩,⟨Z1975,Z5693,Z1975,Z1975⟩,⟨(R u57 Z3001 57),(R Z6873 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4541 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,(R Z5251 u48 48),Z1340,Z1340⟩,⟨Z2224,(R Z5858 u120 120),Z2224,Z2224⟩,⟨Z3352,Z7124,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),Z4730,(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨Z1535,(R Z5397 u48 48),Z1535,Z1535⟩,⟨Z2608,Z6286,Z2608,Z2608⟩,⟨Z3637,Z7393,Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5011 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,(R Z5501 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2759 53),(R Z6686 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3880,Z7690,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4347 u91 91),(R Z7839 u64 64),(R u68 Z164 68)⟩,⟨(R u32 Z1191 32),(R (R Z5175 u48 48) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2016,Z5724,Z2016,Z2016⟩,⟨(R Z3074 u64 64),(R Z6981 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4649 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1401 32),(R Z5293 u48 48),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2279 106),Z5974,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3427,(R Z7162 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R Z4926 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1568,(R Z5415 u124 124),Z1568,Z1568⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,⟨Z3727,Z7567,Z3727,Z3727⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5045 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z5535 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z6740,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4094 u15 15) u48 48),Z7713,(R (R Z4094 u15 15) u48 48),(R (R Z4094 u15 15) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4173 u120 120),Z7750,(R u1 Z12 1)⟩,⟨Z1113,Z5071,Z1113,Z1113⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5572,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2918 57),Z6825,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4406 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),Z5199,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z5800 u48 48),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3206 u125 125),Z7025,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4682 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,(R Z5318 u91 91),Z1485,Z1485⟩,⟨Z2418,Z6094,Z2418,Z2418⟩,⟨Z3540,(R Z7256 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z917,(R (R (R Z4963 u15 15) u91 91) u124 124),Z917,Z917⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5452 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6521 u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3823,(R Z7640 u111 111),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4233,(R Z7773 u111 111),(R u65 Z33 65)⟩,⟨Z1130,(R Z5100 u91 91),Z1130,Z1130⟩,⟨Z1961,(R Z5660 u124 124),Z1961,Z1961⟩,⟨(R u57 Z2950 57),Z6850,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z304 u8 8),(R Z4502 u124 124),(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1322,(R Z5221 u91 91),Z1322,Z1322⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R Z5844 u48 48) u124 124),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7091,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4708,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u14 Z1510 14),Z5339,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,Z7344,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z973 4),(R Z4996 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5488 u48 48) u91 91),Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z6618 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3860,(R Z7659 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4301 u124 124),(R (R Z7816 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1166,Z5142,Z1166,Z1166⟩,⟨Z1982,(R Z5699 u124 124),Z1982,Z1982⟩,⟨(R u57 Z3011 57),(R (R Z6882 u64 64) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4549,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1349,Z5257,Z1349,Z1349⟩,⟨(R (R Z2237 u105 105) u111 111),Z5862,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3359,Z7133,Z3359,Z3359⟩⟩,⟨⟨Z742,(R (R Z4906 u15 15) u91 91),Z742,Z742⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5401 u48 48),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z3647,Z7501,Z3647,Z3647⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5026 u15 15) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1817,(R (R Z5506 u91 91) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2763 53),(R Z6710 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3884,(R Z7694 u111 111),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4357 u91 91) u124 124),(R (R Z7850 u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1209,(R Z5179 u120 120),Z1209,Z1209⟩,⟨Z2026,(R (R Z5735 u48 48) u124 124),Z2026,Z2026⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6989 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4657 u48 48) u120 120),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5297 u48 48),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z5998,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨Z3456,(R (R Z7171 u64 64) u111 111),Z3456,Z3456⟩⟩,⟨⟨Z882,(R (R Z4937 u15 15) u91 91),Z882,Z882⟩,⟨Z1595,(R Z5420 u91 91),Z1595,Z1595⟩,⟨Z2666,Z6454,Z2666,Z2666⟩,⟨Z3750,Z7578,Z3750,Z3750⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5050 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R Z5539 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z6746,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R (R Z4106 u15 15) u120 120),(R Z7722 u64 64),(R (R Z4106 u15 15) u120 120),(R (R Z4106 u15 15) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4180 u124 124),Z7755,(R u1 Z16 1)⟩,⟨Z1117,(R Z5084 u120 120),Z1117,Z1117⟩,⟨Z1935,Z5576,Z1935,Z1935⟩,⟨(R u57 Z2927 57),Z6834,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z228,Z4414,Z228,Z228⟩,⟨Z1302,(R Z5205 u124 124),Z1302,Z1302⟩,⟨(R u106 Z2173 106),Z5810,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3232 u64 64),(R Z7033 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4690,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u125 125),(R (R Z5324 u91 91) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2491,Z6118,Z2491,Z2491⟩,⟨Z3564,Z7274,Z3564,Z3564⟩⟩,⟨⟨Z940,(R Z4968 u15 15),Z940,Z940⟩,⟨(R u65 Z1698 65),(R Z5458 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2723 53),Z6538,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3829,Z7644,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4246,(R Z7779 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R Z5108 u48 48),Z1137,Z1137⟩,⟨Z1966,Z5678,Z1966,Z1966⟩,⟨(R u121 Z2977 121),Z6861,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z327,Z4517,Z327,Z327⟩,⟨Z1329,(R Z5228 u48 48),Z1329,Z1329⟩,⟨Z2193,(R (R Z5849 u48 48) u120 120),Z2193,Z2193⟩,⟨(R (R Z3313 u96 96) u124 124),Z7109,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4716 u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5361,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2576,Z6218,Z2576,Z2576⟩,⟨Z3614,Z7358,Z3614,Z3614⟩⟩,⟨⟨(R u4 Z982 4),(R Z5001 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R (R Z5492 u48 48) u91 91),Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3868,(R Z7672 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4310,(R Z7822 u64 64),(R u4 Z146 4)⟩,⟨Z1178,Z5146,Z1178,Z1178⟩,⟨Z1998,(R Z5704 u120 120),Z1998,Z1998⟩,⟨(R u57 Z3015 57),(R Z6900 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4598,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z5265 u124 124),Z1363,Z1363⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z5867 u124 124),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4915 u15 15),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u32 Z1554 32),(R Z5405 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2639,Z6386,Z2639,Z2639⟩,⟨Z3677,(R Z7511 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1018,(R (R Z5037 u15 15) u48 48),Z1018,Z1018⟩,⟨(R u4 Z1827 4),Z5523,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),Z6726,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3954,Z7699,Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4366 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1231 u120 120),(R Z5183 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2030,Z5741,Z2030,Z2030⟩,⟨(R Z3179 u64 64),Z6996,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4661 u48 48) u124 124),Z493,Z493⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5302,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6014,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3498,(R Z7226 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z895,(R (R Z4948 u15 15) u120 120),Z895,Z895⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5426 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2673,Z6486,Z2673,Z2673⟩,⟨Z3776,(R Z7587 u64 64),Z3776,Z3776⟩⟩,⟨⟨Z1088,(R (R Z5054 u15 15) u124 124),Z1088,Z1088⟩,⟨(R u68 Z1863 68),Z5553,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),Z6768,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R (R Z4112 u15 15) u124 124),Z7728,(R (R Z4112 u15 15) u124 124),(R (R Z4112 u15 15) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4190,(R Z7760 u111 111),(R u65 Z23 65)⟩,⟨Z1122,(R Z5088 u91 91),Z1122,Z1122⟩,⟨Z1945,Z5580,Z1945,Z1945⟩,⟨(R u121 Z2934 121),(R Z6838 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4470,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1311,(R Z5211 u91 91),Z1311,Z1311⟩,⟨(R u106 Z2177 106),(R Z5815 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3237,Z7056,Z3237,Z3237⟩⟩,⟨⟨(R u109 Z638 109),(R Z4697 u124 124),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 Z1501 32),Z5329,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2502 u80 80) u111 111),Z6138,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3572,(R Z7289 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z950,(R Z4974 u15 15),Z950,Z950⟩,⟨(R Z1736 u42 42),(R Z5462 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),Z6562,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3833,Z7648,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4256 u91 91),Z7792,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1153,(R Z5112 u124 124),Z1153,Z1153⟩,⟨Z1971,(R (R Z5689 u48 48) u120 120),Z1971,Z1971⟩,⟨(R u121 Z2981 121),(R Z6868 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z332,Z4530,Z332,Z332⟩,⟨Z1336,(R Z5232 u124 124),Z1336,Z1336⟩,⟨Z2198,(R Z5853 u120 120),Z2198,Z2198⟩,⟨Z3331,(R Z7117 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R Z4722 u124 124),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u14 Z1519 14),(R Z5370 u124 124),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2585,Z6262,Z2585,Z2585⟩,⟨Z3620,Z7381,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z989 4),(R Z5007 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1799,(R (R Z5496 u91 91) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2755 53),Z6666,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3876,(R Z7684 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4333 u91 91),(R (R Z7831 u64 64) u111 111),(R u68 Z160 68)⟩,⟨Z1182,(R Z5162 u124 124),Z1182,Z1182⟩,⟨Z2007,(R Z5718 u48 48),Z2007,Z2007⟩,⟨(R (R Z3050 u91 91) u124 124),Z6964,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4611 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R Z5281 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2270 106),(R Z5871 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3420,(R Z7157 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z757 u111 111),(R Z4920 u15 15),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1560 32),Z5410,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2649,Z6406,Z2649,Z2649⟩,⟨Z3692,Z7533,Z3692,Z3692⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z5041 u15 15) u48 48),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1834 4),(R Z5529 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z6736,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4066 u15 15),(R Z7704 u64 64),(R Z4066 u15 15),(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4388,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R Z5187 u120 120) u124 124),Z1235,Z1235⟩,⟨(R Z2053 u8 8),(R (R Z5747 u120 120) u124 124),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3183,(R Z7008 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4665 u48 48),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1470,(R (R Z5307 u120 120) u124 124),Z1470,Z1470⟩,⟨(R u109 Z2376 109),Z6030,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3527,Z7241,Z3527,Z3527⟩⟩,⟨⟨Z903,(R (R Z4952 u15 15) u91 91),Z903,Z903⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5430 u91 91),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2683,Z6493,Z2683,Z2683⟩,⟨Z3786,Z7599,Z3786,Z3786⟩⟩,⟨⟨Z1100,Z5059,Z1100,Z1100⟩,⟨(R u117 Z1900 117),Z5557,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2857 u120 120),Z6800,(R Z2857 u120 120),(R Z2857 u120 120)⟩,⟨Z4124,Z7735,Z4124,Z4124⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4166,(R Z7747 u64 64),(R u1 Z7 1)⟩,⟨Z1105,Z5067,Z1105,Z1105⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5569 u48 48) u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2883 u64 64),Z6821,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4402,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R Z5193 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2065,(R Z5797 u48 48),Z2065,Z2065⟩,⟨Z3200,Z7018,Z3200,Z3200⟩⟩,⟨⟨(R Z543 u91 91),Z4676,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨(R u106 Z2386 106),Z6074,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3534,Z7250,Z3534,Z3534⟩⟩,⟨⟨Z914,(R (R Z4960 u15 15) u91 91),Z914,Z914⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5449 u91 91),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6506,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3801,Z7633,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4210,(R Z7766 u111 111),(R u65 Z30 65)⟩,⟨Z1127,(R Z5097 u91 91),Z1127,Z1127⟩,⟨Z1954,(R Z5585 u124 124),Z1954,Z1954⟩,⟨Z2946,(R Z6845 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z281,Z4493,Z281,Z281⟩,⟨Z1317,(R (R Z5218 u91 91) u120 120),Z1317,Z1317⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5841 u48 48),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3259 u125 125),Z7066,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u109 Z645 109),Z4704,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1507,(R Z5336 u120 120),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6158 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,Z7341,Z3585,Z3585⟩⟩,⟨⟨(R Z968 u91 91),(R Z4991 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1750,(R (R Z5478 u91 91) u124 124),Z1750,Z1750⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3854,Z7656,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4293,Z7806,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1163,(R Z5134 u120 120),Z1163,Z1163⟩,⟨Z1976,(R Z5695 u124 124),Z1976,Z1976⟩,⟨(R u57 Z3002 57),(R Z6878 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4542 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,Z5252,Z1343,Z1343⟩,⟨Z2225,(R Z5859 u120 120),Z2225,Z2225⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z671 14),Z4732,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1544,(R Z5398 u48 48),Z1544,Z1544⟩,⟨Z2609,Z6350,Z2609,Z2609⟩,⟨Z3641,(R Z7394 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5022 u15 15) u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1814,Z1814⟩,⟨(R u53 Z2760 53),Z6694,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3881,Z7691,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4349 u91 91),(R Z7840 u111 111),(R u68 Z165 68)⟩,⟨(R u32 Z1197 32),(R Z5176 u48 48),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,(R Z5732 u48 48),Z2022,Z2022⟩,⟨(R Z3075 u64 64),Z6982,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4650 u48 48),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u32 Z1407 32),(R (R Z5294 u48 48) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2281 106),Z5978,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3428,(R Z7167 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4930 u15 15) u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,(R Z5416 u124 124),Z1571,Z1571⟩,⟨Z2662,Z6425,Z2662,Z2662⟩,⟨Z3729,Z7568,Z3729,Z3729⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5046 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z5536,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z6742,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4100 u15 15),(R Z7715 u111 111),(R Z4100 u15 15),(R Z4100 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4174 u120 120),(R Z7751 u111 111),(R u1 Z13 1)⟩,⟨Z1114,Z5072,Z1114,Z1114⟩,⟨Z1924,(R Z5573 u120 120),Z1924,Z1924⟩,⟨(R u57 Z2920 57),(R Z6826 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4408 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z5201 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),Z5806,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3207 u125 125),(R Z7026 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4683 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,(R (R Z5320 u48 48) u91 91),Z1487,Z1487⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),(R Z6098 u64 64),(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3543,Z7258,Z3543,Z3543⟩⟩,⟨⟨Z922,(R (R Z4964 u15 15) u91 91),Z922,Z922⟩,⟨Z1659,(R Z5453 u91 91),Z1659,Z1659⟩,⟨(R (R Z2718 u120 120) u124 124),Z6526,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3826,Z7641,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4234,Z7776,(R u65 Z34 65)⟩,⟨Z1132,Z5103,Z1132,Z1132⟩,⟨Z1962,(R Z5673 u48 48),Z1962,Z1962⟩,⟨(R u57 Z2951 57),Z6852,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z4506,(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1325,Z5223,Z1325,Z1325⟩,⟨Z2189,(R Z5845 u48 48),Z2189,Z2189⟩,⟨Z3293,Z7101,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z4710 u120 120) u124 124),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u32 Z1511 32),(R Z5356 u48 48),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6194,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7349,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z976 4),(R Z4997 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R (R Z5489 u48 48) u91 91),Z1770,Z1770⟩,⟨(R u117 Z2745 117),Z6622,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3861,Z7661,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4302 u124 124),(R Z7817 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1173,Z5143,Z1173,Z1173⟩,⟨Z1984,Z5700,Z1984,Z1984⟩,⟨(R u57 Z3012 57),(R Z6883 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z387,Z4550,Z387,Z387⟩,⟨Z1352,(R Z5261 u48 48),Z1352,Z1352⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z5864 u120 120),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3382,(R Z7134 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z743,(R Z4907 u15 15),Z743,Z743⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5402 u48 48),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,Z6377,Z2623,Z2623⟩,⟨Z3651,Z7502,Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5027 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,(R (R Z5507 u91 91) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2784 117),Z6722,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3886,Z7695,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4358 u91 91) u124 124),(R Z7851 u64 64),(R u68 Z169 68)⟩,⟨Z1211,(R Z5180 u124 124),Z1211,Z1211⟩,⟨(R Z2027 u111 111),(R Z5736 u48 48),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4658 u48 48) u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5298,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6002,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨Z3488,(R Z7172 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z885,(R Z4938 u15 15),Z885,Z885⟩,⟨Z1599,(R Z5422 u91 91),Z1599,Z1599⟩,⟨Z2667,Z6462,Z2667,Z2667⟩,⟨Z3754,Z7579,Z3754,Z3754⟩⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5051 u15 15) u120 120) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z5540,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z6747 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R (R Z4108 u15 15) u120 120),(R Z7724 u111 111),(R (R Z4108 u15 15) u120 120),(R (R Z4108 u15 15) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4182,(R Z7756 u111 111),(R u65 Z20 65)⟩,⟨Z1118,(R Z5085 u124 124),Z1118,Z1118⟩,⟨Z1937,(R Z5577 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2929 57),Z6835,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z248 14),Z4416,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1305,Z5207,Z1305,Z1305⟩,⟨(R u106 Z2174 106),(R Z5812 u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3233 u64 64),(R (R Z7035 u64 64) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4692,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1498 u125 125),(R Z5325 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2492,Z6122,Z2492,Z2492⟩,⟨Z3566,(R Z7277 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z941,(R Z4970 u15 15),Z941,Z941⟩,⟨(R Z1706 u105 105),(R Z5459 u91 91),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2725 53),Z6546,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3830,Z7645,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4250,Z7783,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1143,Z5109,Z1143,Z1143⟩,⟨Z1968,Z5679,Z1968,Z1968⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6862 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z328,(R Z4526 u48 48),Z328,Z328⟩,⟨Z1331,Z5229,Z1331,Z1331⟩,⟨Z2194,(R (R Z5850 u48 48) u124 124),Z2194,Z2194⟩,⟨(R (R Z3314 u96 96) u120 120),Z7112,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4718 u120 120),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1515 32),Z5362,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2581,Z6226,Z2581,Z2581⟩,⟨Z3615,Z7360,Z3615,Z3615⟩⟩,⟨⟨(R u4 Z984 4),(R Z5003 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R (R Z5493 u48 48) u91 91),Z1787,Z1787⟩,⟨(R (R u117 Z2752 117) u125 125),Z6654,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3873,Z7674,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4312,Z7823,(R u4 Z147 4)⟩,⟨Z1179,Z5147,Z1179,Z1179⟩,⟨Z2000,(R Z5705 u124 124),Z2000,Z2000⟩,⟨(R u121 Z3036 121),(R Z6916 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4606 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1364,Z5266,Z1364,Z1364⟩,⟨(R (R Z2266 u12 12) u42 42),Z5868,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3412,Z7141,Z3412,Z3412⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4917 u15 15) u120 120),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u32 Z1555 32),Z5407,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2646,Z6394,Z2646,Z2646⟩,⟨Z3684,Z7512,Z3684,Z3684⟩⟩,⟨⟨Z1023,(R (R (R Z5038 u15 15) u48 48) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R Z5525 u48 48),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2788 117),(R Z6728 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z3962 u124 124),Z7701,(R Z3962 u124 124),(R Z3962 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4368 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5184 u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2031,(R Z5744 u124 124),Z2031,Z2031⟩,⟨(R Z3180 u64 64),Z6999,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4662 u48 48) u124 124),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5303 u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2348,(R Z6018 u111 111),Z2348,Z2348⟩,⟨Z3501,Z7228,Z3501,Z3501⟩⟩,⟨⟨Z897,(R (R Z4949 u15 15) u124 124),Z897,Z897⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5427 u91 91) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2675,(R Z6489 u64 64),Z2675,Z2675⟩,⟨Z3778,Z7591,Z3778,Z3778⟩⟩,⟨⟨Z1093,(R (R Z5055 u15 15) u124 124),Z1093,Z1093⟩,⟨(R u68 Z1864 68),Z5554,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),Z6769,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨(R Z4114 u15 15),(R Z7729 u64 64),(R Z4114 u15 15),(R Z4114 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4194 u91 91),(R Z7762 u64 64),(R u65 Z24 65)⟩,⟨Z1123,(R Z5091 u91 91),Z1123,Z1123⟩,⟨Z1947,(R (R Z5581 u120 120) u124 124),Z1947,Z1947⟩,⟨(R u121 Z2936 121),Z6841,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4478,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1313,(R Z5213 u91 91),Z1313,Z1313⟩,⟨(R u106 Z2178 106),Z5816,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3242,Z7057,Z3242,Z3242⟩⟩,⟨⟨Z639,(R Z4698 u124 124),Z639,Z639⟩,⟨(R u32 Z1502 32),Z5331,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2503 u80 80) u111 111),Z6142,(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3574,(R Z7292 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z956,(R (R Z4975 u15 15) u120 120),Z956,Z956⟩,⟨(R Z1738 u42 42),(R Z5463 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),Z6570,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3835,(R Z7649 u111 111),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4286 u48 48),Z7797,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1157,Z5113,Z1157,Z1157⟩,⟨Z1972,(R (R Z5690 u48 48) u124 124),Z1972,Z1972⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6870,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z333,Z4533,Z333,Z333⟩,⟨Z1337,Z5233,Z1337,Z1337⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨Z3339,Z7118,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4725 u124 124),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u14 Z1520 14),Z5371,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2601,Z6266,Z2601,Z2601⟩,⟨Z3632,Z7386,Z3632,Z3632⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5008 u15 15) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,(R Z5497 u91 91),Z1802,Z1802⟩,⟨(R u53 Z2756 53),(R Z6670 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3877,(R (R Z7686 u64 64) u111 111),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4335 u91 91),(R Z7832 u64 64),(R u68 Z161 68)⟩,⟨(R u32 Z1184 32),Z5164,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2009,Z5720,Z2009,Z2009⟩,⟨Z3066,Z6965,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z421 65),Z4617,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1395 32),(R Z5282 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2272 106),(R Z5872 u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3422,Z7159,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4922 u15 15) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1562 32),(R (R Z5412 u120 120) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2658,Z6410,Z2658,Z2658⟩,⟨Z3696,Z7540,Z3696,Z3696⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5042 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z5530,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z6737,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R Z4076 u15 15),Z7706,(R Z4076 u15 15),(R Z4076 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4396 u48 48),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R Z5188 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z5748 u120 120),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨Z3195,Z7009,Z3195,Z3195⟩⟩,⟨⟨Z526,(R Z4666 u48 48),Z526,Z526⟩,⟨Z1471,(R Z5308 u120 120),Z1471,Z1471⟩,⟨(R u109 Z2377 109),Z6038,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3528,Z7242,Z3528,Z3528⟩⟩,⟨⟨Z905,(R (R Z4954 u15 15) u91 91),Z905,Z905⟩,⟨(R u32 Z1611 32),(R Z5443 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2684,Z6494,Z2684,Z2684⟩,⟨Z3787,(R Z7604 u64 64),Z3787,Z3787⟩⟩,⟨⟨Z1101,Z5061,Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z5558,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,Z6813,Z2878,Z2878⟩,⟨Z4126,Z7737,Z4126,Z4126⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29366 ok29366)
