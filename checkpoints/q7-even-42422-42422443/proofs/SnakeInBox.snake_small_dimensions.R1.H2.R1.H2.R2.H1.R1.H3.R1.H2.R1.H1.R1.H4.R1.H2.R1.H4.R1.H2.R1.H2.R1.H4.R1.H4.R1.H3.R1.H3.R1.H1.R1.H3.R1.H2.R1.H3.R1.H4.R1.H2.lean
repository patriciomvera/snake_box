import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s33395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 981880382318559260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 1080966172667183162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 124809335308356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 3359091) (lf 1812045835) (lf 1812045835)) (node (lf 1062944631225090188) (lf 1026940568519524380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139599) (lf 8855446074954330406990) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211047) (lf 855762000834707470) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 1144008872278605868) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 8412679162496524402732) (lf 3557072917) (lf 3557072917)) (node (lf 12544182333624451366932) (lf 9372081028500401651824) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564565) (lf 7674728328156437577760) (lf 7852564565) (lf 7852564565))) (node (node (lf 981886983751221386) (lf 126452763508820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341883) (lf 8264979113515059462196) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 1022425977399590938) (lf 69825498701915) (lf 69825498701915)) (lf 3514795))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 1080962874132037660) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 8486511182484352008250) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 138003475005528) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 1135039055815114780) (lf 131404458762415) (lf 131404458762415)) (node (lf 936862535504150670) (lf 1144034160575987796) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 1008905281503756340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 9371972904725949218860) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 124803965763596) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 7674674293757002055728) (lf 16443580633) (lf 16443580633))) (node (node (lf 12819112087) (lf 1008926172224684122) (lf 12819112087) (lf 12819112087)) (node (lf 4228325425) (lf 8855364995867386429492) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401457315872) (lf 124809335013408) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326223))) (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 963882476215304220) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 981896874993287244) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 7969669056758351577100) (lf 1958115) (lf 1958115))) (node (node (lf 13892722831) (lf 102263641554972) (lf 13892722831) (lf 13892722831)) (node (lf 7583703081) (lf 8855247897879028072492) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595533) (lf 8486511197877514797142) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 7969714098252183502870) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214797335) (lf 1035930177802911802) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 9297996778346138517550) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 1022401787740766228) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065756268) (lf 990906279579484216) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10625756950164750401552) (lf 1144039658738401380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 9298140896832749518900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1022418281623388198) (lf 843875) (lf 843875)) (lf 3277089))) (node (node (node (lf 1253511) (lf 3408231) (lf 1253511) (lf 1253511)) (node (lf 3020251149) (lf 117653516222492) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 7969741114352389636108) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 139646903238684) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 8855473103149164445786) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 747685505382268960) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 963883578881130574) (lf 12416458905) (lf 12416458905)) (node (lf 8389091381) (lf 8265123225404600696878) (lf 8389091381) (lf 8389091381)) (node (lf 1126020867820241050) (lf 1022407285433204758) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089201) (lf 120960238469200) (lf 2089201) (lf 2089201))) (node (node (lf 88255274378863047984037892) (lf 927836086473162780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 8043699252721969889338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178809)))) (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 1080959575597105180) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 1022435875957178438) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 1144034160575987740) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784527) (lf 9371972923417646891086) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 5903651739295679725588) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 927837189676056622) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 8265123224305089069100) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 990906277968871456) (lf 2007269) (lf 2007269))) (node (node (lf 15944730714125) (lf 981902375437156438) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 9297996781644673400884) (lf 1564859) (lf 1564859)) (node (lf 52232909938767) (lf 138003474497562) (lf 52232909938767) (lf 52232909938767)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 927843783054671900) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 8486529196882861523002) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 16846127198) (lf 909411) (lf 909411))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 7527055302971760164908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 1144039658134208596) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 990888684977258516) (lf 1974385) (lf 1974385))) (node (node (lf 1252013892092182534) (lf 1135006071070359604) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 104465954128038) (lf 9372026947921477763116) (lf 104465954128038) (lf 104465954128038)) (node (lf 972895731106496662) (lf 1022401787338113038) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1777849) (lf 990896383437815856) (lf 1777849) (lf 1777849))) (node (node (lf 12819062927) (lf 1135026961791287386) (lf 12819062927) (lf 12819062927)) (node (lf 466977) (lf 981883680853753908) (lf 466977) (lf 466977)) (node (lf 123709890961617) (lf 1022408385884373028) (lf 123709890961617) (lf 123709890961617)) (lf 3162391))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 1080976068271767580) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 1135019264605585484) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 7674539165976971395084) (lf 1859787) (lf 1859787))) (node (node (lf 7600842263877932630150) (lf 5637373957) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 837764094328520748) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085573265) (lf 8486529212276024311894) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 6493974574551758274586) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 8855364992568851546158) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272217) (lf 1022413882368851988) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 7969930293024530235454) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 8855446060660679245876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 124809335062566) (lf 1859779) (lf 1859779)) (lf 3260709))) (node (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 126450682986524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 8043744299713359953998) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 7305793435686459179020) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 810742499852582956) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 7896134299634698403884) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 7969786161343779700768) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 1008919575154917454) (lf 50031738724379) (lf 50031738724379)) (node (lf 434221) (lf 9298167915131978907694) (lf 434221) (lf 434221)) (node (lf 123709890977997) (lf 1022425977131155478) (lf 123709890977997) (lf 123709890977997)) (lf 2072801)) (node (node (lf 125906229436579) (lf 1008900880973791260) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 9298077849736501100602) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798918) (lf 1022431476971077688) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3440975) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 918833285130780700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9298122885732774887482) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 1044959921408114758) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 1135030259721961500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 9372026966613175435342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 693635712783958036) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801122323) (lf 1026916381478387758) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296319124) (lf 9298140892434703007788) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775720983) (lf 1022413881831981068) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 120957017243680) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830101) (lf 1008923973335646294) (lf 2214830101) (lf 2214830101)) (node (lf 17114325179) (lf 7896125296833490157620) (lf 17114325179) (lf 17114325179)) (node (lf 12913153249393756520526) (lf 1022408385615937568) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1008908577555300380) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 9298194943326812946490) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 5682263784414951669772) (lf 811051) (lf 811051))) (node (node (lf 918828891447050372) (lf 94567060045852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 8412499018511429255212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1144046255204073556) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 7674737328758622568468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253527) (lf 927843786880041018) (lf 1253527) (lf 1253527)) (node (lf 104465551376534) (lf 7600896323561772761134) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332287348821) (lf 1022413881966198798) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 990906279042613296) (lf 1040507) (lf 1040507))) (node (node (lf 104464343318678) (lf 1080987064797626464) (lf 104464343318678) (lf 104464343318678)) (node (lf 4765294659) (lf 1144013269855010868) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1022424878559035428) (lf 123709890896033) (lf 123709890896033)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 963883575726948380) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 8486466156383682871372) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1663147) (lf 6493974566855176880140) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 117656670355484) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 8412553061706957799468) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353741) (lf 9298239994716249522262) (lf 132506252353741) (lf 132506252353741)) (node (lf 16174948529) (lf 7969714100451206758426) (lf 16174948529) (lf 16174948529))) (node (node (lf 5973155865) (lf 927853682350473292) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 1035923578652622894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765696389844703002650) (lf 1022425976996937748) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902398014) (lf 8560181070686570725444) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476983971) (lf 1144046255673950320) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 8855464075059188760628) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 1022425978875985968) (lf 57731139018789) (lf 57731139018789)) (lf 3227943))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 981902372551442460) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 8855401038958056620110) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177901) (lf 120955675066380) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 94566926155820) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 963864884029325356) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 9371981940512506298464) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7674674284960909033504) (lf 1859795) (lf 1859795))) (node (node (lf 10404368996933625331722) (lf 1080977169192976462) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1024045) (lf 9371981913024715604014) (lf 1024045) (lf 1024045)) (node (lf 1135030266232520908) (lf 138003474464790) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3187075)) (node (node (lf 125906229502117) (lf 1135001672419213340) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 8486430117691059191866) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777063) (lf 1022424880303865918) (lf 131407277777063) (lf 131407277777063)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 981883680853491740) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 8486484160886587736122) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 124808529166416) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155303) (lf 1144039658134208540) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 1080981565829988436) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 7969714097152671875092) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 927840488210939956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308723) (lf 9298167914032467279916) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038939215151174) (lf 1022425976460066828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684415537855905878) (lf 7010591500505180471332) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 10805797015) (lf 1080981567373705302) (lf 10805797015) (lf 10805797015)) (node (lf 17114325167) (lf 8855355988668131672116) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 1022424878290599968) (lf 53332690018337) (lf 53332690018337)) (lf 3162383))) (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1135009369000722460) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 9372080998813587701818) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 7674512144379207122956) (lf 1941731) (lf 1941731))) (node (node (lf 9961448974183116652550) (lf 98964972404764) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 810742496564248620) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 8855419057754612645974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194345) (lf 120956211937300) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429642899) (lf 1008908577555300357) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 8264979110216524578862) (lf 1515701) (lf 1515701)) (node (lf 12691760790363645214744) (lf 1022435872199081998) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 120958090985520) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1035953267547095140) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 9298122882434240004148) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 124809335046180) (lf 15101272225) (lf 15101272225)) (lf 3391773))) (node (node (node (lf 598033) (lf 3424613) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 1035941170838618140) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 8855446073854818779212) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389533805) (lf 7969714092754625363980) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 131950321729564) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 9371783753541599313964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8265082710607389065360) (lf 8855446081551400173658) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 990899680496353306) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 1080976069681348684) (lf 14563877015) (lf 14563877015)) (node (lf 483357) (lf 8265105211006091182126) (lf 483357) (lf 483357)) (node (lf 121510733439179) (lf 138003474448404) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204511707326) (lf 972886377472131142) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 55528894275619) (lf 783720896249823260) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 9372080995515052818484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 124809335144496) (lf 128108474179749) (lf 128108474179749)) (lf 3359023))) (node (node (node (lf 1646761) (lf 3457393) (lf 1646761) (lf 1646761)) (node (lf 792728653582860428) (lf 1080981565829988380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 8855419053356566134862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 7969714093854136991758) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 1812111379) (lf 1812111379)) (node (lf 3557187605) (lf 1080958476085788716) (lf 3557187605) (lf 3557187605)) (node (lf 981902380672499858) (lf 9371981942711529554020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 7674701306558673305632) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1144027564110495822) (lf 14698111115) (lf 14698111115)) (node (lf 8389042205) (lf 7600896326860307644468) (lf 8389042205) (lf 8389042205)) (node (lf 138553297944780) (lf 1022407285701640218) (lf 138553297944780) (lf 138553297944780)) (lf 3326211)) (node (node (lf 8412526040113556504708) (lf 918829986595848220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 963872580610719802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044962122311188646) (lf 1044959920871243838) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 1008901980485435420) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 1135009369000935482) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 124807723860036) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812062219) (lf 3391859) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693858444) (lf 1035947767908483100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232238784583) (lf 9298167932724164952142) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 7969885230639977381902) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 810743599364210734) (lf 14161191059) (lf 14161191059)) (node (lf 7852171285) (lf 8486466138791496826924) (lf 7852171285) (lf 7852171285)) (node (lf 12544308436063486623764) (lf 1022395190134030348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 990899680899006496) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236565) (lf 131950321729620) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341871) (lf 8412553066105004310580) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001999) (lf 1022431474957811738) (lf 53332690001999) (lf 53332690001999)) (lf 3547567))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 1135006070465789980) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 8855446063959214129210) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 124809066037336) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403519221903) (lf 1144046255204073500) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1026943867054456916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 7010501419716539875348) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966046916740) (lf 1026919680013271092) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416508055) (lf 8855473077860397006892) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443449529) (lf 990893084902883376) (lf 16443449529) (lf 16443449529))) (node (node (lf 12819112079) (lf 1026940570734198874) (lf 12819112079) (lf 12819112079)) (node (lf 4228325409) (lf 9298086853637220974644) (lf 4228325409) (lf 4228325409)) (node (lf 1585320401457250336) (lf 138003474546720) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178773))) (node (node (node (lf 122887) (lf 3539291) (lf 122887) (lf 122887)) (node (lf 3154468899) (lf 981896874993221660) (lf 3154468899) (lf 3154468899)) (node (lf 14698537163) (lf 1026932871938080844) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 5903651734897633214476) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 112155286536199) (lf 11745222795) (lf 11745222795)) (node (lf 7583703057) (lf 9371756731943835041836) (lf 7583703057) (lf 7583703057)) (node (lf 114912858316945) (lf 8855446079352376918102) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 720658410059857942) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 1035930177937129530) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9371783754641110941742) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1022405086275698708) (lf 14564384969) (lf 14564384969)) (node (lf 16980549853) (lf 936849883871707192) (lf 16980549853) (lf 16980549853))) (node (node (lf 15100813465) (lf 1080990363332509798) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 9371927873127721943092) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 1022424878693253158) (lf 811075) (lf 811075)) (lf 3178789))) (node (node (node (lf 1384583) (lf 3424615) (lf 1384583) (lf 1384583)) (node (lf 3288703013) (lf 119852807913500) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849485) (lf 1008919572671791182) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 7969786150348663422988) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 139646432673799) (lf 10805715087) (lf 10805715087)) (node (lf 3557187619) (lf 8855355984270085161004) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 9298239996915272777818) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 6789194540624220913696) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 963883579015348302) (lf 14563942553) (lf 14563942553)) (node (lf 3959791645) (lf 8855419035764380090414) (lf 3959791645) (lf 3959791645)) (node (lf 1126020867820175514) (lf 1022408384944848918) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2089185) (lf 120960775340120) (lf 2089185) (lf 2089185))) (node (node (lf 88255274414894044227608580) (lf 94563637493788) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 1135002771930857500) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 8412679170193105797178) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960214593576) (lf 124809335324742) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624254603) (lf 3309943) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1026943867054456860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104534031) (lf 9298194954321929224270) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449927759) (lf 6493947549655459119124) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 963865986695086126) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 8412697176895033917484) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 1022405085738827788) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007221) (lf 936836689732173856) (lf 2007221) (lf 2007221))) (node (node (lf 1946378261) (lf 981902375571374166) (lf 1946378261) (lf 1946378261)) (node (lf 17114325179) (lf 9371783757939645825076) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451415) (lf 124804905287706) (lf 69825364451415) (lf 69825364451415)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 102260219002908) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 9298185936127558189114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007727) (lf 127558584336488) (lf 1007727) (lf 1007727))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 783720898799976492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1080990361923141716) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 7010591491709087449108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777027746147745798) (lf 1144013270325116980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104465954128022) (lf 9372080991117006307372) (lf 104465954128022) (lf 104465954128022)) (node (lf 118761685827734) (lf 1022405085873045518) (lf 118761685827734) (lf 118761685827734)) (node (lf 15638143161) (lf 855780692532379696) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819030159) (lf 1144034161046044762) (lf 12819030159) (lf 12819030159)) (node (lf 401441) (lf 1008905279020630068) (lf 401441) (lf 401441)) (node (lf 15101305049) (lf 1022413883442593828) (lf 15101305049) (lf 15101305049)) (lf 3211543))) (node (node (node (lf 1171591) (lf 3375457) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 1135019264605519900) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1144026463994544204) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 7969687071156861091852) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 8926167068) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 7896044227642150830124) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 9371972927815693402198) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175145169) (lf 6789122479731647971354) (lf 16175145169) (lf 16175145169))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 9298086850338686091310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 1022418280415428628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 69826975096895) (lf 936853182406590526) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11208532131) (lf 1144040758250029158) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (lf 3309861))) (node (node (node (lf 1384581) (lf 3359083) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 131948912214044) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 8265105228598277226574) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 990899679556829196) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 837764097616855084) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8043708252224643252268) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 9371972933313251541088) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 990888685782564896) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 1008919575289135182) (lf 50031738707987) (lf 50031738707987)) (node (lf 434205) (lf 9371954891426951331886) (lf 434205) (lf 434205)) (node (lf 139103322218715) (lf 1022431474689376278) (lf 139103322218715) (lf 139103322218715)) (lf 16980517089)) (node (node (lf 99517413531813) (lf 1026915279751708700) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9371864826031473524794) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 1022435875017654328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 927840484519739420) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9371909862027747311674) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 1022435876628267088) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 1144037459110920220) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 6493974571253223391252) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 1080959577006932014) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 9371927868729675431980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1022418279878557708) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800679) (lf 1044956070567280672) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214830093) (lf 1026938371710943318) (lf 2214830093) (lf 2214830093)) (node (lf 1564847) (lf 8043699249423435006004) (lf 1564847) (lf 1564847)) (node (lf 12913288357932668993614) (lf 1022413883174158368) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195149))) (node (node (node (lf 106501) (lf 3277145) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1026922976333217820) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 9371981919621785370682) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443))) (node (node (lf 918828891648401540) (lf 95666437472284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 9371729710346070769708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 1144052852273938516) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 990906277163565076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429659287) (lf 102263507550266) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 837765193840148526) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1022424877082640398) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007707) (lf 936845485825196080) (lf 1007707) (lf 1007707))) (node (node (lf 104464343318670) (lf 1080987064931844192) (lf 104464343318670) (lf 104464343318670)) (node (lf 97322144410151951708749891) (lf 8043744285419708792884) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101304993) (lf 1022425978070679588) (lf 15101304993) (lf 15101304993)) (lf 3162395))) (node (node (node (lf 139271) (lf 3514795) (lf 139271) (lf 139271)) (node (lf 12550791339) (lf 981897974504865820) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 8855401037858544992332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023323630321834) (lf 6789122472035066576908) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 117656804573212) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 8486340038001930223660) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 9372026971011221946454) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 990879889286758426) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 963882479369502796) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1080959575597416494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844702937114) (lf 1022431474555158548) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544365527102) (lf 8560226106682844512324) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013887651) (lf 1144046255808168048) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 9371972909123995729972) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 936845486160740400) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260711))) (node (node (node (lf 1646737) (lf 3375473) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 1008923970718318620) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 9298122896727891165262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 1044956069225103372) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 963864887183458348) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 981879282807242796) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7969822190140798730272) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 1080977169327194190) (lf 12550627475) (lf 12550627475)) (node (lf 1024029) (lf 9298239972726016966702) (lf 1024029) (lf 1024029)) (node (lf 123160135155916) (lf 124804636852246) (lf 123160135155916) (lf 123160135155916)) (lf 3195139)) (node (node (lf 6641602578041397330052) (lf 1144008871808172060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 8855364999165921312826) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608413863) (lf 1022431477373730878) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 1008905279020367900) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 8855419042361449857082) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 114357464449104) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 1080990361923141660) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 1135024762163740756) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 990879888884105236) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371656237060) (lf 98964972666932) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416606375) (lf 9371954890327439704108) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038939215151126) (lf 1022431474018287628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007273) (lf 990893084097576996) (lf 2007273) (lf 2007273))) (node (node (lf 10805797007) (lf 1135024762768031830) (lf 10805797007) (lf 10805797007)) (node (lf 516153) (lf 9371864822732938641460) (lf 516153) (lf 516153)) (node (lf 53332689952801) (lf 1022425977802244128) (lf 53332689952801) (lf 53332689952801)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3391835) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1144016568389681180) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 927853679062138956) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 990873291277369356) (lf 2056429) (lf 2056429))) (node (node (lf 9961593089371192508422) (lf 98959536390151) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288719401) (lf 7896017206044386557996) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461298454544) (lf 9298140915524447191126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 1044956069761974292) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 1008908580038639674) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 8412553062806469427246) (lf 1515689) (lf 1515689)) (node (lf 12691792317210438467608) (lf 124809334865934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 7674701319752812838968) (lf 2056411) (lf 2056411))) (node (node (lf 6509830173) (lf 1035953267681312868) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 9371909858729212428340) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 138003474579492) (lf 15101206689) (lf 15101206689)) (lf 3178785))) (node (node (node (lf 335897) (lf 3457381) (lf 335897) (lf 335897)) (node (lf 6862972516324592599178) (lf 1080977167783411740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 9371954907919625748556) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 990879888347234316) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 131950455947292) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026295952) (lf 918828887621337132) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 9298167939321234718810) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 936833391197290522) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 1135019265209892940) (lf 10805780629) (lf 10805780629)) (node (lf 1024059) (lf 8855401021365870575662) (lf 1024059) (lf 1024059)) (node (lf 121510733439131) (lf 124804502634516) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089213) (lf 1044956073117417542) (lf 2089213) (lf 2089213))) (node (node (lf 55528357437477) (lf 810742494416699420) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878649892996) (lf 7600977394952135344186) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229124) (lf 138003474677808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408175))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 1135024762163740700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 9298140911126400680014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 720654012013346830) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812127763) (lf 1080958477495304236) (lf 1812127763) (lf 1812127763)) (node (lf 3825639461) (lf 1144008871808499756) (lf 3825639461) (lf 3825639461)) (node (lf 48933972254741) (lf 9372081021903331885156) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 7969849211738563002400) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698373275) (lf 117656670355540) (lf 14698373275) (lf 14698373275)) (node (lf 8388976669) (lf 837768492375031860) (lf 8388976669) (lf 8388976669)) (node (lf 138553499295948) (lf 1022408385213284378) (lf 138553499295948) (lf 138553499295948)) (lf 3416479)) (node (node (lf 1368103) (lf 927837185984806940) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 981886979388637242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 1022425980218163268) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1026916379263352860) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 1144016568389894202) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 1044959921273897028) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 1080983764853276700) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9371954909019137376334) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 936826794127523854) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 837765197128482862) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 8855401020266358947884) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 1022398488668962828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 882793494203629600) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888236557) (lf 138547391594580) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 8486340042399976734772) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 1022435873004388378) (lf 69825498701911) (lf 69825498701911)) (lf 3383707))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 1144013269854748700) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 9298167921729048674362) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 1044959922616074328) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 3441023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131404458746023) (lf 1144052852273938460) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074416656526) (lf 1080987063388209236) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 6789194534027151147028) (lf 16040714415) (lf 16040714415))) (node (node (lf 98966248267908) (lf 1026919677798285319) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819259559) (lf 9371981911925203976236) (lf 12819259559) (lf 12819259559)) (node (lf 118761685926086) (lf 1022398488803180558) (lf 118761685926086) (lf 118761685926086)) (node (lf 1908953) (lf 828759094768107568) (lf 1908953) (lf 1908953))) (node (node (lf 10403111055) (lf 1035947769988956250) (lf 10403111055) (lf 10403111055)) (node (lf 4228259873) (lf 9371873829932193398836) (lf 4228259873) (lf 4228259873)) (node (lf 12986944728738332016672) (lf 124805307940896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195157))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 1008918473160097820) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1035940071327039564) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 6493947545257412608012) (lf 1958091) (lf 1958091))) (node (node (lf 13892706443) (lf 112159246352412) (lf 13892706443) (lf 13892706443)) (node (lf 91882494582086001678942224) (lf 7527109346167288709164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573321) (lf 9298167937122211463254) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177937) (lf 7969822184643240591382) (lf 16175177937) (lf 16175177937))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 5972893719) (lf 5972893719)) (node (lf 4228341787) (lf 918829987132964910) (lf 4228341787) (lf 4228341787)) (node (lf 14564384921) (lf 1022407285298987028) (lf 14564384921) (lf 14564384921)) (node (lf 16980484317) (lf 120958627856440) (lf 16980484317) (lf 16980484317))) (node (node (lf 15100813457) (lf 1135033558861054054) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 8412724202890844700724) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 1022425978204897318) (lf 1876195) (lf 1876195)) (lf 3195173))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 123151745450012) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1080977167783460942) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 990888684440387596) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 139647037456412) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 9371864818334892130348) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 9372026973210245202010) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 7010555469509138186272) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 981897977390645326) (lf 14564139161) (lf 14564139161)) (node (lf 8389091373) (lf 9371927869829187059758) (lf 8389091373) (lf 8389091373)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17114734817)) (node (node (lf 99517413499043) (lf 963864884028997660) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65428391796839) (lf 1022424879901212728) (lf 65428391796839) (lf 65428391796839)) (lf 3326265)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1144009971319816220) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 8486466146488078221370) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 138003474858054) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 1035951066443415580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232104501263) (lf 9371981930616901648462) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 7674539170375017906196) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 981880385204600878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 8486484153190006341676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775721031) (lf 1022407284762116108) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 990910676015448096) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378253) (lf 1008923970718318597) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 7600977391653600460852) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451407) (lf 1044959918455324698) (lf 69825364451407) (lf 69825364451407)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 963872580610506780) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9371972912422530613306) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 127558583386206) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 139646903238663) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 8043564137036567134252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1144040757645852756) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 855765299369590804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252047977019793414) (lf 918836587491065914) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 101167016493206) (lf 8043591159733843034158) (lf 101167016493206) (lf 101167016493206)) (node (lf 118211594469526) (lf 1022407284896333838) (lf 118211594469526) (lf 118211594469526)) (node (lf 134155989614776) (lf 990899681972748336) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 855771900466610318) (lf 1144034161180262490) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 3825606689) (lf 1080962874132299828) (lf 3825606689) (lf 3825606689)) (node (lf 123709890961569) (lf 1022418281489170468) (lf 123709890961569) (lf 123709890961569)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 1144026463994478620) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 8265105227498765598796) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 990876589812301836) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 5637373959) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 8043618180232095678508) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085556937) (lf 9298194958719975735382) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145137) (lf 7010483408616565243930) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078634) (lf 9371873826633658515502) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 1022421578950361108) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 972881979425620030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476967587) (lf 1135039056419192944) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 9371954894725486215220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1022418282294476848) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 1646725) (lf 3391851) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 138546787287068) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 8412679181188222074958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 990906276626694156) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 918828890909671468) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 8412643133699505373228) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 8855473106447699329120) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 792721501656055840) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707979) (lf 1026933973664432206) (lf 50031738707979) (lf 50031738707979)) (node (lf 1024053) (lf 8855473078959908634670) (lf 1024053) (lf 1024053)) (node (lf 139103053766861) (lf 1022435872735952918) (lf 139103053766861) (lf 139103053766861)) (lf 1974497)) (node (node (lf 125905692598437) (lf 1035922479140667420) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 7896134307331279798330) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 124809335210040) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 98961684070428) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 8265123232001670463546) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 124809335406672) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 1080989262411497500) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 1008923970718318676) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 7010483405318030360596) (lf 17114734831) (lf 17114734831))) (node (node (lf 83417800140907063963435012) (lf 837768495663366196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 8412724198492798189612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 1022421578413490188) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 6789194542823244169252) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946329101) (lf 1035945570965700694) (lf 1946329101) (lf 1946329101)) (node (lf 17114325167) (lf 8265060178308352278580) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1022418281220735008) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 172037) (lf 3293529) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1035930175722176540) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 9298239979323086733370) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 6493920523659648335884) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1171471) (lf 95666571690012) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 8265123247394833252438) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 936830092662407188) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429659287) (lf 963872583764852794) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423310975000) (lf 7896044228741662457902) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287332377) (lf 1022425976594284558) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 990910677089189936) (lf 1007675) (lf 1007675))) (node (node (lf 104464343285902) (lf 1135030260326170720) (lf 104464343285902) (lf 104464343285902)) (node (lf 13356277955) (lf 8265105214304626065460) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 1022431475628900388) (lf 15101272273) (lf 15101272273)) (lf 3244315))) (node (node (node (lf 204817) (lf 3375461) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 1008919572671741980) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 9371909871923351961676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 7010483400919983849484) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 119855827861532) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 8855274919476792344620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579089) (lf 9372081014206750490710) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 720660609083113498) (lf 974965) (lf 974965))) (node (node (lf 10805780631) (lf 981896877879017548) (lf 10805780631) (lf 10805780631)) (node (lf 483381) (lf 1144009971320127534) (lf 483381) (lf 483381)) (node (lf 12765696388194831515674) (lf 1022435872601735188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 115457101795695841518534718) (lf 990910678431367236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8338730055520019054755) (lf 1144052852743716988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 9298239976024551850036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1022431476434206768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863))) (node (node (node (lf 1384601) (lf 3408241) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 1026938369496236060) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 9371909873022863589454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 6493974567954688507918) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1008900880974118956) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 9372026976508780085344) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 990893083829141536) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 1135020364721520718) (lf 14698111123) (lf 14698111123)) (node (lf 3557138461) (lf 9372026949020989390894) (lf 3557138461) (lf 3557138461)) (node (lf 138553499295962) (lf 1044959918186889238) (lf 138553499295962) (lf 138553499295962)) (lf 3227907)) (node (node (lf 8412490009117514285188) (lf 810743593928343580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 9298086856935755857978) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999238) (lf 1022435875420307518) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359043)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 1026919677798285340) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9298140900131284402234) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 1044959922079203408) (lf 16175145161) (lf 16175145161))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 1135033558256893980) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 1144031961552699476) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 720657310548230164) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606359) (lf 8486529189186280128556) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748167) (lf 1022435872064864268) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007257) (lf 936839988267057190) (lf 2007257) (lf 2007257))) (node (node (lf 12819112091) (lf 1144031962022789206) (lf 12819112091) (lf 12819112091)) (node (lf 516145) (lf 8043708256622689763380) (lf 516145) (lf 516145)) (node (lf 53332287299617) (lf 1022431475360464928) (lf 53332287299617) (lf 53332287299617)) (lf 3244303))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 927853678659469340) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 7896134317226884448332) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 666609716973174796) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863934074886) (lf 98965106622492) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7583703087) (lf 8043591158634331406380) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 9371927891819419615318) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194321) (lf 1044916484390502420) (lf 16175194321) (lf 16175194321))) (node (node (lf 1761431) (lf 1008908577555300359) (lf 1761431) (lf 1761431)) (node (lf 1515673) (lf 8486340039101441851438) (lf 1515673) (lf 1515673)) (node (lf 12691792317210304249880) (lf 124804099981326) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056379) (lf 8560145035292481929272) (lf 2056379) (lf 2056379))) (node (node (lf 6509830169) (lf 1135032459349426276) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 8265123228703135580212) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 1044959919126413348) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211553))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1135020364117164060) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9371972922318135263308) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 720652912501719052) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 138547525812252) (lf 5436088337) (lf 5436088337)) (node (lf 1080961228892078224) (lf 7896125292435443646508) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966672) (lf 9371954915616207143002) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 120956614590490) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 1144026464464650316) (lf 12416393365) (lf 12416393365)) (node (lf 3959857197) (lf 9298122879135705120814) (lf 3959857197) (lf 3959857197)) (node (lf 121510733373595) (lf 1044959918052671508) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114833137) (lf 990910679236673616) (lf 17114833137) (lf 17114833137))) (node (node (lf 55528894341157) (lf 837764092583575580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 918836584202731578) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 96763667791920) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457327))) (node (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 1144031961552699420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9371927887421373104206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 7674638246268285353998) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 1080958476085460999) (lf 10134659219) (lf 10134659219)) (node (lf 3825639445) (lf 8043744281021662281772) (lf 3825639445) (lf 3825639445)) (node (lf 64327403610133) (lf 9372026979807314968678) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 990896382364074016) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868947) (lf 119855693643860) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 7896044232040197341236) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1022413882771505178) (lf 53332690034775) (lf 53332690034775)) (lf 3449251)) (node (node (lf 10846892702916925472774) (lf 95663149137948) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 1008908577555513402) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1022431477776384068) (lf 1908841) (lf 1908841)) (lf 3162439))))) (node (node (node (node (node (lf 286727) (lf 3375437) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 1035923578652311580) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 8043744288718243676218) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 1022431477910601798) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403029131) (lf 3506547) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 1135026961187029020) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271347279) (lf 8486529207877977800782) (lf 61029271347279) (lf 61029271347279)) (node (lf 7584210991) (lf 972855591146553358) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 918829990421299246) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9371909854331165917228) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 1022399588180606988) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2072821) (lf 891800693458386976) (lf 2072821) (lf 2072821))) (node (node (lf 2214830107) (lf 139646903238740) (lf 2214830107) (lf 2214830107)) (node (lf 12819325103) (lf 8855274923874838855732) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701903) (lf 124809334964250) (lf 69825498701903) (lf 69825498701903)) (lf 3178761))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 918836583665713180) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 9371954898024021098554) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 15235514462) (lf 892971) (lf 892971))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458745999) (lf 6862972516317008347180) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416623758) (lf 1144037459110920276) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9372026984762097385646) (lf 7010555462912068419604) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 1080962875541815348) (lf 1237015) (lf 1237015)) (node (lf 12819161239) (lf 9298239971626505338924) (lf 12819161239) (lf 12819161239)) (node (lf 118761685926038) (lf 1022399588314824718) (lf 118761685926038) (lf 118761685926038)) (node (lf 1908921) (lf 7969849220534656024624) (lf 1908921) (lf 1908921))) (node (node (lf 12819062935) (lf 1080983766262743130) (lf 12819062935) (lf 12819062935)) (node (lf 466993) (lf 963869282075836468) (lf 466993) (lf 466993)) (node (lf 1585320401054597152) (lf 1044959918857977888) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277077))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 3154468875) (lf 1035940071326973980) (lf 3154468875) (lf 3154468875)) (node (lf 14698504387) (lf 1080976068271833164) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 6789095450437302304780) (lf 1958059) (lf 1958059))) (node (node (lf 13892968591) (lf 113258757996572) (lf 13892968591) (lf 13892968591)) (node (lf 97318524526761) (lf 7600896322462261133356) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353743) (lf 9371954913417183887446) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177905) (lf 936831192174034966) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214797333) (lf 1080966174210916410) (lf 2214797333) (lf 2214797333)) (node (lf 3959840795) (lf 8855355985369596788782) (lf 3959840795) (lf 3959840795)) (node (lf 15101272265) (lf 1022408384810631188) (lf 15101272265) (lf 15101272265)) (node (lf 1139548161054703836) (lf 891817186132803646) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123156108083344) (lf 1135033558995271782) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 8486511179185817124916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1022431475763118118) (lf 1892579) (lf 1892579)) (lf 3227941))) (node (node (node (lf 1187973) (lf 3211625) (lf 1187973) (lf 1187973)) (node (lf 3020201997) (lf 125351037141020) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 1144027563506171982) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 855760901323079692) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 783720902088310828) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 927836086876094508) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 9372081016405773746266) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 981897977524863054) (lf 1269787) (lf 1269787)) (node (lf 8389091357) (lf 8855446057362144362542) (lf 8389091357) (lf 8389091357)) (node (lf 1126020317460381850) (lf 1022424877619511318) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072817)) (node (node (lf 125905692565667) (lf 981879282806915100) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 8855355991966666555450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3359055) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 837768490630152220) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 8855401027962940342330) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 124807858077766) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1080987063388209180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 9298239990318203011150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 990876590349172756) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 1008901982968873006) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 8855419034664868462636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317923927) (lf 1022408384273760268) (lf 65427317923927) (lf 65427317923927)) (node (lf 16980549813) (lf 972865486751203360) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 1008923973201428566) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 918833285667848244) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 1022407286104293408) (lf 69825364418639) (lf 69825364418639)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 981886979388424220) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 8855473085556978401338) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 7969633027961332547596) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 94566925828124) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 8264925065921484406828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1135039055815114836) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 990899680093700116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 927843786745823290) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954029718) (lf 7527109347266800336942) (lf 104465954029718) (lf 104465954029718)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 891809489551409200) (lf 1024123) (lf 1024123))) (node (node (lf 87971266216078) (lf 1035951068658057312) (lf 87971266216078) (lf 87971266216078)) (node (lf 1441185969377509408) (lf 1135006070466052148) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15101305041) (lf 1022421580024102948) (lf 15101305041) (lf 15101305041)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 113255335444508) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 8412679180088710447180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056363) (lf 693631314737446924) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 9060384796) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849681) (lf 8264979109117012951084) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579145) (lf 9371981935014948159574) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 7674566195271317061658) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972959257) (lf 1144016568994218042) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078618) (lf 963865983540953134) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696389844703002698) (lf 1022424877485293588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529086) (lf 7674737355146901635140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 1135039056553410672) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 8486529193584326639668) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971941) (lf 1022424879364341808) (lf 59930430971941) (lf 59930430971941)) (lf 3211559))) (node (node (node (lf 1253521) (lf 3457387) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 139646433132572) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 8486466157483194499150) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 936825694615896076) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 927836090164428844) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 9298086849239174463532) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 9298194964217533874272) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 7010591498306157215776) (lf 2056371) (lf 2056371))) (node (node (lf 10404224881745549475850) (lf 1035941172919189582) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 368669) (lf 9298194936729743179822) (lf 368669) (lf 368669)) (node (lf 139103322218701) (lf 124809334931478) (lf 139103322218701) (lf 139103322218701)) (lf 139654890127584)) (node (node (lf 125906229469349) (lf 1080958476085461020) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 8265069188806141919290) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 1044959920468590648) (lf 131407277777095) (lf 131407277777095)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 963869282075574300) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 8412697184591615311930) (lf 13490512069) (lf 13490512069)) (node (lf 16175145189) (lf 138003474939984) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 1135032458745249820) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 1035945568885194836) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 7674566191972782178324) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 918833288956182580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296204436) (lf 8855446056262632734764) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641372183) (lf 1022424876948422668) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 990888686051000356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10477894764999764770828) (lf 1080981567239487574) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2089151) (lf 8412634130898297126964) (lf 2089151) (lf 2089151)) (node (lf 53332690018385) (lf 1022421579755667488) (lf 53332690018385) (lf 53332690018385)) (lf 3260685))) (node (node (node (lf 303109) (lf 3342681) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 1080966172666970140) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 9372026955618059157562) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 7010429357724455305228) (lf 1958125) (lf 1958125))) (node (node (lf 43433863553039) (lf 98959536390149) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719405) (lf 7527082324569524437036) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192721) (lf 8412697199984778100822) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 972858889681436692) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237139) (lf 963872583899070522) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 8043618181331607306286) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 1022431474152505358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 972874282844225584) (lf 2072827) (lf 2072827))) (node (node (lf 104463940632718) (lf 1144037459580928096) (lf 104463940632718) (lf 104463940632718)) (node (lf 13624713411) (lf 8855401024664405458996) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 1022435873675477028) (lf 123709622460577) (lf 123709622460577)) (lf 3277083))) (node (node (node (lf 335889) (lf 3391845) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 1026933971449659420) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 8486484170782192386124) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 7674566187574735667212) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 123154362794012) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 9297996777246626889772) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855446076609906966728) (lf 8412724223781565628506) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958547) (lf 990888685379911706) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 1008918475643289676) (lf 12416393367) (lf 12416393367)) (node (lf 483373) (lf 8043744282121173909550) (lf 483373) (lf 483373)) (node (lf 104576584825607806998102042) (lf 124809334915092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114718399) (lf 120959433162820) (lf 17114718399) (lf 17114718399))) (node (node (lf 1351717) (lf 1144052852877934716) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 9372026952319524274228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325))) (node (node (node (lf 1646745) (lf 3441009) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 1035945568885194780) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8265123242996786741326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 7674566188674247294990) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 1026915282100977708) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1026915279752036396) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 9372081019704308629600) (lf 14698569875) (lf 14698569875)) (node (lf 1126034062429536434) (lf 828750298675085344) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12550627467) (lf 1144027563976278094) (lf 12550627467) (lf 12550627467)) (node (lf 8389042221) (lf 7527109350565335220276) (lf 8389042221) (lf 8389042221)) (node (lf 1135030266232520908) (lf 1022405086678351898) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260675)) (node (node (lf 8412526037914533249156) (lf 837765192095219740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 9371873833230728282170) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999206) (lf 124809335259198) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490115)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1035926877187244060) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 9371927876426256826426) (lf 14027399365) (lf 14027399365)) (node (lf 16175145129) (lf 124809335472216) (lf 16175145129) (lf 16175145129))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 1144040757645852700) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656582) (lf 1008926169741606996) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911023) (lf 8560009907512451268628) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 981883683739484212) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308711) (lf 9298185928430976794668) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 124809334849548) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007225) (lf 7010591507102250238000) (lf 2007225) (lf 2007225))) (node (node (lf 10805764239) (lf 1144031962157006934) (lf 10805764239) (lf 10805764239)) (node (lf 516129) (lf 8265069185507607035956) (lf 516129) (lf 516129)) (node (lf 1585320401457315920) (lf 1022435873407041568) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260687))) (node (node (node (lf 1351813) (lf 3473755) (lf 1351813) (lf 1351813)) (node (lf 3020251171) (lf 112155823800348) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 9371873843126332932172) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 8559955859918876213260) (lf 1941675) (lf 1941675))) (node (node (lf 11745239183) (lf 102258473926661) (lf 11745239183) (lf 11745239183)) (node (lf 7583703085) (lf 8264952087519248678956) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573325) (lf 8412724221582542372950) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194289) (lf 6789122477532624715798) (lf 16175194289) (lf 16175194289))) (node (node (lf 1677910037) (lf 1008908580172857402) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 8855274920576303972398) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 1044959917650018318) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 891813887597920312) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 1144039658604183652) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 8855419039062914973748) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491)) (lf 3244321))) (node (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1144027563506122780) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 9371981929517390020684) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 8560009903114404757516) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 139646432673797) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 9371972930014716657754) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 7969741125347505913888) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 113258623828046) (lf 14563877013) (lf 14563877013)) (node (lf 3959857181) (lf 9371909855430677545006) (lf 3959857181) (lf 3959857181)) (node (lf 1126020867820241098) (lf 1022405086409916438) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114833121) (lf 972891875030270032) (lf 17114833121) (lf 17114833121))) (node (node (lf 88253503491431971867082756) (lf 918828887084204060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 7896125300132025040954) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 124806381682736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873))) (node (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 1008926169741606940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 8486511193479468286030) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7969786151448175050766) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 9372081023002843512934) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 855771896439357472) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868939) (lf 125353251864660) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034767) (lf 1022424877887946778) (lf 53332690034767) (lf 53332690034767)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 963865983540641820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 1035930175722389562) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 1022435875822960708) (lf 62129454243941) (lf 62129454243941)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p33395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a265bc581196d42fe39d8574a17b01740f090bb8f8a1e2285cc5b1038d1e3629e805d0f1a20ca859d0b30f1542de208814f0b3a14f425e90b5906242ce4448818a1630b4c03d50af80960aca3e3c8890f8d27064df89c100f542b6073807aa157059403d50a98dda150429350a78b1a31ca852c14302a2146a851cf7b0dfa18943a050a189de0ef41fc509f8e76158c3228758a13b0bd41799036a137168c7d5cfab107120a64468828902b214c40a509981e601ea84bc7f30fd1219643d8864a12b0adc147509387ee17d2848c6b1056a0aaa847c63b0c6e0e5c3ac508d89d215f42a7508b81e61384844c07905b9421e32e900ca10b225c426480f9142203a841c7130d121d32840c6490de2159283fc3df0bd141f62ff86b09edb19a404d8f6ca0f713042514f71887211ca7b7c73d1ede0d447b882f305ea40f23d9c88f0f6541e63c6805c9edf1cf4328825704b23dba83bc4e90a3541d6098807a90df1a0c3a6463590de18d2839c6710886413a81dc73d0dea0bcc17a903b0acd1dee3bd8894a0e312bc359506f85da401a815c253205541b60b39058a0d7094c3295069a06e194a833c0c709494136826882899c3228441c417f8e7a05fc2248ce120c91d4e3988752a0cb1cf412c817f06a1418e1fb8f6aa0c31a343a948518d2e3f2a3c0c78110a13e2e39e8f8aa0bf09640bb905d8712408a82dc5310a35416639e82ed07120d3a7bec3831ef9411609e81b085b31cf482242d785b201c416b50578e7a0e2c3ac50558e7a05ec7bf5053827a0cc2828c13d0a55413e34b8652a09b2234452504b888a110401850498e621d047f6874f8e621c4c344874e8bdb17042f650478b8e1a741fb85faa08b05ec5b65043845a089c2ee486b8b8e172c10847858f0a21ac31a48418f022102815c2ed02ce1cf481550418cca227e2c68731207e1d0444987851072227c3f8503f8b1a10cc34687310daa1b5c3a684dd0a9d20ee44b883aa07b112481dc447006140e61268ff98e7a0bb47fc5037887e10ec01850358e9a137626e883aa067024c1df810b006140c633d827aa05f0a6416d502d857e1ac2815c38d06a540a62ff85eaa04f400c45250258b92172c01850238e7a0bb41a950218e2a163c3a6501f9136202e43d880aa03b1ac480dc895112e21d23b8c7710f3202ea80ccf7710e5405e32e87dd0d6240563ec88a110e5404e33e8fcaa0231a0c807c7310e9d403615f86b2a017171438686730bb940260638253071a0aba803c13d06553fb67f6889ea00b1bd42964ffd8e623ff2801c88d10c521b6122828a8fbb08f415c828a8eff21b431a477d8b8219fc322874f113e229445387850efa1dfc43988630fba17b4145829107ba189c05a84a1200312ac3594fff81d60b6a7fec23d07060adc3aa8fe905153fee31a883f10f621ba7fcc38906993fde27285189feb13bc09e852c8e9b1cc43a64807907222844034ff38b5a06d27f8c245057a0a2a7f7c8391fdb22844494feb90f61f727f4c7dd10f6229a3c6c8710f19041e17886f7020e0caa7f3c3b507f50c5e01f8227039607da186c30d0dd20c5a7f2c0ef038d3f8e27785608203040c08086f69fc30b9c1a64fdf85ca0caa7eec03d0e1604927edc03d02ba01ea7ecc1cb03e93f5e38583109fab01441dd843907f13f4e0278249049608427e8c229044e09ea7e7c6750cde18827e6c417083211ca7e5c73d049a194a7e4c69d0872194a08ec0ff02393f1e124867d1f8b10f43294fc38d9613827e0c051083a01ea7dfc7390ded3ef605680af0cfa09ea056c03b01591f1644887c48003003c001800100ba0f843c387fd911e1ff27ddc4cd00f53ee6126828104f60d4404380eb015d3ede213807a9f6b03f40914f918e763e4267ec06f0a952c8e27285310a312a6e54d8cfd16453ece35284a89f63150c2924cfd871233f27d7c17502f200c27c0c4ef0e763e042b3844707f53eb67b9859e9f57228442544dd8ef6228a26bc4d700e613727d4c13d036d3db6256842f08a9338637a856696db3db42b34b2395362db46708b2319f93e261f880309eeb12b42d14b2382f62c8a5b6ca9b16da059c0b48f75185d2c8e39e836f05da2c8c12683529eeb1cf4176836f164609341a84b6d95362db467ec359185d2db667e82ed16d932ae2df87030cc63e225b6c5810e623dd45b688a30ef620ec6554fa78226140a7d2c13d0a4d3e8e17383149f4306c414f81ae9f3f14c42cf4f9d8b8a176a7cdc7ad11121e723f8c7310d1a10cc3a686db0a9d1e0e3c187f09f330bb437b4f739eee212a5b6c7311ee62db27cbc3cf00613e560f5807a9f271cec2778f918886157a7c7c73b1f013e3639e82ed06991f9e45188970fcd3e2e176825306993e260ee85d696db0e1c5b64f87895a167a7c2c731107220ec3c2877b1126228c3a086230e993e0e3cc888f102d3df6398875111461dec41d84310cd23df436e854e9eeb1cf47ba834c9f03110c7bfc4ef0acd3df6398868f047a1d3c31a88a310db225c4364f7b8e66139c2a74f798fda3dde450889e9eeb1cf41a781670e663dd4655c55109ce32aa7bac25316da191c39e883b0ef6228c7b9875919f93dce34783830ea53dc62b286f506a13dbe2b28f6d89ea13dc0184f6b8b8e1a7c10785fa9ed3160c21783df091d3d9e3408685190d3d96037807505b9) (ReplayFast.packedGroup 6 0x2242897c3c70a62139438084fea25b04ac895c7a90ef144a63868f9ca24f12fc21c849ea23b10c44294fab9f56168288cc5d321f313fc86bc82510b94316332874090f312b443c50b78862153a851c5690abd423611b8620a0ff10cc2a7501789fe208441e4ffd81c601ea7dec4ef0abd3ee61e385d29f0309141a54f6990521462250c645094132f61da83fc996b10c47bd477d8e621df25b6c0331979228639e8fb8912f171488c48918e5e428a447c2b9202d223639d8b6c911700ec7de488981ba42da443c71720fd22063478ffc90f701447c047f18b1a1fc243cc68b1ed121c62e0911c90d3011465a45e98b8217a242fc04f21ad216611a90c490af1cc487c48538e6642323eec6870fb9174e2df85d2822b00d408a41e1806e07820efc03703bd0f2e01c83ca879300e41e443cd80720f32050c0330141028e01980a2813b00cc04e409f8066027a052c033014904ae022812a825b01140964129808a04a208cc035023102e602180b88177010c05d40bd808602f20ffc04703fd0806023820083fb011c0fe411b806a046a0f1c03703c5045e01a811687c701241f143e580920f921f0c04907c10f9e02483e68ea31cc43a845eb8b8217aa3dcc8970f71202644b88089093225c42b479191421e423c7c8a10f1d2116450885e8eef21c43bb47f990e21fe23e9c8710fa51f2643887c88f2f21c43cb479f90e21e7a40dc8711035200643888008eeb22243ba47d191121f423d6c8890f591ffe44487fe8767214c1d9482b90a620aa412c85310492036429880c8c6b21ec31a483790f621e2410c88d1041207644688588fd71fac41b48058fd620723fbc7eb10091c6642487188feb212443447df90921f7a3eac8490fa91f2e42487ca8ee722443b947f3911e21123e6c88f0f991c6644587188dc7221c371479191021b8a1d9c7f707651e3e3fa83b280bb1e4402e47898f1e01723c3c78900b91de63c3805c80271de400947778eee004a3bac77500251dce3b980128fd31fa43f988ab0ea940a634085c120514186398906086971cd41a547418e5e1d023aac7310ea9154e39985528aaf1ccc2ab454f8e66153a2a8c7330aa1155639985548bab16fc2ea45d78b7e175a249c051092544462e49110a1c3171c870510d89824432850c0512141410e2e290429fcf01447f35031849a40c2804c6a52011408634690209eff1cec7bf4fe38e763f8a7f0c73d1fc13f661138fd8823b00f408e4211809e08421fec05107f91006028840087f701441fd43f980a20fe21ffc05107fd1d6639c875883eb00fc0fa45638e76158a2b0c73b0ac10d4e39e83528acf1cec2b3455f8e76157a2b2c73b0ac902c601d80b0815f00ec05741d58b9607521e0c5c90781048e01e8122823f00f408f40c9809603222fdc5c70bf53ed601e8fb4816700ec0594121807a0482092c03d024917762e285dc8bbf17142ef45f98b8e17e22fbc5c70bed17d62e385f483e700fc0f941f7807e07da0fcc03f03f10f5602083d487a701041e943d980820f621ebc04107ad0f6e02083da869b1cf41a6434f8e7a0d3a1a8c73d06a117862e285e08e8f1cdc3a34021807e00822edc66b0bb543c633890f0a1031cec840486b809e21aa892c3fd0b920ef437b51238dee04346fa51218c96096412b86f7223f13c427980309beb192c88f4d4d9bea37c46a690d3829600e4869511f8c920254812511d8d1217aa249c49307760fea149c29505260ca287dc5c7041e43ea88dc2ed0712414a849c6970b8e18448495115a22a014429551198b96192c0fb827ca22f10bc2568490a2171c4c38a8ccca2130cf48844c73a216161c2c28c72a217320c2c78cc4826b04d488551158a56149c1de83faa227058c0e35111883610841e050d58a8e4352887c183031e3932886c69708721292885c5450a55442619d807aa20f3ae40c78e708043018c01081f69db30f1c7578ed9031239aa842c33d02620caa44ad08511294416874892a8faf21ec3eb510388663dea880c1891aed43fe1ef8e0ea1fb1a5c26384a6a1f7184487050f989d2162c2a8481390f6204a87bc3830702241287ac58b0e99434e27d90d28a3b147437b50f3807600fc14050f1807600fc165824904f943be23b90ed8ca20a02875c92921d31c2c87450df856e437a874c03d007e0b9487447d991421f62874c3390625439e10a8dca997b017465e80a4a1cb094c1c382b2a1c70da447f50e18d2617da86fc23d051520e641c88a11096167a86ec807089d218e32382808bb717142ed481190c6223440845db8e12185c2ed485b90f6216a3b8c0430ee117a634485e88f1722243c5805ca16712ec859805ca177017485d81dea1b70c5c19650d990b2223444c50d7853208423d4c88f0f5143562a4807aa18b05848624883912e220c37150a78382429c3d650d3a1a6045c41787a591221e92869c40d0a7932f63c98788996b03dc0954c75996a15f42bf858118e932d665a8c850b12331a65ac58b0b1a31aa63bcc770b1e32d263eccbd0b0631f2634c5850b0e31a2868ccf719b6162c66250cf809a013c19850cd8e06221644688850dc5432e29e879d1063222441847bb8f761e664478798a14f22243df4c7b98f6429c65d4c7b8b16163c63d479391221e4a864c13d0659431e0b190c581de01ea861c04d009e0cb2860c36506c2)) (q (ReplayFast.packedGroup 6 0x276450485fd0e9a229c41b902ca40727e43808a05079e1bf4505867910761b5c2c0854f0aa2189431692b108de059c4fc86fd141619e438289f50e02281436a86f9116622d43b3874d1412229c41b92b313b20afc35885fd0bba07a41ab89f705ce0d4412c80312406040c8e852b383e2177414185fd056a1ac2958c6f90e8d3dc625f8f70a55f0ad494d52a3a546229a956c2e71f464aae187815d023d4aa60f8867704f521264248874a54f0a0c13f81e5049e00c2952c5ff0ba54a8e41b86b0a5431964676837313f94a7e19c8fdea53b40643a6529b83ae09ea94cc15f0a95466633b9198a52f40643574ced8dfa1d0254dca9b19d904be0158025025e488294ac10125114a4e1fe83f91faa47c2948c4390d4a49b2155c69f05551de69418778a51f18dc322847688fb11f431e8474a51b11c42318652a5170bcc12b8350a513056c08f52878bce07fa942c0dd0f7e0702941c7a902511b0e0c780a48d77109c27086c30d76194a940c0f90306045a85ec7110bc1129e3fb87b08943128425347df8d361d62162c7890fbe0b12302c047006e072485e81ff0f9a1f0c3bc860503c149fe07984e0a4fb11ac270527b81da137a93cc07900ea152a8f3c07523cd49de094801103f949d60b081c6a4e710741ff527180e6071a937c6370c8a11e2936c67d236942f601b86030bfe42f23b8c0830ee149ae07e811ea4d303bc16d8075038d499e0749112a4cb480408f870b0201407632c901ca4c710243c5526181e6137c03c82daa4bf0b941945005827a4014829525d8d3e083c2fb525b8c7a194413d446d8cf61c3c3a3445d88ba11b43295259843a00dc022814320f1495e0a580f724ab1454095525392be16344be525182121bda927c2e50ded49360e781f6a4970454005809ca49303fc08f431d863a1bda2ecc5d907ad211e3cf8846a48f021c057524580fe02ec04f879b8f261e6a921c6770ca609bc2ee524185e200c2917d22f0f3948fe07d817102561eb43da523d8de60cb291dc4430acd3e2688f92210a4a04e47c45239845e07da80ed01d0e8148de82591f0a44708c40fa4fcd8d2e13043378fcd244548262778526999b30341ad8ccc96af16045ab50bf86b2289266bc5850b16335a7e6c697098210e4252866f241208d414f80e5093e014490587670eda44247e690bf00e6105c16a826d08ed48d607d8128a46703440678ee6a463020c05d4e7581ba034c73a522f8f5a04a2904c6f10b8e130433784390d2e44340d4849f0ace48247e687670eda15d2916c697094948ae2088e1ca453072410050bfa17e194a913c0d30f971f2c3c4460b8f121fd4305522583762a62911c7270da53cd67758f350b3a3cc2910d11f0a4d487e389874f204e17a290ec6f50a4d486e122828e997b105c65e52198496194a90bc1c903bd485613881f4a4270c046da8db71b1e36c42ce819121a548466ae83011b79483e1aa836906d6277265bcccb196e32fa906c37106b60db455a520b808200ec23b52098b921bc41fe84a50356149a903c753240b3dcc2d152038e7a0b9c38583510c961bda7ccc73d1f3148060af8124a3ff093481151fd85da47928fdc2f506a147e627285029ffb3ff415751f781d202ca8fac69d23e708342fd51f18d3a194a8f7c4ad18a547b6176838b069d47ae29885a0a36319848d851e986b20dbc56a51e780de0b6a8f2c38704a60d4a8f1c43108ad47860898504a3b741e48ed51df8d1e2d9a8eecbc919d2077458b51db906614e28ecd1210699475e38a8750a3ab083c19851d38db618b42a751d1867247028e7c7530ea2188c36a8740a39b2fcc2568be6a39701bc08f51c98d3a0fdc2fa51c783ba1c0c2ea51c58cbe1d028e1c68f0ea547061728fd6a37f0bbc10851bd85ca0ce418751bb849209fa8dcc249055d46de38886f6a36b092432951b389ce15428d8c3c70bad46be0f8831497332e642568ba0a09b413483b51ada096194a899c711226546ae3a08fed0ea146a6140846f0bc1469e8908350a34b12fc8d1c43922cb1a748b251a18e223e728cfc62f0a9d46760428030a3371c448ccc1f10bb9465e12c9022a32b17f42fb519383e217828c8c78b0f39416e272905aa31f194413f518d81d211da5ead18d17aa0d7c61a518d86f20d9c5c3518b80e60f528c4c3f30061461e03784e0a30b0b9c188518383e2460633b85e0a2ff1a94329517d89ca13fa8bdc7150a621d448bccf730b4145de126834ca2eb0b9c37b51738b8a1bda8b8c84111521d428b7c8a30ef61d028b6c65f0df61d028b5c24d1fc145a604480aca2cf079413d515589ce4552851c43d214545961fb849e8e431a7437383f70bea1c84292516387720f4a7c2cf850a9e189431691618e823fb43a6515f8e0a22128aac6fd11223e142a788a322a9146e826851aa2bb1ffc40c515b909a212c3bd8f7722b31d04311874ca2af3ddc2a791558c5a1d328a9c5fd07ba17d28a8c8410aa1453e34f85f4a29b073c0f9514b904a22728a4c3b507f1451e33085310e0213948a2c3c709fe113c8a1c80b1045450642088a9210544fe41d854ea27b1bf486243d18cea0f447ce48839106228a894c6732251405e1e39016a27708e431051398f121f540fe513784321e2a89ac25306993ee63308fb8a02f405c65a513383e20c3a898c8a3107632d2448c83b0ef6) (ReplayFast.packedGroup 6 0x1c343a352fd8d421d628ccc71123314bee2c5858118114be6603858518294576208859709060f848ae84b8a5ef18dc31f82aea5eb19dc7ce52f3876a0f5a978c4430949148e29186f6a5df03ac05642f385e6095c1a652ed8bc208cc7ce52eb8cfa0a0296fc0eb01e611da958c71f0ded4636078918c8ccf013402581b686a705ec317835285b34bb4506866705b1469e21e85690ac5199e3b48a0b0cce27fc38a88b3116a0bb41c483531402162c8d342d9a5da283416c8a0286a705ec12c835285b34ac433389ff05b228248c988b3116a1d9c505903b14024b760bd91c584b20d44317c6f50c5d0966328825704b222328cdc0ef222542861e392c08ccf0b6450486670eda280a333c66713ea4bac96f4667a5da283495892eb14160b64504873d05ce1c2c4fe8667112633847bb9083140e171c34990930c2217d437b89fb07de428496e4667a32647146768a050caa185c8c98ced238a199c502919b13b14bb616c876114114bae16c8767141140ee38a84e91f09221e2ab884111524082390c5c1110d0b6616c8a0d07161c8481d8a010dea0b6450692bd8eb2191c0bd8352a07740ec95e87210dea138c16c8a0d2326191c35089fb086615fc50183910ed20d4c50581670cb21d047f78554a57b1c8427182d9141a464c95e89fb25d61d6c50552eb8cb24ba63a08fef20fd4af616c8a0d0d42415a890c83920fd1c8695e8a0b0cb21c844ff912114020b6450692e90ec6280a974c4e9232615f43a0889319c215440b391eca57b0b6495e472185b228348908a010716464c3ac87210d421d8c3ad89fb1406282c219857f096219643a0889b113a204c3c0848f0b3e0f748b9c52f0a49181610f8604a2df3b9c77c83a11de1448681d864522dd40ee16c905714191c8633f87588c5f159c224903a85b30b64501862f0e424484500844322e61bd48b752e787ee4b862a092db89de14928fac4f509ee05ec1a9825704b200c28b9c4430ed2282c45988b520ca45bc27a84f700620db41b889f513b20794956516f82f6159a890c2d914061da450591930cb21d043178683116622d439e88931eee43d44ff91210dea45bc503874f06fa47628b7c68305b2280c3b48a0b11263ddc87a89ff224222d445984f30e42226c41b865907ee47242fe86af095645948fa904aa24318bc89089fd09ce1a0c4498f7721ea27fc44d8865113218bc39891930e7a1704389888505be4b6c2ff9173140943d638a90f48e430b645018769141619644fd872122de227c500516f8ed2282c8c984ef13fe45bc810472185b2280c3b48a0b0cb218bc4fd8721232645bc8419121a242281a966c42f091d4a862fe86aea243171c7cc4721916622d439e858f0b1a27fc50084ef20aa05ec324844920761bda317c2d914061b9c317912105b2280c3b48a0b0cb2464c3a0889b10ca4a84500858b113e27fc4fd92cd25b61c8450352db90e207ec88d52a185b2280c3b48a0b0d06464c32c86e70e82224c7bb900f06fa1ba4950916113fd4b362fe91c9140e17fc3848a04a543408496d89faa2c341540bd865106a5448616c8a030ed2282c32c8683232644848b051a7a2aa27f2890c6e705b2280c317c71513fe15047d242d98d061aa495882d90e261c5450389ff0c5e16543a4876e8c5f0bb42e388b3116a1cf438392e71f32448450092e1108222a43a9837d06a605dc88d820d223d0b6634192b10e9a228c3bd92a11416229c41b880b116622d431789f90966196c35982b5057e276433d824d04fe025c22a842d086228040bd817f25160b62317c68325621d34451883b0ef64a845058707114a1cc48c988b3116a1cf433c874713fa15b450084e70a9e15443178167110a0b7c9668531234e27fa958c585256227fa973c4ef0b8e4b963838f98a5c712c4219848ea5c322cc45a873d09c61bd485b912113f219e497052b18b02161c50092b113f53f262e38fc8a5c3171c83f854f13f610b48f852df86da282a96ed10314014b6e0bd923aa5b31c2c173830ea5af084419452d58886127a969c5ff25a31a0481652cf8ed2282a966d2d1259a4b3a968c8a90f02229c41b86830ed2280c2c08a010ada27e4259865b0b4e0eac35952cf93ea22a43c088a510421da450191930b3e12cc4fc856d1402139c281810f23a14b363b48a0323264b3c9668a00a59f22a43c08769140615b44fc84b30b3e16142c389ff13f63e3c0bd835513ed4b36451883b114a2084398858109ce153c281862f05f22212963c24d258d4b2e0bd9058a593042c27c52c786fa3e32816c65d20594b168b183d3076a1492961c85b107d4b062e9844f256b203442e5193a56a282c8c9876914054afe307872ca56f0f7c810858f114e204c2475193a56e464c95ec75b14194ae61cb8fdea5671ce49275203872e1d628c9d193140a1c044fe5193a326480c4fa5193a56a282c33991930df24acc45392b9106e27640f885dd0ece17f450492bb8d06196c25986aea5674ad49598a0aa573229c41b92b51416464c334876714120afc34184b30d65464e8c992b794164ad637e89fca327464c45192b38daa1d9c50486830e9a403c2c285870b020e044ff89fb140227dc958c17b1f1d480e38289fca32727f441d89f90daa1b5c37c86fd0e021c145058a0513ea19e4958856d14021604901854f2326176c7ce86250c5a))) (q (q (ReplayFast.packedGroup 6 0x44826a6c04b00be0acc16d4bd197022f341c08d4c979f0ea45c1cde90b3a37aa44bc2710c9643cc37886f3124a1c9c44b804f06464e32492d39b1b5a0c046a54897912e09c49cd937b0c9643cc12e90e7124a35746a78d471a9635142e88047039208d439481e105b64ebc3e187c5050a1f343c3928701ba35440b28d52924b1bcc3788925272a01948128137021924969cd81b9060235e46d680f90e52484a08dc0cf1a6d04660dc86f30dca0bdc18887270e524db49d7889726d2046c6e78d7f1bfe370c06d80f9008e046244bc403272a4e2208dd3af26f64da444b8d851af635f427d804701b6046a44bc1b901f20eac6df8dd7008e434c0df8118814719ec37287670ed21d1c32586f30146225c9c0939f0621225e32590f3112d078e140923904fd028e33d86e50c961d1c2e285c901460a040f1937d1b31078e0518d8f04ba19ec372864b21e61da43b3827b050203ac6cb8da7056a1d6c3a385d103c60ce4199892506024cac6a149258c961bcc2e285c7261e2f3c5e9835917060d341be83af1ef21d3a0f1cda7081e363c2e8821f006e192c14090f30de61714372825d1b2a0c3c39682fb240228745e88925178a078c6a183590f8a05245c18787114212dc8ae4d979b1e00dc2e285c70b961c9c8468725260e08dc7e08d950806109c6cf82db1b360bec10e8d9d02a201241cd8d9710be0a7c6c88d2b244e485a051c0a304e2364c62983a71b294a8e3568d9ca2bb11ac6ce4c5386724d4a051c67b0c9609fc91c822f27820ce40514c4f89f64ca2051c67b0c9609fc15a8d0b0dca1d6c3b386490de21bcc2e285c704ba0c446ca80a31b3e1cb42fe908d083a108c2138d9b1b32367423b83b1089a03648ae93c3024e14542948c5118aa313c62986812546420a051c7670ed217142e48725263e057c6d38d9902a6047c20782251abe03fc0228d77031a02049de87952776028c6ce844b27694ef6019878b277a0e6c6cb53c18de61b949e083111b2a050c9e1c1531abd4f061838729277f350c0a58d9ea77b032c06682db053e34aa9ddc44d01b202929dcc13f01ee04a29dbc6f30346067c19853b5884a49fa9d9c837107d4e360869024a7134e24702840b1c39439e9c690e71b794ec61809216a75f053c0a38d54a75b192c87986f10de61714372804f062e409418883230219045e83c87a7022d4eae1d48dee8f97491c235930b03221f2c6ae84131aa51f2e37985c50dca0974138924726160c3c6a2846f08d64dec6ae8d4b1aa6353c10e82fb0ba2053406e89250f954ea606a93a7810202729d2c3a90756373291cc5c50b9648e29d1c11f062149c603b9270a743037c0688d36a4d70c44195815382a649aa9cfd39702b63f9413f539d82b6071a9cdc2fd05f635129ccd0790fc60cd29cbc5b302b603a40e353958b5e49f29c9cd95074e364a9c8c46b015d4e3e2e285c926f94e3610f82191b511f2e3e581e2a71700e401b8db0a713104c2078dfca177072485d53878322061c6a0538582ba492208dc11b0f0d4e0e06a80dd1a35492e3d2924a82371e9408d538182c216cc0e380ef01d209fa9bfc025023d4df623783d8a6f700d401c8d4ea6f3039414f82daa6df06449b75377803a017c0574119806a41e43d38115023213ec9af5375860e4d4a9a2ce1d0b3a38920b2c0510c96171c2e485af08320ff493e828104fe00fc11880f302ca4d1403d5373810a03229b8c39305654dbe0c98d04858b1ab4162536da6da378410b8dcaa6db088c10c8dbea6d70eac6f05369875635229b3d3651b3e36942cb8d9ca6cb4d9470985991c314d962ce859b1c454d8e6aa859d1aa51f0683c87c103814d863d7812aa6bf36640c18d7ea2771b3c89d50d3830603e4869535d9c2a1ab46ec535b833a0664195515d8a1a45729acc0ff02454d5e2e285c71442287c50e8a25075a0e8c340874f2547195c9515355883e22e29a9c5c50b964c429a8c025015d4d3e2e88d98a69b171418b923ca697050409553498ff21eba9a3c049008a35a29a2c15726871bc429353418182129299fcda1267b38542ce8e1ea62f1bcc98b533b8b8a172c11981f6a23319841e39118a67312cc1e38dfca66f366427d8d9e917317142e483d68feb1fd43c442c5850e0b1245ac8b9117a01ea459c8b3116a01ea99ac465083e0f52861c6f321854c2e01e930aa667071c03a815526631bcc2e385cb06560cb41c98210a65f36f46ae82ff1bdd4cb60338069038d4cae0ae8124a65317142e38a6b14d217fc533530f8b8a171c5108a1f0bfe2872986d30f142932b62e285c7195232c42ff8cac912f4c3444b53199a3e063c6ab48978dca225c98c81c7264f4c1c3965325833e0caa991cdef075a3782990c5c50b924c7e21083d6a63b36b42e88de4a63736846f683ad1bb14c6644b9112a62b2a342ff8a8ea61b4c340b08067038d49f6076927c82cb059403d823526294c5e09d832ca62b08c413e531381da136287fc6f30b8e172c03a816504220cb24d7c17902ea40924c8c6410c921bc42e3804d009601444d7852d0952264487f896aa62308c40fb4c778e9231d463b530f9b2a363c17f8d429ae7383c71185151ae54c3644b9274a61703fc984c08720494c1e2e285c7260b01dc03a8620912f01c407780e9112d4c0e03881c6a1ff163c87f5301884e1b3c07984dea5ff) (ReplayFast.packedGroup 6 0xa3a9fdc5c10d021e129fcc60f24b94bfe33992fea7ef3f8438793f58c7e1d1a9f7d3ef08e54fce0f381d488eb11d423c867525e54a9632b92a48207056c08f9249020615929f8c087015947d637a91f49eb302a404ac24f012933de6398cf69d0f3a1c7af84851eb14fbe33e80ad08f94fb60ce8562a703102c1d8848327014fae1fc930907f94fa603f93e8a60701d498153e9819a027a9f3c6750bb94f961378652a7c70bfc19a4017803e005c0af842500f54f8620d807aa427020c90953d9806603740a093d88f7b1ef40e053dfa0f220cc29d53dd88ce02ba9edc5970a754f660228778a72303b49c853c983060702928d3c902290a0e085925084f309e431f8282a69314240955257894e0f921e6c4fb0762495c9a483cca7af058c6a653d585e21bda9e9c18927754f4621183d6a79f10741fe53cd83e64bd40fb53cb88de02ba9e4d2830f454f1e07480aea78b03a405651b785ca46da9e0c3b5082e0f4a9ddc081013d429e0a090a702554eb603f93ab819a02ea9cfc41b07f14e6e04280e1015d4e0628b83e086330c6437b536b810e222a9b4c0ff1141498e0249262a6af005c00f807a802b005400e807a9fbb3f7408f43098202047a182c309060a1bda9a6c405090612e2925c79324954ce621280f109b13f767ee81009f87109c2d78fc2a62f3d9412491e6a62b0c140fb53098d3a17da940c14725010226044808b0ca54aae24480ba8bb3108c2ec5213890a02ea890c2870171045e01a81169fa328cc50e8361152d3ede1d885e707c538c607080ac9a9b00ec074807a9a9710942da84e099fb0ee41ec449d893612743294297852e0a8c3294bd181f20bfc08a40a184ca02825e7c0470812179c3c482018faa0802450c15f023d1f2e0398cfc8f6708e411885dc8617023c14b80c8860f03cc7db41718536084401380c882af020c05c411986164caa051c191030e38c2010c67b0b96171c379864b0042009408c817102ae03f40f18307014609fc361832c82cb064c0c38d088147055c33d8021004a04640b8864b03c60c1c0b280a283c709ec14080eb015d055e33d8021004a04640b886e50de6055c394831082e3192c2e285cb03c602bc03880eb03ee09ea0abc67b02ae008408c80250cf61b943b3864b0b8a171c057807300e203ac310817104f5055e8e881e28233008407a80a30cf61b943ad87670ed21d1c3d9811902ae1c9c3948c530f95225e28a8d748f97192c37986e505020c54237846b0f964c240dc85c50b8e4844943921326c51f2e1b586e50de60c542e281911aba4d8c6a28d4f0ba22f120abc105003e192c37986e50622078c055846b02ae09ec3e58725112e06441d48d4a912f249437986e506222f3c50d47cb924a1bcc37283110f964c3c9d546c39fa2217c19541578de61b94188934c823303d4012801f0de2192c37985c50b961b949c3810d02ae09fc13d846f275a314c08c81f7267601e403a872d262e152a0abd3870896192c879825d22421c9c3948157046a4ebc44b846b08ca03cc14081e300f64eb417b840311421b0c6a38d05008e086406a8b6c8d874ebc08a87a70f2e2f4406a86c297a3345c6278d1c912f44843948727270e1bcc2e285c70dca097444b82f7062a09c46a693af244e4d8c08a87a70f2e4ea468d859d1a39225e3948727270e1bcc325835103c60c8423780ab112e2f449879344a2434e1c37986e50622078c23780ab08d6225c9878a1b26ae37bc3928bce8f6719ec37287470042007c05187670c9643cc32486f30b8a172489092ab0e524c7c900815f061e07ac3d9846b084a09fc96f807a8f671bcc3729201061e19243d952ab8dca1cb48aec3392655448632486f30b8a171c3728727260e049418781eb0c42109c21187b388ee059613893a48043028c33d86e50ece1d1c0b2856d0f66008408f93072719008633d86e50e8e1d9c05181650ada1ecc8e8864b21e617140f18021015240926a6d287114336349b48d5c8f67192c87986410de61b9413d828101d611bc054902500ca018c02780611a9a0b6c08f83150f660e340c047b381d64e1c44b88b482cb17142e483d902c905c6629872c82cb028c33d86e50ece1da432590f30e8e1924378912127361b9499c88a1271a153432590f30de617142e382f706224e049b5872900a20594812807d02e245749b2936f250d05c69d785c50b8e4e1c943922726c603e408a87a30f6605c2450c64b21e61bcc37282811142457498a92ab02454c5637985c50dca0c549c3931524224ca49cf93bb277b0d5451953bb878e4ed61aa8a26a73f36c41808d4ea62b171498a53398c9643cc37985c50b8e1b943939307023e0c4499d81e304f624948ae908d270e109c5088a211436285499c8a1ca737078c8ae8566a71b048c08f830702be1cb29c0d36b27024e1c8e8930ea703192c87986410c921bcc2e285c70dca457413f936f03c64a1c188872926ca49fc26b806509524dee0469024a6d7192c87986f30dca38146ae819126d23634716915d03c60c443948e2509f6166453253698322051c12e80f9022a1e9c3cb93a926d609c46915315a61e284450a8a1d078e3812984d30f268a286a943d3151515489e6c2859d1b05487e5498a8b151a4c5490f515da6ee4c220f1c64b03c5448633d86e50ed215cc3a34f79a61e4d5c6f74d9789ce)) (q (ReplayFast.packedGroup 6 0x539e61491991709539601a80390a0951e61b98a348fe7466451945938b261fcc40b438b871651e2a71c3970fbd5136126944ca9c30ee42ec48458e42211435854df8d0a1ac27ddc5c11f755376080812283ab0bbc0ea54db8886158aa46c7692919534612a825100615236a46876329a20d6455254d9895e5012a6bc44320cd435e86b85d6a9371c0432d949b1f715356104925ea9a70f1c38085bf0862196c42d880b0c6a3ee4355844ea37b1c2c8de54d18ed230e2a67c39323a953361c99006a0eb06cc0d880bf20e94ad695a91e28dc713fc41286e2a99713bc37b468b8d161e12a3ac02f079e51d28cac6852329532635284430ca5531e0438180a98b0e4c19754c38786043c28254c182d25282a5fc0dd214d52f61418180a96f469ca318faea32b12bc357484990921aba85fc355217d425e0f894b70052078a7fdc6871fd620dc3ee86df20593eee38b888490873fac41b828b0d621b7e0fd91948c630ba47dd434b89ce1a1c12287350cb652847fd86d90dbe1cd441e8843110a425c318834a87a710841e954bb86b22a1aa52c4e7086615527fdc4311ff53eee1258fbaa1db18f48765447887252921dbc249076e19f412485c5230607c4a2343b78b8a19dc8c183b7296d52d601f803b04f10e5635183950eb1177685e94b50bb952e61ac835713e146de8c19199236e0ee4a5a44cd899a0f5aa5bd183233252d621183d2a9671a1c81651af8e2246ba7e2c66f1f8952c61c4834ea95f0e248b54ffb9ff65282a56c23505a952ae0f28280a91b1d8ca4654a9849a0b9c1a854a78866155a838c68520e1529625f84a4a94715842b186f50ca20d42588c36f16213e5e3888f96a91b40e4a4654978e020f1ca4b94a189ce528271fc191032638faa50c4310aa93c7e04480ae9ddf3c7c1d58eeea93f093482e549d83c6021c140549b90921ac2a4cc79110a9525e96185d6a92b10e483343b7876e194a9fad3f506a1524e34386b09f2f19d47ce8f970bb952460f480309f170e1c7c5546f871a51baa47cec9031a394276bc05d100a12e25baceeb1d52060c76b4ab396ea2acc594548d8ed22cac1b78aa4a91701441fa8030a91319142b3548781da4fc2a42c0732229520e32b85ff25a621248e34845908a21ca155c20f055552061d18eeaa8ff08dc16e4b75857e0adc5ba508980e64222a3ec04d009606d2a3dc0f305b90efe1df84f895670af45595043a0860842a3ccf8d0c8e1d62a3bc0750456047c1894f9783d23e5aa3ac5e125da07caa39c66f0d2e10e4886849f1c624bcc23b50678d4a419aa38c4390cde44347188478a27f43d4274858b227e228aa1cc08701614e8e816878510e515be2b79438a55b0d5c1ac89e29f470b9c95680ff1f46488c18852ad85ce4ab40fa807504624e8a8b3c24b22cd51be1298fe0a8db030425041d584a208240ea546b8cbe1bec2ea5469887a158a81ec6f505d640f42b353d98d0e4f62a33c5610ac613dca32c4490061518e27a84470abd3eee0f281d489a7134c7dd546186d60da44f150918d3e497410785fd2121517e2a0945d89de3e92a2dc24d1f1951667b5925d28af10741fc507d857a41f2428c67108862142a2ac4ef2145514e3308657188d512e013824b03c548de2e39236a3b31cf48ec51a98cea46a25e7c219179d490e2e29242a2f716148bd512580a24492a1bc7112895508e0379248a8431044a115401882a50829edc40727b545f637e917ca7b31964a0050a781f6429a9eac86b27a90f3620383cca79303ec9ec51218106448297dc14127914be697d92f8825f01a409752b78d1a4ada80bc701202d223e343888ea7630514a1b4bd182922f42909c0d32425028606b80a0a557034c9554fb7881e3eda8dbc5c5236d49560a29254a48b08549d8417181ca05c23c7c0cd2489170e2e1878e8767170c1d9543f81d650faa05c41d28153d6621f8f58a62b08c498a53398b6e4ce290bc215242d43fe0ac90fea75306149d4525f8672497a390c68b0e4148561179214a467034c9194e7581be39d2438c71310e121a609f88688bd31c4c2f4485f8452217a4fbc2d913ed38c60428e308617039418552f3882e4bca9b9c0e126e551461cb92fca3071c448c15149882e4522249c41909253f9e20b8fe69fb300fc7ec544f8d4a031c159544d87163e32a04c2eb2811512e0f8918308de4baaa24c35914c9511e936846104f9511630b9198a88716342a9544189ba1d52855c235215550fe117827105b950f611781f28233057408c53e787a64f9c1eb543b81da02caa1cc6790e8d046608c8308a86f145407d812aa86b01e403982daa86701140a2878aa34307cc8d081f4a86308642e881c903c150be38485dca85b122405e542b8d2e1b4ca14c63d0949509e2a0852aa84b1a9425154238b2e122425c5421844a05443c5541f823e0494012935703d602b29edc50d27b5507607593f0a8374aac7c184b8a833191c32884a8a82f03c40e3541581da11ac923401782be005c08f54138c6e191c13d541181e2444a183c237060d503e04980910ca5503607884e0a81717bc24b83faa7bb03b49ee540985d200c2a03c697087219bc329417d911a05f401851758e7a45d2a02c42f089d500e80d86b2a8030af435853ff8b92171c3788525245f10641fd42b1a46203ec91742a98562191c15453fd8d0e) (q (ReplayFast.packedGroup 6 0x8b4ada55ef8a5612842128163099601ea93bc0c7094542ee10a90ba8fa31eb43e89276abdb01fc05c55eb8dee0a0c2ad8180a5f7011c83c47bb8842010402580e52155055e06792fb0f76055aaf4c0eb05b9579e7dc83c7256957963bb87b702dd578e342901ca2ff094c8bf507f89d2162483f55e1a8d643648b655a986b20d5c4f9470f8e6e1c3a1e5c40f079551d633a9474a9730d6ca5c54c98e7653227e2c73b1f8948b6263922ca843034ca10542d81a650b2890c0d1224140ee2c0903a825f0184097553d8e7656a28d8c701236117b638985ecaa4719bca9e51b58e6e46d28e3c64b2a453ee63808fb88cc7198c8e353158b72466a0e7c1cf2629577e7e0807b00961282aeec0470ef11df6389877ca20f441c78844d9884a13628a1d14308ad576e41d8852abb319cca4855d7a87202c42248f7eabab031c7d955d38d0a12c435755d18d021abaae7c3c30bfa44a2838c65b20e157361ac835b1549572e1ac8355142957261ac83551445571e1da83d48dbb1b7485b55c589621acaae1c4b30cb61acaae0c6830d5d56fe11d827e9f8f1cec2e3869f1f8d3dd62c38f74a59b12b496651ad8d2e46b2a7cc58717390f8e3fb83e288a71abca7c8452ab7b1cd434782450c69512e0f2944a971b12cc5c655ad8e6e56b2addd1310ea956d635295b4ab731a948dc55b78b0242daadac0c705593e1e2c38f86ab670fdc29655b18b0e12c42cf4b4b8d1e2d2aad7c69f0bed09ce13582730ca52d2e3468b4a8dc716fc1e386e28e23163c51445dd8e221772ad6c6a5236956ae11e82b904d156a62e394caab4f0f0ca024121803e0482ad2c6590e8104860308120ab470fc41e04c818d061a3464055a1887a15b4aab86e70abd454e21786af22a6123a954c2492551567e21e856d1f7956760bd862f22c145062c5914110ad566e347959990ae137487a55978d0643d2a39d40f0301467e399874d114a467c45144c1898251caacacfd90659564e04393c6ab2310f42b68564aaaf19e4aab558f89de3e62ac6c4dd0aa12216442883d0a9d562e8338651055d562612a82b28d2310cc3485587818e06d27b4cf6911495616323827eab0719c413e558184120ca2abfc6f52482111c2b3557d879e0f02a32d46328ca157a345c5c10d1517b634485ecaaf73e2c1798210aaf322648b655778cae18d20b8c22902e12e7e5cf8b94a4830bbc9205575aac655ce518835b152155c63288447089243cc0184b9f979212bc5cf556f948a0f1c54545dda9221772a8ec4ef0e76149c0d3951d1efd1c3e387924eaadb1a8c3ac556b8ae611b2ab4c3832aa1559e8988750aabf557c58c837313d140d681a8cb4a17b19dc85e41ef83de07a41084fa987263ea2ab2c84119692d9ea9b8b17056e2d9aab1c37306b23092ab0c0e924e95506aa08b80aa7f54fc5e5836b1521557e1b8836f152155760bd91e4aab716348815559849a501aaabc56d0e8d467e442883b233d555634b84c10da5554e2c59154a2e3162c8b88856aaa31a3c807554f82ea0432aa6c3731461552e39d86991f8d5516aa28c2707062ce2aa4c1b5036202340645547a6e606baaa2c38106fe2daaaa1c22905a95346293852b0dda1bc427984f100a25342aa0c35506b2286aa9fc37306da286a95ec391257951c62609470a9a35344329553d898254ee21c8476aa7351445095537857e0af4557553586de0dac55f525181ee04fc928553387324bf2a98c30f02320c52a5ed40f2979390e0ca8e429f573eac8d9552f86b254b61ab89e8871f0e3c89a51b58cf600848da5493857a524a1edc42107b554ae41b884eaa531c3433985e0aa4f0af4a934839895a15fc41c8cb4aa4f1a1c3595491808200fc2f045dda9221772a92c57f2205405e2739016902f1db440b54c38b56517209dc13b09e6043285ec1f1217a530c8d74fcd9f9a3e2419681d10dda1bc4a03552385da0e2482e8177219e05cc81254f5a9ea5282a90c0890161133623c84cd08f5547e1c9926aaa3b40f4a8dc6490ded52360bd91a6902f52343b1881706e62a8a40bd48d06b6205aa8cc3932121545e2b494b6a07b0ba481e55158a5e5432a89c4e702d21552a88c69d0be93eeea0486f68e5f1bf439784e51f75543e2fe950ca9ef15049044817902e52343b194f6a94b054c94f4817a91a1d8c40b92c72949543638583390e593c8e7948f22aa1719d423b43cb8ba20f2aa84c6e70e59541e0c48e5aaa0b0e4c16b4817a91a1d8c40b94f6aa070f1ca024817a91a1d8ca52824d29f6205aa80c1131255205ea468763102e0dcc54454ff84a653eaa7ec6a5094953ee0bd905ca9f317f41e18f9c902f1d8c40b948d29ef0dcc51d54f582ce417240bd48d102e0dcc7c589f6a92b12fca4a54a586e20dcc4f9541b964217fc5924817a91a1bf432c87411126338444d88371fd61d8c2ca82bd0d0e4f6435994a5102e506aa52c6fd0cb21d044498ce12942205e0b394f48ee3034c25c8771102d506e20984e723661554a528633086e0a3c069941a8523011c0218290a9eb0db41b88373144a27cca548a3aa9e71ba439654f18cea50ba348c6910c6953be02780510bf52d8e328827c8fa707f43e987ae961f2c3c15b8b62a9db10c422a5481878e1412794d4811e5153ae32c8ceca9d3072c19651ed8396084277ec17b23d90e861d083ad1df9) (ReplayFast.packedGroup 6 0x19bc26895f9887a15a423950d9a1b23ee2afbc23b20b9550e67881bb153d45f6072829b2a8521eea2e8ff5083621ea8a5c3c7227a452c8be4b6f938a02445b750d9a1b244f2afac697093d455e6709156abe71a343478b30a45b110c91655f186e628faaf7d25d16b957461c191c2ab6f197c67651f98a6247e2ad9c3850ea5097e319825eab171944a7d449b8ca2126c1594691848a1a42a73c4e529cd52062739480aaa7163483054e78a6213faa68c4c729ad4ad61e392b5236151e62bd8f90a03f195c1e3901f2279437632b83c7086232d425990dca8831c54aa952ed8d061d4a94bc4e725d143162ff8720912b12c467688951f3d3d4e2ff8f528c47188c862501fa03e53628c4c5ff2ba145e6273865f25d1451e34e820d094a127c0629188a26304f4ad950c7a9ae16bc7c85053887a159a81fc4770af53fbea508fef22793e9e1f8852c98670f740fd85ec98631a342c6874c97e3162ca20885688af10cc5f8425f84be115a3fac4ad085e451a304c7f50c1130be65a92c3236130a624f8c2188360ff260cc2bd20e13036341929710dd2ffe07782dc8c47406ca934493892630843b4862297e31a3489f4be58d0644fa5c2c65b292528d622195d48cff12b42c18f9e8927124c606867f1eee28d46178b3d18661d6c3114b3d8b0a2b4e38a886e946b1d9c31149438376168233fcbff1096124c60685310c4628d40dd85a10b0a1d6c6194623a8f230c2249ca3509260dcc618449389261da461044938c4630c433f8493128630cc2c38ad30a5e2cf460c959f17ca10bc2568f87109e204c24783dd1fe92cf6569852f17fe19fc3118c31128630cc2c3952509ce40fc41e8841104222a4281906106fa04f494f8b85022628d2569cbff0cfe188c61889431866161c56984ef1832549442088a920c20df409e929f170a0dac51a4ad3a8ba30645ff867f0c4630c44a18c330b0e124c2199525107e204c09e852907ba123c2588767185d188e33f84930c4630cc2c38ad31132224c4108ce11eee41843a687f106fa1b6c36a8c19027a517494f8a350a5e2e147d38bfe95a72ffc676916d06e219646148ad3185e185ca7383791469188e3b0862292871d7431148078b02455233fcbf109265144619905306fa19fc610880717ca2ffc4a18c190b0244c43a949439286250433f84ef1f263e3c4d78a350af61c3c1b58b84900f2fc4a288c3320a619fc610880706fa250c4a08091167a04f42498bff28f230c4acf8c19146a139c2c081bb0ea63b0c45388a311523fac41d87810ece153c2a885a30b4230bc31984b70a6a0af415893fc9f9b160476cc7531122228a33fd053027a25044a18ed9097e10e43b4867f0d2e443424f80c507e249042a08fcd0a4d19fe33f8c2e9db32f943b690c6900f414c1be89431282024459e9451186604f424981b9033a068c7c78c1922f2414429383eb0dce1bb43788bff29a230840e281c3146a0c2403d958b17ca4f044038c2f0d2e131c252863d088a16cc97680af1db230a2403cbe50d52201aac5c3730ade30c2a68c4e30b021d4c45388a3115620dc41d87832b6e153c5f28625221a30bc15e9493075e17f41999508a2f3414c0ce8f8f183206e41be94511866124c2978541184216048bc8752a0a75144619813d1282250ca68900520a60fc437a82f105de00c429380c5036e06d40b38faf03723064ac585411841562e297958aa9a35144619813d1282250ca68822b0406401c37a82f10a4e14b429783f1006203140db81b502ce3ebc0dc8c190a823084ac5c5811f562ffaa68c9431282024409e886b0422009c01582ef2b163fd429595ef0a865342af7c13d0056009c0c081b0ab1704f4195894312820faca6881b501824422a68c13d0656058403d80e3036e060439d84ef28ba1c8c37b4091827a1a9406383931f5206d4a68958b04120814af7922120a2149c04883eb0dea0abc42c832aabdf058c03d841b2b6b1094250558b87264014829944f07e2095492054d1818e1a9407880ef2b1519fe61886590cfd431e61788078cb61da433fcc310cfe201c59e8c2f1862431c3a0889b106e524c2a0950ea18f30c437e8bfe900f0e4c4034f6d87d61282403cc31027a4a7c33fc36d1709188e3a48623102e2ffa311c397185e1d6c610867f17ca30c497e8bf10cb612c41ca8b3d146a188c43a95268c4720243bd94051eda0de48b683c30c4519fe97e8bf1184212c433f86591862567c51a8c19037615fc2d18807109919fe1ca8b3d18424bf45f884b10cfd201e41d952517fd19fe3ad8c312a4e21d43bd865919da2ffa311cad31852460c5c24493892630bc341868718660e5459e44938cfe124c59e868f240630ca249c39518661a345f886231832124ca6b4623abe6153431186c9804e00ac0c04623900e0e54619868d17e2031c33f894112860e4c09e81b52bde0fac24984a50ca2111415790c72441124e1ca8c330d1a2fc44a18941018e201c09e8393036a57bc1f595f3221a2f9433f84ab098e132c2498c2100f6188c0b182af0d925342403d5f3072a30cc3468bf1018e44345f2867f059a57c425584c71842188c10295b48c47059c1ca8c330d1a2fc4063862d0c4625044a1824904a2506456983f11f5e306451a85810136154c40394ecabe70e54619868d17e2031c7d455f1859a031c252942b0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc25586af0d6e1a0415f8b249997195c6658cf1164a12cc15f86b69997195c34092d30d5e12cc58d4ca998be4b4c5724c898ede3224633881706e22bea649c5c50b924f42644c76f18ce1dbc2e282050fc2205c65485fd0c9618e4abc881d253651aa633c817196521162e385c92bf91f862e385c5040a17f459486410c920ad411b908d2c6601cc213841d05ba128c01087cd8de217142e38fb10f9a33e467d8c891ece332c32c88448f9b1f3467f8c8d0df6578a3e6c6570d021ac443b887520061dec8b68c930e4233522a3c6810df64072102cb292a3e319c2a385c50dca1cb43b487cd264238b415f82050fc236ac6e785d1244a33aa3f0c2d70de60e4c80383290f9608a416e42059652319c372872d2a3e151c3b487cd2642192437985c50c721f8416b82051b1e36642e88ceb07260ca411482dd01e64b7c66f8d9c8fc32ca463387cd1c5a0afc3f08dee9c5b17142e3941a8fc319043258d932c721f826f7c6e50e5a4c84a8f8c670a8e1da43e685c521fe54046c98dab1b9e17445908def0a96095c1ab8c2c9bdf1bcc2e385cb00f24cc41088dcb83420ca23e6cc671c5a1f346d382051bc22acc320864b0fc30e4c15742058de60b5c07782dd0726081419447cd9bde547c6de821d18ce1bcc2e385cb029a4c8c1d182d71bf20a1442f832d1b9607240fe87cd0fc20cd417b8fb5265d38b66338e2d2c6e58e6379932583464c92b1bd3231b4d38b6b1882d699bf12cc62e4cad8afa337a2a3c6410c921bc437986eb0b8e1b942a34c678c82192437886f30dd6171c37280210a8f1cb4b1b876f0a8e16ac2da91250abe127c6338cad1c59319e40b8c66994317fca4d4c67993a319c2c48ca0aa3f1714a8f831724725894b175629865258a40d58df4ac6f1b94b1ac72d0a821dbab14c6f32a79547e01f90c30de617142e586e5062258a4117921503ea588c07e96331bea547c37985c70b960844a9e563381ca58c416d56238c961bcc31c85c70b96588ab18c6f3053e0a6c1945629ac5e58941139628ac5f4e949c9562d8de216e4292562b845e07d2b14c86b2c4f190432583932662067c15756258de658829aed35d1c554a8e6d392a31b2530de2ff8e2c9653274459491c7186d588e361923cac430ca40d0832cac3f36e42e88e00aaf719242e286390b92107c23cc47907b12ca61ab835b16520084680537b820a4dea7fec6410c963ff44355501956600843b78cad902e32b28ecc42509bd446ea8088e0a15b03bca56506f884a42b2391c659113d17b684190270bd9095eb0d82ed0712433c837813d20b23fe48ec82570dce1c8c294425782e605dcb0d911b071241bc1158257291655eab0ec0c128da03c40da54298c6e50a2b0dcf8b122558664708375125545861bb837b1169244e1c4945b12253c5e33b860f285d244e4898f17071204f400c911b20de08ac108806705da45842ba85791ff2469431f86512a9216c49054f17a2360e24837822b00ce0064108813d2c323c5c1c4813d0032446c837822b04221cac2f9852aac331da493a4913871204f400c911b20de08ac10880671226424caa4876d24e93c5e8e4954892270e248378067295a00ec01f961912263c5c1338e6492270adc15f8912ac3343a4b0bc8e906d622ba43cd2410ded204643c88110e41585630e861f00f5581625f84a0a91313bcb03546780ca01842a5507b8d2e0144025843920f54ade21792b6a12b10cc89f4cb98836109424f49d3a0ce582caea49cf8d2e4b524d9c69f041e58148da49b1a8c63ebca3345f58c2217d24ccc9990b0a162c66c49999986160465c4947847a42523eec7dd128e5224ac589d3133227344e792dc933305eca51856b136216144cb8999238926c64d889b32389274e4e989d125b9562eac59054ac0f0134028852c92e725cc4b88030a913251ca44817b0cce0d4c46cc37311b152261c48947928e52227b8c67d1ee1522661a8373146d4af60f292b2928f1da43ee8c37184616142c38c0f09de2fcc7c78179128a251c4d7873b0e0e1bdcb038ff48fbb0e5c3ee4ef98b2e3be23eed2bd291228dc3ee836b170d169e29785a6a9134af43a484ef25fa303c6008bf30b06205c61152bd82f64af437a9488a7c301449f056138cf61d1ab08d1fd04a61a7c10791d52c1f069415946db8db6155a1f1c3e300b958360b39598aa7b0ca40d3832ca94f13a4a5354fd887253f243dc87b2a7a3dfc224957e90e31d3c8138870ac1710641fe4fbb8e161cec32484491f75546e39d951b0acd582638987548bbb13d427b863d0bb9581e1f89240a2bf139c8af5577888a031425453a38b7e55da7e1c65d274511660768fc288a31164312845098675754619944eac0b17ec2fb83bb28ad580e11981f4ac03083ca2755ff888e0f027c2c4e90b161c547c254438866510a8fdc12326b247ea8d7d4a905ce46bc9c29132a997021c01847e98e76532a370c6e10db60e143f48f80ab9b06c404681b4aa63573451d8373187151de34e94ef041e0e4c06394d7299e0aa40988306a6831c2c01f803d0625130e261934098fb31d463e52b38e1654c22eec449087a17723eec70b0fb93d2611394768fbb480c32092b28e83166c7a446df8d0e19643a0889b1fd60ae43ee86df2039001e00381dea177011c85d5489a9121d62afec41d07f557ee31b849e89a3) (ReplayFast.packedGroup 6 0x9740c9809c9f2b01fc2e385c925564eac6fe847f091a48bc6fd4f8da24a37ea7b3c3ad1b3138b606780db1a6137be3668dee9bf31a0480e4da99b52013c320864b071a42bc6d4c6f31b5137d601e85cb0b92023407f80309bdf32a4a3f4de79bce0de41af8c389bcf2a941b08a3a9b7f36fc6cd4dcd9b9a10542098e129b9b48ac7124dcb8b8a172499a4dc182c23f926dfcd910bce369a207c40f082a37fa6d7c5d11b6e13ec6a24dad9a2e347427d8d049b532cac8f24d419b1a434c6ae4cff846a51ea67dd3371a852e6e3f08da6965705cc0bb90248d6f1adc6eb43358b8a171c213913a840b08143b3833495872c6c1b48bcc93af2b0c0c781851a8114f62e285cb2c550e8e93a9332866b14f43938b9b0a7a0ce45ec8c53074648445cd853d06722f644eb8b2b2616192c379835106692e6e29e836d06e60ce45124b2b99be2e6c66f853d0c72192c62982810a7a0ce49068b2a973709741b88b9a99f343c44804cf19a16364c1328d8e99bf192c7fc4ccb9a86331e0ca8d0a996709fc0fa47cd83320cc229ec7cd0a7a58ba62fc22d042131766bc8d7d04ca342229ec53d0fca1b94379830f1f6a24945128bcf86e62f62561d1011a851f3610287cd1586171c2e5822904220b2c3f283270a7a192c37986e5061e3e349068b9b96560d5c61c4ac38f9a1f943798dca8f9b08142e385cb2c4a2b0c3e6822d179d2b0e3798b9b0656055499681c700e601c45614b9b864e4c0c99847cd8c8218e42dd86d28a7b0814372853d0e5a4cec3668b9b0f992f3eb13821097371bcc372831102b658ba3e6c2050dca14f4396861f26621b9429e872d040a430c36685c50b96580c30e87cd26752b0e8619625064e3ff23e6c03f0de61b9418880fd173514f629e803f2186081432086390e4a1b4c3b687cd247114f610288ad158614f2456c6e50c131b2c396453d840a0e8c29e86cb0da24c8a29ec6cb1b4d0e8e10286e50bfa22b439683a30da214f43049393158700fc21290c30de603c40b1807b044e5882304c2050da24e9229ec53d0bfa22b4372872d040a0e8c3b694108a7b081437285fd115a0e8c368853d0e5a4c8498e87e1075a36ac2e88dce88cf119c1ea43a38a7a081437285fd115a1db439690c30c8218e436987e502b20e8c2908ac326421822561c5c50b9600fc11790b103e9182632086390bfa081436990c30d52192437985c70b961824114821105960b3cb18807b284a4d04495920b136e24044bb81dd12ba12b46da4609a63a17f49c487e50de60ca40d086088a43171c2e4852107f90e8e2fe88ad0dca1cb43208639040a1b4c3f281590a7a1db435485c70b9601b403c84030842106c1d1885f03422b0c304931c9587171c2e5885f0fca430c37985c50dca48e490a831101fa06aca9e8df48c1308949c587e1029a2b0c0238bcf1b6a36cc06e85e70c112f3e2e881c91bfa37ec06e8bce958736a42e88dc28747190431c85fd040a1b4c37985c50b8e172c1948211059607d498e8ac30ba20e8c6f84ac39b5e0e8e7f283a30fc114f6561853c9737409431c85c9254e029c7ca4b2986be2932561c5c506e62a62456c53d067222b41b6892a915b14f419c91c706b60db45c5453d840a17f44ea89d70eda14f43e68bd88fcb1bcc2e385cb0656217c91e47e1a69e363a3e6d50d06721b9437985c50b8e172c188830f0f9a08bc90a81f50596588c10880fd2c511f3632086390da65044b17453d93aa471c19ac35518710b0e06284a485831a043428c8c840b081419c82c10ed2205c659836d17610b0610283390ede008459485c50b8e0b046758cf1179a520c58d42c18f9a017c0338073040a1c9c19c876f00422ca432485c50c72171c2e483d705822164078918d058612cc5728c5f18ba520c5cd42c18b9217143e680730ede18e43728021040a019c3a383d700be1c9c3948c530c82192432585cb05820b5c07292df07260acc19181ad1f5e15ca160c02116520b0429e8e2d057e0cd46c980ed0b3a0b0a3e6c2050e4e1ca419e8c5306761dbc0108b2905ba0b040e3853d1c5a0afc19a8d93016616746ec846b1ba91ade6a484fb1b9d14f66f08da715660e941c98df8866b0afc6d582671a210b0671282c11bad0b0e70e8dd505830afc7164205840a32a43f085c70b8a4c1c59487250d6e2b0c2ca85af0b660b046eb8dcd1b2637540a8881701ba104429e8833058618841098233045a36ac6df803725f50b0e2d787690bfa1904324841d093e1f32160c5b30b5e0b049d285951b3a36546cf84110442054419a87e50fd6205c29e42c18b6616bc2ca82f72676205c16182c1074e36b46f58d951bd200dc0a784110a7a20cc83c8049008e22b46f38dc1045a3f02561c6e5040a17142e5876f0042580c379830f19521f849838b29274a2b0c0e38d9299131bc437986eb0dca06840ce912295872acc15f8f8b15b20d5456146b7840a1f8464480210b8e171437986b70c4208b419483931566376235bd0c30de6171c2e5806d00f24cc409b90250d6e06ac06192d68d6f01e4998813d040a107421385c719121da466580210d6e21dc80187250bfa190432484a326ce331c67887211909332e6549307038d32a62e285c7164b01cc03886208d6f17142fe8b290b922c949e886b6964b17142e38b2125a233e235bc6490c72171c32b8ccb1952)) (q (ReplayFast.packedGroup 6 0x1bcc372859b0b2e36646ff936904290ab60018d4f0de21bcc3728167042b546c10a422b81f6471c09542158c9218e494485750ae600940108477231a02b20fec14103bf054c6b341558f264e9a05ecdfd1c06000c6a784110a76471c00280fd1acd001670180031a9e00f432086490b8e172428491c70a1a359c6fd804d08020b0c8124003817a37940aa8dcf1ece0b540018d1701d20e8a001c0bd000a000c0c48d7f031e3664379935a834316cc6cc4155800a000c0aa8d17031e366470080ef0b660e8a0aac0bd1bca00ec07581df21fe370c027822903421f9411581551bfa01ec207927083bf001400181911b3106860d080bd1bca043c1888db105fe00140a480350fca10249cc41a1808e010c3054005817a37940878221043a373c1888db0800706846fe80bd1bca05240018d6701ee07f408a800501be1f946e7400581ee01146fe80bd1bca052401a85c70b921e8c3d387a920f2100c2028dfb26920ff2001c0bd1bca052400187e3000a4f8c6d840118b96172401d94ca800b06846fe822b006a085405e8de50292001469980430f0e1e4c00187a7009a043c320864b0b8a18e42e585c9007e0c446e7801105ee045407a800b01f200c46bf80871a2e027412e96031fb238143698dc3055a1ab41438a08802302f408783111b9e010c6f28149006a17142e58317267607e46e18e0504ba0b12002c0030f4e013405e8de5029200146d8803f26f635fc07c82fd0229001600187a70f56373c0d08dfd0456085402680bd1bca052401a82ff17a204546bf800500224dec3c3803b0f8a345c13281de8f5702f46f2810f062236c45e881a51afd08ae06980dd1a66067c6cc4003834237f43e4800301be034c1158dcf0c1734cc6e1833584520a6e14d886a800706846fe8215017a37940a480350dca41e40248dfb0006106c20e872c800700d40d08dfd042a02f46f2814920f2010c69980491bf6000c3cb881b0b8e17241fd852108fe37fc7018597097612e42258335013a4e6c68b4335808634cc0238dc304ba0afc8be8dce842b100c2088405216237fa0fec0bd05fa37920d0c1a11b3203c420783a2834302f41d48de4817b07f46e781a1017a03c43e641fd817a03cc0fe82150f9a366210ac215017a063c68b94151c0107f605e83351c0a043c37985c50b961b940fe8d17242a36c418a83010da24c3a0fec21503fa03540668d99033634ca0fec1fd0f26182c052844b017a03cc11a86d105ba380401085af0af5182e05e825d1f61085605e81fd0f2635fc10a8d1703121eac6e78df1066a182c7024df1a15e36640fe87931afe085468b81890f56373c07c80bd0f4a1904324811500aa052c09f93d3274e37fc6b3844b04ba109499c85210952031c856460b83fa1e4c6bf82151a2e06243d58dcf215e366405e864b0c1601540a5813f27a64e9c6ff8d670896097499c83230642513c85647ab81ae1eac9d3460ba15e366417b93531b6237c405e8d7f042a345c0c4910103fa1e4c01a864b0c72182c0668d33050245f49db460b843e4e9c12e81dd19fe1aa43054df1817a42bc6cc80f11afe085468b818903fa1e4c02c93a704ba1eac6e782351be142be6bf82151a2e02f40fe8793275209743d58dcf1f6308d40798df18da20b7210ac215017a03b43e6d275081f16c470042159afe03e40fe87a51b324d7c0a3811505ee4d4c1808db0817b08546e780bd03430eac6cc40bd881e08546e780bd1b8606840fe87c504561e4c37980e901c6345c69987ab00fe02740c487cd1afd068605e8dc3042a373c10b81fd0f8a08ac0239139006a06746bf81a10346359c699813f232244823d5c5c50b96097413292231b61085610a8d9901de103e0b081c705ab16cc700421585aa34cc2078d1700fe07f43e280bd1b8608ac02391391bfa1e4c01a81471f62063c6d893e9042a1e2c3df879d017612b40e0440f8b96171490a8db105aa02f46e181fd0f8a1e94320864b0602491412e92ef010e35fc07c818b022a051c09f8d991ace42b419082b285ab07f43e280bd1b8608ac3d2804b1be236c43d58d99028e0b5401d8085204a03d4180819102290b5601a80bd1b8607f43e2822b1be236c410a9139008e1eac6cc81470f161efc32486391a2e11dc0c782d5004238042bd859503810b566d8821501ca08d416a8285081d37c6025823503fa1e4c2e285cb007e4d4c0fa921505ee097468b819524964e9c09f8d7f26f6359a3d5c0bd276d08ae6fe85c50b96037c06980d91b9e34cc68b9215215e36c412e9244817b44e46fe822b10d602f406f80d31b9e0a6c69940bd817a0c8c6b3813f220200d483c87af277102f6115886b050a17142e5913b0f5e1e7c3d58dcf053634ccaf680bd1a2e11fc24292151bf636c4422821f1c091eae18f839d1be107f63d5913b03f93e3620186f30dd6171c3728dff080e4d0c7c651399bfa10449c4872b1bfd07f66e187cf22720c843938e05043247940fe81c918a636c28f2cdf10c821d641c18204a2731eac89c51c78a12171c2e485110a2e37fc6108dfaa2770c8c89cd3b91acd448e02382190f0d440602380451b860c8c6b350ff83f60cccb12440f808e36c49c581c9227110262e285c7080610247fe8e048813100c2078409216314846fd43118de61b941889238a15f02149774ffd846e1b343104fb18a7a) (q (ReplayFast.packedGroup 6 0x33c413e88fd13ae4dec6af8195027e17142e48b6d197f112c1ec49d79a16275c4f74c7783520cc2635d39b08de3682634c6e50a5e1cb214dc29b0dca4c84396429b9b4e4d546ce85c50b9608c49a9937503ea0bdc6a193211b3e052c6d0829b08de4e6a14dc03504ba104c32586391a1609fc06c81952496448c14d8d9097a308e47ed441f8b9617240258085006207f637886f3033e066c08641a18006171c0fe847f1fce22e420f81a08f9b49c445c47a188fe161c63b44679a32123469041fd83fa000c3e684670b8a4bcc6cd446780064d542e285c900064f4405a86410c92171431c85c708ce056c41984a31c22296452b85ff14b61e843694467816a19043248833094638445e880e90b8a171c3cd8a5914ae17fc2338a5a97a302d44198d51006a3844324864109462f4406980430b8a172463483d5084238240a584130b8a171c52c8a570bfe18049388595216531a668c803517a2104c3248641016a128c06980430b8a171c22593e92642296452b87951c1218040a5878a97a317149798e068f9b07f405a80030082190432485c50c72171c37283dd0f9a2f446499355094638749908a5914ae231c2ff8a5b0e5a1db4369927110b126362e285c713192f469aa8d9c931b1b3c84647cd87ba07f405a86410c9212ac25187cd00064c841ee85c50b922f449e8898c97a3367c1ee86f11abe14a428a8a50931b171c52c86e51b7e211e191872c8f9b19241ee8641016a12ac25181fd00061f3442393211c4e0f743788e1f0a4a143452848478b8a172423783d50b6649c23e6c1fd00060f743248641016a12ac25186f10b8a172445c83d92642293cabd844b0a4a29443e685310b6629523e6c78f1a391eae70f85151add1e8607784678eda071a0fec00303fa119c3cc938f1b411e666bb818d1a15119e0fe80b50006190432484670f564c846e58833094626343d088b902a61f342ca860b03421e623e6c07327391e8600180b50f5620cc3d0898d0c92372c32084a30f9a211a504c061038d1f360018dcb264228240c48d1d1a361f346904a098006372c9908d531ab635543e6c4850f99263641993210de21492423cd1903123542419c5c525e51e8600187ab1b96360c05a8d81090a1e823e6c50d0b2e1e623d0cd810c92000c6e586410946360c9908d850de21e842928d8b0a1a1e623d0c5971b15119e05a80030c8219242e3840f08ce12947f3446783fa119a3cdc0771171119e001840f08ce17142e4879b26424df46c387a1089601f23d0c7a11c0e38243e68f8328411e8670a92130f422014a108e1e8f9b034c918479b8b8a17249be8e2688cf103c2e3847f1fce0682207c5c50b92107c23341fd816a000c32086490b8e07f4207879b010e4f742528fe703421e6c00886f10b8e000c3208649016a021c9ee84a51fce14b411580410f9a171c0018fe72642182a3f1ce271c16145c6b747cd8c82192405a84a512c6355c7138e151ade21a43d7819d16561e7c3ac8df717da50b41c282048f37000c3cd87abaaf622e23d4c5b728211e8e6348c768f3702d400186410c92171c6e584a51fce1e6c0d0c1a11c321214707479b80064c842e38fe70de214940cc860b0f3216542e280030b9249c41eb47998b6631aa305cd730c1614342888d688c17382428b8d6c881f07f40018d431b42331c115c5c50b92021c237918b279500460268105002107f600181df81fe22e403b811e834312242468e0680fb172400185c507b100163cd809c8007380403e81a100fa000c2d78dfc8007000c6a7822b1afe4da40fe81df0006353c16a8e030c8212ac32484a51bfe03fc00286f10b8e17240938527080237ec9ed882d0f5204b2115c0031a9e054c701840f1bfe07f403e85951ace471c11587b10fd616bc6fe8591882214ea207c5ab00f907f600181fd1a9d1026378804d00a214a2201c04b23390bfe368927e858b11ac2bd42c381fa409210ac2f71f6902f6235943a81334dfc056407d9c02380c0018d4f00fa026405e9369058502f603e86f10de61b94a8d80bd0de61b94378951b1afe026403e8e030006353c04082c5084a057c2a5850905fe366410a87291bca05340018d4f02a615d46b3875b247e160410242ff82be505a162c09900fa380c0018d4f058737fc2cc8d99055b056ca0b40999c0601f41618dff058a000c6a786f10de61b9404c854d2a36505468b82d5055a34ca16ac04b1be90b16284850d03b637ea156ce030b8e172415693ff18d610042468dfa855b380c23f8f95108e16420edc5c70b92582a04cc2c31bfe01f470180031a9e1bc42e285cb02a615d41568d671f1a149c0108d17008a471c0a2853b131a29cc65f8aff1066026483c821303b607d46d842c380fa000c6a786f10de61b940af93692a360b0ca0b8d988587000c6a782ad1a2e057c212854b0a124da46bf821501aa429c0ef42ad88d615ca10ac185017b15cc2358d1680fb380c6fe8215055a366406e807d1afe02f46b391c7030e429a05ec00302a6353a03ec2ad1b3208546fe8e030006353c01e80ff26d237fc0a78005017a20b43cc87a9058601349bd90251a6601f495542c39bfe053c0968d66855b08546fe8e030006353c32086490de2171c2e4815b038e01cc07182ad1a6612946bf848907f606646fd852d1ace145c63542159bfa380c0018d4f0de2) (ReplayFast.packedGroup 6 0x1f602a805900f9087e02d80cf01421bc40ed84191a76087c29385a90da249f210fc0cf00b6028400081291a7e172c2e292151a5a174420c8d3b1a7a148469c85991a72000410f84fb02a6349210fc5c50b5e328a0efd0ab0fc9055e24c812a81430284008805b02931bcc19a8c768257171c2e4922e814302140508149035604aa0a4d3911add04ae042804b007640940dc8137036104a6213898c8143016c042804b007640942e585c5242a03d49c880a080fb01f409540a180b60cd402a8057019636e46e481c90142032414280a58fa604a2050c12700aa0164000847f09321f8c705812b076201f63d7880107c1016e06d80dd1c5a23f46ea808527223762001c6cb09bd00060019321000617142e493d10342000402d8c5300f9016e00181490b8a17249be805a813f17142e5936d242a439a02dc001014a086404f81a1000605246e580a102ae371c2ce805a82af027c00080a5043e0684109822303be015c191815683bf192c2e286390b9632cc6d541578b8e172c1088285066a314c6a28d0d1ac234b4af68f9b2771016e02d8057042617142e58d471a1e439c0c7935303ea0bdc12e8156814b027c000805b00ae084c0d080030292372c05085c50b964d146ae80a526a607d417b825d0322324c6918157a4961ef2052c0570142000c87387cd1b7a0a1410d83231bc235d419a93b91a7e1ebc0ab879f1b1a57b41158d22813f00040d080030292372c05085c50b924df49ba815d25e6439c924832300fa027c9a28d2303be1e2204fd37521ce0c8c02b821f081e34343cd8d611af216740c290a680fb389410f8db68003068400181491b96373405085c50b920004709807d26fa057468e92491b0a4f240a98d6c80fb00044198e0900fa028400181491b96384c06e8e250b8a17249d78d55006a498c3df83d908de027c68e407d8006171497981a10666324c23c80011a3a028400181491b96384c06e8dcd112e01f422588b9014a36149e48d171ada1e543c58153275d029600181491b9637340008c931a3a06841998479112e01f422580a11c2603742e285cb00ee01e492493af26c61e1c0c78793014a09740fa82671b6d000600080030292372c9b280a083831e1c3c98d168003000c2e285c9197e000c0a48dcb0142344c0a480031b9637340d08cc71066000444b80a1029e0ccc6998d4f08f207043c3805d0f26201468b84851aa24e146c044859b96359c9ba815d117231a4924807300f212f42428d791a521aa43568d7d05ba0cd416d825d1af60a143024d679aa6120c6ad41c1912e02840a7833308f2017440281c09a9f4e3c0014d338292000c6e58dcd034220cc44b80a1029e17142e4803500ba1e2c40287bf013e4df40e0c0031b96346c68c934d1a41027e050818f0381000644b80a1029e0ccc0018dcb008217142e488b907b2019403b846f270611e43c3805d0f26201425c8e071a36345c6348d83031e027c9f480011a6e14549bd8d6a9a2f06149dd4479806a00dc01984791a09225e44b8323268d045e0c181169a27032c08d9383010a4f2a663c0030b8a4bcc05080030292372c70e80dd268a053c6e68e110092324c691803303be1f02649c003271e052208bc0f9022d077e0508003031e06146ae81df1b1931a66a992491b0520ce41980028293000c9aa814893af17142e388ad0c411e6e9ba90e71b6614541918d6088f334349ba8d128293000c2e285c90c7205243248478881f089410f8de926ea36d20a4c0a10006103c0a480dd1c2905260a4879b1c551eae5308a6907be293a3cdc9d70b8a000c378879b25e602849d7840f0292373499e8e1f1aae382c01a80491926361c00885290f5631a2649c5c500061e6c9798e0b0092355c01a8e1f081e38544eb80a1275e4cf4649928524c6500410c8ded06463722634c5c50b8e29dc6348a74992735bc3d590a693af1e6c4eb80a098d7361c0c18d5698d318049ef49d78322355a3cdc79b13ae04925b6c1871b0d275e0a4950c85870134161479b8f36000a47ec0db01aa344244bc049008e37123eac14d1bd51f36109886b21cd046e06e811a8f8f1904324849f26e51e266c68e1d1aea52fc10ace25112e38420d0c6e50e59028600180a10342085407186f30f1216e493a93248f13038c32086490de2192c37985c70346067c0cd834d0a4e32f4305878924ea16ec24f8d871c2a382c6fb8e2709060d145f647898de60caa14dc335276d085605082150005068600181a1014234ec10ac5b30f99052664980028143068400185c50b9234ac9e880a081fb17142e38ffc81434d546d3829b1b1e087c01b804b0082367420981492642367c3c48d9318d2037c05087c72866357c07e9025010a33c41918d91042a485a050c2d51aee1e546d085c50b924df41ec8d0b0896020405047898b9236743c480d91a1617149be8da08f770e04249478985360cd40a48d91008e369c6ce84131b1e087c01b87bb0f121f546c88da7043e17149798dbf24511eee9908d9f028a4f0a0a4cda71b3a104c6a18c6b1a16036447e89d70292052c6ca87bb1b3d275e14d8d8f066a36440238da7043e00dc02085c50b921e1c3c989d71aee32fc9e949d7866a364402585cb0b9202349bd80311abe03d4aee48fd9b3a31ac68580d91a86369c209829b1b1e087c02580410c82192c31c92a30da6)))) (q (q (ReplayFast.packedGroup 6 0x1bd41c98330825b0144027804b0d4a50649b8411b845a10742f98620821b105cae340f59f2604f4a2e80c71fe5035e136916881973fb4adb40b78bfe4b02041c58d22f101f63858a0f0e0e01661b68a3880ab198485040538af6414c2ba401380a6016c0098d5f00fa032c00083c30c9218e402a8d6b01a6349c9cd8e3108e6071c0ad80b680ab014c02d80131abe01f402a846b23ee015e010857a80ab004c6b7405380b6004c6af807d00020f0c3248639043e35ac0698d27273616cc23940138026014c2dd80cb0746004a029c01300fa020c029803b083d014e009807d01ae015c02a80590196190432486f10b8e172493a85950b5a3e9425284010c16014c09640d780020f0c324863908e64e6c70a80d31a75015e3f28056816f0184379803b0de2008405485752a9e409202bc083002601f401d841f00ad020e009807d019600041e186490c724a2401280af272e11ca02bd3a11a62034c6ea40538f5e1ec440087eb0a7600047048e132702388a009c07d00b61bc437985c50b9604346bb80fb01ae016c0868d7701f603d402d8d7700fa00ec06585c50b96028469580d10106364c90a81291b1e014c009805103b610640ef934280a7172c05085c710be06b2009c00100b6366c1d88da700a6015c01c8d911b7e072400987730fee1f3c7db80b703fd043602d807d023604346ce411b80b6034c06f8d2b0292364a086d4151b4103d602d807d004a4e446d040d79b3a034c06f8d2b1b2602847189215021a097406b805b1b1e0cd46c8805505ee485c94187c281af4cac3f240a18076172c2e4840280fb028406b81ab02ae03d49a181db03c237446b280d71bae145400083b1019a34c402d8d930c821bc437986e503fa0b546be80fb034601f408d8dde83fb035c0668d3100b6364c00083c31a921adc5308189033635f20f0c7e501ea06ac06582350da233fc16d8021072a1dba0abc0a102ae036402d8d9d01ae4c546ea41578356032c88980a101ae033402d8d2b1b26055c02d8129066a36fc6d38d9b0096357c21280cb00020f0c37885c50b8e36942968517199226543f090ab045e0c440af906e8357028402d81ab03c216dc2d48da083c3036402d85b91b3906ae37885270142016c0d580f503fa08040f08d5f043f16c46b742019b3e16c470f41fd80020f0c32486390b5e11ea0f0c59501ae033402d805500b200042e285c70b7634ac6c98d9b02520cd41d885151b7e0f946288cc90ffa0f1c416853681eb028406b80cd01b2016c07a41ab8142035c06680d900b6076c07acd9d1a6e0a6c6ea40a180b6342c0508d1901ea06ac68d80d301be340c14d8d10835716dc9a181da81eb028468c805b1a161bc42e385c903c2149c07a841b07f606ac68180d1262a34420d5c05100b6342c2e585c903fa0314063803100d606aa0f0c6410c921bcc37585c70b921b940ed8401224a12948338079035721ac9db40f580b6342c0ad80cb038d028668386f107ba028468280f71a4214b407a851700020ec41ee805b1a16190437886f30dca01f42338d030346066c08dc7592a361e8410240f58a2e341407b80010762016c685807d0906346c2d88d1e8143341c0d580010762341c0508d1b01a6340c16a8d0901f63484241807c8143028468180d11a2234840948d231a060f7432086490de217142e3848d0a5a12a46368c6f0bfe1b4463840a180b6342c00083b107ba341c32086f10de61b9416a8d0901f601f4690852d2a36347c2d887a1040a068c3ac405b80b2000406a80cf00b602849c18d0302520cd46918d0f02ae34641d885e701ea341c08d8d0901f607841f284a7269507860ab8d190357145c690411b8002055c68c83b105aa3414690851724ae21a207ac0d50142016c9c181291a46033c68183351a1e055c68c85e70236012c9bd80f4823700042e285c7007e046c4dc40f58142035402d80cf1a060cd468793830252348c0ab8d190bce192c37985c71a120d44249834501e9046e2e88d0c81eb06ac68a40a180b60374050811b00960cd46e380f5040207840d5839f1be508062e585c5242a36d49858d53248a0974a0e41e181ba028402d80010b96171490a8db503c2174470e811b066a012c01d8085204a032c37886f3021a0cc411b803b0de2171c2e4829f0f8e4f3c7e0815f0a4d03d606e80a10b96016c2e292151b6a046c025803b010a409407a80550f861f243d38201250635aa100c03b043d078606e85cb00b6171490a80a11b6a046c19a8dc7009600ec042902501ea01540f087c30f921e9c1008d6b043f004416193871aa60c0408a420180aa4a0a0f0c1c900ae078412e92ee8143172c02d85c5242a033c00085c70dca04a40508d3f1a5a174410f82010456013c42f88471a7234d40dc80011a4e0f34692930b035908ae06780a10402087c69a800100b604a469f85cb0b8a485469685d100b2015c69785e70342181c43386d10f8a33fc12e94308403033c050821f1a6a000402d81291a7e172c2e292151a5a174401d80cb0b8e1094100822b1a5e179c4dd81de840310941918001019e028410f8d350762016c0948d3f0b96171490a8d2d0ba200ec02c80cb0b8e01340ac807b045234bc2f38c8704021fec1e5844b2626136c3b288031a7a08142c783e48403072402b82008647028410f86410c9212a2115c04f03bd) (ReplayFast.packedGroup 6 0x43c4100806900ce01ac036801521f6420c47c408388061c0410089a701060f2a23cc6830d61119e4cd825712910f961aa88ea807b01ac034806700da005414d81ab080600f40a483e5115e17fc0898ebc85370da414d42ab84a60e1c155429b80d2019c035806d06de22d20d5c467124606ac14d892906e223a2233c36908ce23d41b681491379119e0d5829b06da23fa20fc68320590a6e01f804105350ec62fe85ff076108ae01d803f0d5e1ac425982b50456256a207c06b00d2019c03680150402420c3a689c50d0643ec4e6401b80d601a4033806d002a080444d8893106e3ddc841840f00361a0c56992ed11e60df412490908037006ca2c90fb00d601a4033806d002a08044cb87150ea20df41c083cd1289103e10088f9132a43c456989c28807100c4c290e912360d847c589328807100c0a488f08807100c874891b0402103c4c090fb24ba260c2fe86830cc6207443b902c881f100c874891b00d601a4033806d002a080484188a710b6198c2ff87671305100e0d5897e880343a448b43e5829223ea14cc29906590f661bb836512290f361299600879725c487888ee876349744e241ff83fe11ea1a2c5bf21990cd60dd909b20fd0c8e1ad95c884030e5410042d5878e3c02161c4fb1e0903d632c80f4853f3a6ca838ed2840343a4100961902922402100c20111c10a6e3849180845719f413e4201a1d227541bc892a83ff10e426f412d818e5064a2740f58b06225205bc3df1fed006603f80cd000a57b200ac395025a01ec00c8987016e0064096807b002a03d44be858b12f507f606386a507260abc1548651041e274a07ac0c70726006ca6b8a3507fa497410781fd289d005605b80c7072604b403d801526ae04f47d481b5040203d40e340b7803204b403d80b724a604b403d801b072607fc09e809b1fea07841fd41ff816e0064096807b12be163c4bd40b7803204b403d8395130d00661c9812d00f6006c1ca8019027a07fc04d822b03c20fec7fa80b712ee26dc2bf89aa816f02dc4d0858712c908ae2a0809a843f1c0488c4201ac3606020ffc12d00f60064b0d8393002a4d5c0638fa903fe03d40c041ff803204b403d80c7072604f499681b483c34974107872b065d02de2c0858d12d1026e09e8527222a1bd4a674019825a01ec01d8041072a006405b809b03c2548c10081ff12ee26ac2c184d1136d07fe01d80412a4616142c7896509a225a20f0c95d0b0a162c2c7895712aa53444a8409b825a01ec00c80b70726006c1ca809b12ba162c2c7895512a228d41fe820f289e43a41248253122e23b41ae892c813704b403d8019013602dc00d839503c251641fc82010c4207fc10f822b0b1e25bc2ff8970845727442ff89c8843f087c4bb89c91356160c1ef89b70ad23d6a10fc701007601042c2858f12ca25a44b78971087a15a4344847b0cf219f44ba88ef2bc240741328e7283ff27042c7896c83c30e4c096807b0036031c21c89d3041e087a05bc39300360e544a980b7041e5164a2790e90492094c48e88f306ba24d205bc01b016e10e44e940b7933a00ec020820112c226242c3843d131e15a4a46847b126a19e433e899b06ca23ca04dc019025a01ec05b809b12a502de096807b00320e4c00d80b70b1e07fc92e820f28b21834a2780c703c107fe00d803f00821c242f0863d0cea274c4a840b7872a257404dc675016d00661c9812d00f6006c00a9357013607fc00c80c70886274c92e820f0c1a087ea2781e18552092416e401980820e5400c899d12c207842ed899683c306ac4cd86650d1a00fc02084af227a078444d401980360fe4a2c844b007a0e5400c897713920f7c10f84db13a212bc75890e92235087e02085da803306ac00c801b0082163c4b78975043e176c4b9421f8dfa072489e88990e5e0b7caae8381125d07fe1ca81ff040226ac4c4858f12c90806100858b0b1225da100c21f133907fe9fc801b13a618f405bc7092921026e1c9812d00f6006c1ca81ff07fa026c10080b70d4a031caea9419055e10b415a822b0b0a162c4d089a3134a43f43448ca1134d08ae25084ab1312264c4ca8581078e198438092c1131e17fc87e8996816f08041ca812d00f607fc04d80b71312087e2c6896084030e54096807b03fe026c398801b07fa28d405b89611326265421783c70cc2080487888f3043e1a2c42a8cab21d2247210fc23b048253ec49a4201932a264c4b0844b0082136c3108997095e3d4a05bc395025a01ec0ff809b00360ff4020858f09ca25bc4b683c70e0202dc4b886210bfe3d442869118816f163c2c2876d12d1026e00d83fd007601044ce89c9137e0f1c05b89ab146a25dc1ef8e69040233e404d88e0840325dc225804109b627442578f4e816f1c0433083c7086216242be8977136e031c25084c7095602dc4e841ff8726006c92e869f1ed6083ca2c849b018e513c83381fd8552092436782dc83c31c2441b92a10bbd077e38582e50fd1072632c904883571c34aec4149849219ec879412d872a012c028812d035625e47d98393029106ae0288395025a013c1c98667200a267c2c489ad02f623941ac894e82af013c02686f506610526027804b0ca21914159412d825a05241c9866702ae258c2c5896702f6231c1ac893082af163c2c6898b02f6234c1ac893682930144027804d0a5a)) (q (ReplayFast.packedGroup 6 0x23d600a951691e7005496e48f1802a522a477c0151f2d23b600a94b686a700541a948eb802a41d2269c01509a523a600a903c91cf0054a04417d802a05f2470c01523e9096600a8258860f005418348d9802a26ba468c015254d18be00a862e9197005491b48c7802a3e2245cc015244122ce00a911e915f00548194897802a442244ac01521a9216600a8858911b00547b74869802a412a433c015206d218e00a888c90bf00547e04031802a00c203dc01500f51fde34787f690a33994798844d1e59024600a8090908f0efc27c83bd093d20ce34687150b061d347b9867e905b1a8c34d8210902b005421290988c471994311479b8e161e6a402c73322bd200e6d78000900300dc85d47fd8cc2540a3fdc59518f9097e313825e8fef1c545f846918e661a423f1c6fd252d1f863858f488ecb195c3b247d3989e00023e7c6ed09a1121625784848f9b1cf48bf47c7884e275a370c68f0dc1130e21c84c28f8b1c04a40449b8d4a126a3e1c6612bcd1efe33092b4879b1984a4b4387870e0f323dec4f12b4504ee178813a8f631c2c8c247a18e1645d218ac70b06291b8e38086e28f370b9493547898e163e8a3b9c677212d1d96340907c8e5f18f4ab846ef8e66534a1d0c3a11e51145e32d94d8827f0ee49e840f784e25072007c13f01ee145c007936086ef0dec1bb8a2487c30dcc1f046df8e0e1d1a365ce5b1e12113478146078e4a44a2302cf2f1e0e0eb479f45f5996a4b0c7dc43f9a9d63fb459e403f802a01441fc904b007d0c4e38583128bc3205443e4537802a041c83441c1806607021f0c36d06e2276a007c79f100202ec00783e08a4304f42944515865e46fc1954507802a0c1c3678f648a03031c35290e48417005435283f70bf65754abb820b2096447c09c852c89b71c7c14142ff884a0bfa268c15f24c9129e3428837102612bc8a94485885e1a142474467802a1bbc84e906a881f083ca2789b2880716cc2b94401805200b40c0430f8e160c3a1ecc0150dea581cad18030876312cc2578bee8573141c36b8500845719ec035c27904fe07340fb40678cd6185ca17403f87f24fac1fe85ef094900ee195885f0659006e31b8862802b43a400d803f06da438c00a806700d608ac01d429b8ca211da00dc01b125651441158927002a240c01f89290cb2246414d89210962549c43a877b29d6246a14dc01b102e246a115c22b00361d84495422b807e006c1b6876113a900fe3ad803f003623841b78900807f006c882801b00ce005401f806b0ece0b6c8188355129901b634b84c725a9006e874801500ce01ac00d82db296a0a6cb0b406986d222d2020c65707061a3c83e90190e9d006e00d80410ece43aa020c36900361d9c47f867121e60104126894880831d9c00d835521d500ee16d94b48037005411586a900d20ec4036801b21d2240c00a837711cd006e87483d906ee08ac32c868307b20ae4034801b0762569444d88370d6612ac01d80410802247c21e84770c7e53ea200c91b07620054a20891312390f6611586a900d20ec4036836d11d10ec61d890e907b2430447543d980d2006c11586830cfa196401d803f008209e487682b508ee12aca0195a487970ad480e43b1a1d20f6200dc6f90dfa1bec00d897e80db0054033803b007e01ac33e824d05b609f2034c069070643a4036836d122d01b6874806d11461dec89e891b06f2232a036c069076208ac32c86830e6240443a786d50db21c54036897b132a10041e58988880353ec323824d0dbe23ca1e5d13d113610c47f7863502ce57da036d61b076101a68748015120601a4033806b00da0de445943b1802a0f2c1ad83b1070608ac499913d11263ddc44d88370dfa1964824901109261c5449a82bd27b241c42fe91c9125d0ec6496836108010aae38a82aa84570ec4201822b11e243a4034806700d601b48b04403a1d20d6c33890f3049a0db448a43e58d2617d21d8c22b13050aae2c2874c8457236411590e90556224c00a83b107970d6c48243b19eee005487b874f0d1e55a43a9871506b6250449a9093125e161c3b6893a8457005401d80410bb643a4155889319c23ddc115891112060ec448486972a46241c1e383770002239c3388fcb10a210b4486876d1ef6160448743b1802a4084489890a855701042ed836d2b6e248a115d0e9045655a4b0d8715123908aeb0d95690e2a0de4468420190de06ae7f695a482933a7475a859d1d6d020e09e832e807b229c41b95c0802b43a400a401b807e010433a85e0802b0a6c00a88e907ca0054035806701060b7414d801b11fe23a40d585cd00da0aac310803d11f1020e14d801b002a1d9c47f4015803606ac87880150292273200ac2010d0601ac034806700da005404188731eee1d3497687150702052423340838cae0804341806b00d2019c03680150492100c01d803f02920ec423c95c104560ad44da827d0cfa256c7dc84af10aa25d46708f77196a103c84189a90e2a2714973899a80370a6c0d5916d11263ddc1e584850492224c7bb889b106e197c201820100d2019c035806d002a006c84184a71386497483185fd010643647e38958894f0804035806900ce01b400a90830d064bb41be83812122586c249448583560a6c8b688931eee0f2c100806900ce01ac03682dd11f6005484192ed11f20e0415588ea8797) (q (ReplayFast.packedGroup 6 0x1fec66e495f88621a2489f495d8e160b9c9fa48f792be2b441c488f692b71a5c978495989664812495c1bb22f523de47b895f15a123de495895d164223dc58594ff15620e0c4b048f7925625b447b86d50dae27ac4ae8b210b0225648ab8b011096250c2988af6925723dc58f86fd15ed23de176895d1642256c4b4838304ae2ac458088f723fa5574451816712de2c2a47bc70712ba2c8447b825719be2c047cc902111c20e0c5768b0b1562175c4958b1c92d32c7c176896912b525c638a917092df20ec42b495b92b62c7c4b0caf713d625745908769162a06ec8bd896092db1da458a496992ba2c841c1825715622c04aae8f851615259e17981f492cb074c329496389de3efa4acc25712b1258612b8b0092bf0d644f54913888e244a4aec75b163e256e1b989ea866b1624258833492b30d645684957a5661c2c03a823106123f5a4aac2e506290bd617a8173069d254e9f8847692a33a540c98e36929f139c21883c7236230bc4a6885d0b2e2034227494d878e43e48d8494980ee461a4a2c23304720c4a334c669201925064e983930ca221a4104944e835706ac59e493b8b0a3ddc569434585c20d1249bc5850b0232ea2ebc20f0bad24d612593f2880f01149d88407225524ce2779130910b10c45f246298c5a18a444248478c7a19142318089278d1f4615f82b7168d1aee2e287090ded085e389871504ae29dc1c4945b042d1ad624d858122a118c624d85812ac9085e1b78b028173160424d87510ea621048e940a58cee50ba006c2e5061d002e10b87d10f3a02e4005800d0149175e34e85fb07e6031c1c982b304aa09444818031026e533a2aac22f061d126e2c088a90ea2160445487530d6a1a3438a858111524bb435d85d70b2a126c3a48a9b0aaa31c492e820f027a0e4c393832e8aab160435a85951152126c97687490d76175c54d868d0d1e1c541c386310aa91ad62ca85811152126c97687490d76175c54d868d0d1e1c5435a46bb915222742c091ce8baf160445490610d761d9c2c088a90936322c87d85d68d771aec423876711521604499861123ae57ba499c8470ece1604454910b0ea1211e3b385811152126c84989c716de1aee2c088a9238518c61aa86310d6b2d241fb8b5a8c63083c35a90630c622e8235acbb70c630e4c92f45558aaa2cfa2ebcb4b0ea515565f99063181d126e344960887b716fc18082f92932175a1a5c10d19fa0f6c292428d86960a34a7187630eb633ba1a5d451051a538c1a585890ec631fa1a5c3970ec6330412b813d253e124c1b08bc6851b0a34a71828d0afe15f4a288c6f04ae124c1ad875b19150c9e0f49042851b00fc2be8581199e095c2498359153d042e11391ec807f00fc2c0857f0b2a31d412b8bf706b2297a01fc49b0b0215f41a586b507ee1aec2ca828507ee315466984b30cb6549c43a880929da025c218844f07860af4343810b07e60fb434e94ef0e662c1c01f8847126500fe5838c5519a612cc32d952710ea2024a768097086220ec102859501820a3493f80ef094a1934328844512061dbc38386f709c615540b3905d036606bc6098327026e0d5401f863117750a362ca876f0cf609fc126828c9267138416d88511ba61dbc3bf87452b7d1ad624d8581040a0fdc2be810b07da1a747ea8933160e19f435a49338afa160435d4847840e18542fb46f9ab9a240a1a5c34b07ee2c1c35dc36f14f90d2e10283f706961a743388fcb18261d9c1ad8cd48d6b3f2c146c28d18250d2e1fb869d29de194430890e1041a21a41468c1302e64172146c35914f9042ea8886112a221a742fd81fb0bfa0fdc669810b0872130c254849f016a12ac146834b048a1cf4609434b895617f42ca86bb04760a32085c3f7193a165414283f70216544434e85fb045a47cca77834b0182125424f864d10d21c6c9ea4495884e13821a5cc5519a608b414284a9094219344348427026e4f5427086f901e258740d7837d0712059c1a58c1282171a748f995110b2a0fdca77854d021612a425088af077e10e42138137035e1844a06410b87ee1a7437695110bf607ec2fe80b5092a211c24f810b0ca210e482e8c55182609143088cd309660a3224ac0c1016a544434e85fb03f617f42ca83f70956125435d823b051a1844669428d857a1a1c14690150d691aee10286530d7619e433e8cd506e22c1a1fbc69d29de0fda24dc57f0b0215f449989350d3a53bc0fe8b5f07ef411c1fb813d041a55dc459852c83fb1a74a77925d1ed6083c83183f3072607f4063944f093612941248506926b15fc2c0859518ea25e45a68393027a3dac107869f23aa0fd448180c32b1124ce5b88ccf1396024464646178cd6185c369493188760f02497c0b1016600948e5492d8c4a153a48dc65d123524ae34490f4925312bc311491d806600e4218865b22862472493c33905ca07c419681530625248e38092a49243070c0e2807a8e431c848139020923f05dc018491d89ce5392476c67d0e7610f42b4921911d9246e01980372b55005600a8da8923300545954917802a322248ac0152c29244e00a8fba922300549f04879802a21e243dc01510f5243e00a89b0921b0054a3b490b802a451a484c0152bbd241e00a91ac920b00548e24903802a4902480c0151f5d23fe00a946491fb0054ace48fb802a55fa47cc0152a39) (ReplayFast.packedGroup 6 0x23da445c02703a2222a651c0ff030132869a89288993b491c0d74c6d98da3c4a649c6590cb6292a2d4c5a909ad0f8e25884b507c53236888854a98a352e44ee83711471272e6288ea505f63a824bac9cb12e92ad6907836f1569322e068800a991303444a94c87895e297263fc231229931f621284e097cb0af49fe429f97ca0a7a63bc61500f531d61f9890293af17cc19643a18dea0cb2042d451010906561d08eea819303240c881931c69032672881951d2502163b1808502a602140af92490f9602140af81c7023e009406449538286002a042c39718ea275c35487cb23b249e4a3380850eb218dc3228c7702b201ec210895298ef1d6439486a324f21f7c28a429b8c7e0a6a4ebc39713ad2f6e99089d4819303240d749d793622f6c35487cb23b231d43ac89b113ae4a3a63ac0850f961aa493c82dd0eb61ca48ec9113016615ec5958b1f155531be01784f8976f061c5db4c6d9d76063c7394bf186b20dcc1b78ad6971b2e347754ba186a21232590ce3f16412e36732818f1d51275631c864908e526d61f089f106d2288a2b8c2f305ea26d2230cf09032639b21d0c1931cc9051e02681791205021604283970ec61d6c35489d4810b0e5c5f8808508c21aa42b880ab0ec6476488992790eb61ca439280a90eb2191c32286a31ffe504c41683a1171a11bc0a34b8d971a10841eb802f28c62e8420043a1a4f21aa47ff80ab23b2444c1d080530dea0ca2634c18b1da51d5e4738fd688c32fc42b8876328ce1c74394872501521ce42e28677014a0f3c23081e7248600c43ab810696031d5c901457197e21aa439287630e521f2c93c8d4b1602057c88983970ec61d6c2bd92490d521d6484f86a31ffe15c262ad25b0949314618082fd1e292c065f887630e521d6c35487cb1a961c941cb92790f961aa43ac92fd0c8a1a8c7ff89b1160215c492386a923fe159c1d886f506aa3f5c57645718ae20e820a3c14703692fc63b18bf0989f3bac1d38ef497e31f2c354927924061a8c16d8b46905b072c41649d78842152c0ac81b087432ac41d089d71e812ac65588f0897cb443c74781851c752f6e04281b297a73f2ca5e42879d2e065472b40a381460a1c7218e88979b06440c98e38976f064c7264bb382ca36825d0cfe103ed2aae5568aaa971b02a405593ee96e318e4325828096df395c5b1c18d1d9d09d6117924d062e0ca2136c26d04ea194a5adc6390c9609fa5a6d3ef015d2d2e31e918e968f18dcac24b2b968e2cac74d4b498646124a5a3c193032238ea595c1951cb52c8674f81951cbd2c7e354896112d212c451e4b1d88360ffa58ac2ef0a6d0b0634182c084ef09dc9f24b0b8c7a2d8a581c395072e1452580cad322dd2bdea9586b295a70ea41cf8f3a93af3c8c3568ad2828f1f7c026875928a20ca448186450dea44444eb4117828e045a4f5d3cd249a27aa157c31b0dee192c1574aed8d522e7c2588b8c95a70e941d68f3c95a32e6c67888f690d7000413c8d111bc2099c6d542af855e21aa042c0e1010a0322558ceeb0d5a3c4a556c3a907563c82555cee7074e3bc2554c4a108820ff24e5c0db139525d64e580df12e927ae2e586f684c7098c47b410d821a0ed494949d787fe0f024c3c04b130d275697e876e93a708bc11a830c93a321a47d949cd8096038403d49cba46639d473e49c9857e0af455641ff83fe13824e3c2bd1551270e34f94ee92eb034473b4005800a4eb2064c395019119de33b87f98e123e720b1c5950e6e1cec0b189750aea368a1e4c5850afa2a22004c1472502045c3d380090ff20f224bac73b0e6e16544e5873b0e6e16542ba89c292e725d44b949c38b36385a0b1c9c713861cec39c864d0c8616544e685970f4627440b189c893a31cec39b85751c4127362ca873b0e6e272e2ba8e28939332e42a549c7827a1bb42938595262a271639c86430c761cdc3b787250da5270e2ca873b0e6e15d470b49c19aee36546a1864b1fae0d4417e818b141e12340108322937f18e43248476937b39640c68ed09377086c78d49b985fa0c0478c49b782b224424dad197006126ce27386b48147064c0514451812e1142246d20f141e0d5c4ed428783160634719400b850e002a007c48d001d26c63e59112935f160453849ad830257fc01849ab885e268a4d4c2bf1555269e00a87cc934b2b6c2988adc9347196c41b880b089e573c35749a18e0a47824cfc70b0b8e493a4cec5c50cee194a233c6f308cd1dfe34f91b48dbb1ccc25984310d6621d441d86dd0efd266e0e681f28947192432084a28007109c0014997888e112448149958a622cf42c28fac93271a9493b44c98e92262c2648b08931f29cc2c58a7e931b2d642c58b609317262c2c0858515f9262e589857d160d2626609857d183d2426a368908930f039403d4985ab9a06024c1ce711dba062475c4981809a013c19741b78cce06dc0d880e300f525fe42585a092fb17f495d451f8a3e0cb24bdc8a725d925e67d692ec92ef06540c98e9c8993162c57f44c58992131403d497592ea16042c28bb292eb2ef42c58bb492e72f345e1857d177525be380870517a525b62c5858d14a125464a88e55032a3a524a8c19112a125a625984ad14b525865478a45095e29523fdc7010ba9099e13385d111ed0ec61d891cd18450ec61d88be309622f6a3d1cc750f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28523fac63f1ff10d161bc92ff0fea0d1455c8c1f1312304c6168c050a62405c55b8bea95730d1497f92f915722b24385846d0e8e1d9c33c8adf18162fe460790dd17bd2b7e38a8adf0a623c341cf9567180d2b7e600888517b92b261a28d2f0dbe1d9c33c8b7695732ae4385846d0e8e1d9c33c8be095732dfc697836915990d1697f834515722b24385846d0e8e19e456f8357160d2b7e2be8adf0a620d5c47b901715c92b7e1ab8afa95930d1485f4ab986aa0d5c5e1846d16250d161a28ab78cf21b7a4d2cab920b50d161c092ff1a5e0d1455b8581093621044d28ac9196a0d5c5784ac986ae2b724d2c381093620ac412884105ee0d6488e83570e2a160447b89a515b641dc3808ab9a4a247e255bc381172e2bf438a85850ea222944108ab7225e0d5c5794ab786ae2b7a1a2c38125fe2ae42c0849b10820d145c88cb515e20d745d343458702126c42085810e2a13a488e8751114a2b241a28357156d2ae657e876706aa0d5c55c4c07958a0dbc5134b7796ee31445654b7797c22ddc218913f0d061a24346868f09262fcc2eb8b3e96ef2b141b48b7697c3306c6038be1159a1a0c59e84b3203219a25c8c35517212bf61ab8afc972f0d5c47b43458e6a0d12564cb9706ba23da560c6832b311fd697f8ac11592304cad08c050a6230b45f587f5078e2fdc7aa8cfd1f212b265608d2f2b512b066978ac115922b2c1b78a2c9593161456485311ec52b26564836f14552b0656095570e160d642464ac1a5fe1d9c1ac835713ca0d5c1aa83810e2a16143a888a510522ae49568d1d20b52ae65608ab91a5a2ada697c7072c2534b625989949a572c9424a4d1d824e324617283392b2a46f2628c36906ae2df2612c64d19e90de63b78379111a3144648954d184932466288c9099ab079c0334c5186f222346284c7386823472628cc7317e32fc46284ccd8e3e0c62483cccd120e16642cd8f5c999b3c3478885971e1132de65b8eec89ab1354267807a98e70de4639888d82f62232639c379199e243c12584bd2a6231cc2c3858506e6294202cc32300b2283a4c5c24b0061241e7b0859d1ec52226a79950d21b520c618e872c89fb13f41ce839b1dc513f677783a71dc912f639d907286f31dbc1bc955f207233321bcc4bd199a333c49b87a30e7a0f241bc837b12e6262ca54824d0ce205cca4e81e5120d12f66668cd5199e3354225873d1ec63c440a786a907560ea479c8f450da23d8406e8889082212f408c88191d7220c427e81910a762a4453f8f851525335639e87a32ab251c2667cf631e2216741d58f610da23ce2666cccd199e55d451c8c1d1872304438a893709d2455c42589430a62300a667d575199a34ac49bc937199e3352695d4bb1a5654c4274871506b252e4191838109361ad43b78841068e51144298a970c5a467c3808a6c999f15f46674d2b86b229ea666d575182f0d6c1b8836d0ede33346038c1f159a2dfc2c28715288a305c37d865f23560e7c1cd83391de933361ad876f2a620db41b892f91a562df45659445181645b44498f770172420c1c18ccd21f62cd2695c36d06e640ec37d8a0f18a251145194d298c225432648c35b06b22a4235ed2f9184d10a635e842898c319c482748fd871a23f2581ce31016250ec04584a49377441c9f88cbe892f125c94794bc80173a147998f1d00163b1a34dd203027a1a6c581496992d229220c1c1831d3a39740c48ed4895b31842568c90830b39bc75a81891db5060e0c18e91030a38f20c1c18f0306393a362c13d2989088611089ba88531b143294425885210943694d278c9223647bf4d25800200e40098d6f008a050c07d912c8097012c02884a0859f083401842cd859a0b3c03d42d185a20b4c03d46f98df20caa691c1bb147d220e39887131106420a05fc0bf23710eb61d68f449a431c9433795549a3b0cfc03d4c858726321268dcf770fe134661be8c85827a4a7a61fd157109525961c1837f147519363268c85096230fa14ac2950542194a326c4b31909125e31d864d08ed0f6624b896507b1345e2b3844911f532862bf8d96922f240c19541a38346245a486c90d24b90a36114902e807f0a3401f48eb8cb2574a423c0e9194120b632688468c3710ecabe42ff8b6a0bfa052c61b0149089e113882c8f7b11043de4537930214da229c65b08a5210e343884283830e4c47540d581aa070247cc70b11f1321664284af18b533266ac8cc91b45345624985ff1855344e15e8f308407080c1964d1184ae0602687d163278214b2686c0f109bd342632486410949341e3549537156616044e44d05827a06d2681cd031a0a297c2c08a529a0b15fc2c38a889a072a4c52a858d14fd339e94981d127d5333e49b8ce69617333c58595fa909321242ea4cf98992262c58d4cf19ec239c42268f5699af0e4c97b4cb7874e3bda4b6ccb712da294c2c78a70996f29f4544858914bd32b665b8cd7195a33aa677d011203211e2667cb0b04fa191c24f4c298b92171c3248641185133260c18d88935f3d0c1d48f0a931f0b24163807a8793263c54983c914f9263e4c783c9135d331e76e81871e2131a66348e9b030e3a3a634c19118d132fe76e8eb903063c4265dc1871b1107b60f68f08888b111404a4ab1971a31b43568ab103db3acc0c78e6c814b07b40524cb3a53a1aca655c6570cba) (ReplayFast.packedGroup 6 0x28c2045c0171362022c3e5927905b63e840a9876f0dc6028c1c9939b0365022e46c801713621dbc38e87cb24f20b6c16e867b2c2605e40bd873b0ab61574af58295052e06d40ac8c8d028d005e4d8818f011602bc3b38afd0ece15d421487a31a42005a214ccbf1c52389c26840178ece15d439492790f961e8c98d84cb002e271426843d3a1022632057c08b031e1f2c4d887290e4a1d9c05783d329b6158c21e84d9174d0f4e53980530af613d46908ac9273e29544c88604815f1ceca33871d0c0e13440c787cb1362263439489b1053e022c3b3818f0e76519c38e860709a21c944d880a3011615ec6908cf70cde063c4d8846b0da61a649b981b307122f52045c3d301160f244d88729053d022e4d887292c5e1dbc39b871d0e4a1ca41e9818f24f21f2c4d884d1011602bc5ba8cbf0f4610e435640af8ede028c231846f015e1bd47eb829f06d625ca057c0af053f2e4465b40afa2521cdc356870f1395022e2b98b75053e32fc057808b0d590f4e0c794670ede1c1c30384290dc61cec394872509a20f4a371c56d28d10f4e5498a730e2a299427287310f96519c2978a450fea13d41e9912915161b8c8e0890514360b8451847f58ace24145e98b4b0fe910a63b7818f1362519c3e592790e0e1cec30384d10852263614f8bd30ac510a638387450ada10a2303c6f117c510a639287290e76134405180b3015e2f4c78f8029004e159ca0983d30dea3f5c9e643ad86e633ca0c7c9b1031e10a43b38afd0aea4da43e587290c0e34843d18f39075a3c42303c5750c0d10a60c7817b08521f76518835b08e71d9c5484429831e1d9c46c818f26d249e43e5946713621f74554843d0cde1cec9b4898d28c6243c4dd824b19aa10a498f8472931b05e40ba817b0e76156c4c689769553063c4d887cb26d21f74690817b17f1263638e87250cde34849f8941508de18fc36985db04f61a4c4f581e516391f762bd8607a48e2caa0c7d36902ce063c5498a73151e1a0c0f68a3102f6566453f41ed86aa286c39491c0831f1dbc0c781ed13621f2c93c86068d9715cc92391068c0f1c1c39b93690e521c944bb924727e20084b0982830c0d07b60c7876f136207b2356c7a30d962c1a0f6cb070e0e4da493c87cb0e521c940f686790d5a1b7a365c2bd180e56b44c646ad8f4610e433c87372c5e0a0c30380c9126e301a303c737010e4fc42378181225240c43d881f718de27aa0f6d3690ae6491c63e8ab0831f063c3b7870726d21f2c4d889772aae491a0c7c76f0e0e1f2c4d887290e4a1f74a31955726d2491c63e83d3171a31b40f686070d5a33a46528c59078e1b2c735818f1d5d1f769b487cb136215b49238c7d1642032455586ad06b21f72488d279122126461f283df1519132e2bb8697053e4e6c5818aa90ce2132c6648f1e874b0e9427e48d9840a264446c4b1d963a26b2603ccf9057e2c1a4bbc9771cba064471e4c01898601ea488c7cb0a962444ada4bf9959233dc5eac36718122f5461346f9a8fa1be25f1c6f311b2546a5f0c2072611272e4b989eb13952b7e56f8c9497ab163c5f749978ace265ca8d4bd38e7618f4322843d1e3d2eee4c08916937f00041e189be9263260419589170dea24c25dbc23103e52ed603b806f09bd2b96a3d8cff046e1cb217eceb305fa3d02554caa915ca50aa5d3c63d0c8a1b4a554c697094a50ac3088aa885330a641954b978c22317a101c6f504052e461d583a91e49125607986cf092918fe31f86470da52dde5d78531177101fe368876e800b01fc0024ac995922a4a5b5c8e91fad2c1e4cc8cf4931b26345b54afd95222a4c5398a7f28822992578c08719452b9620e84a095bf044c5da4ac994e6163c52a4ac399021d3255cc1e50019254e0a2895288bb03b422e943a92a7054475f40cf819e3ba473c8ef31d82254c76f4ab7829a0504762496984da38c222ed16908b924de5a38bd2910f13a4219888692330e147c04365946e2a841b289ee8f4319dc0fb46ef963e25a21bbcaa506ee27ca326c71b0ded0d865ea8a2115420d8451b403d807a4bb22b2c0ed248d12b632684ac86f3083c1974345976214c45dd40d18e16493a067c0d101b6033c73f40d19dd2034473c414382863b0212fc34504be1b9437986390e8e192c1bc9574868b097c379864b068a0de648c8350868b097c37286390e8e1dbc1a28c17126e333a1a2c25f11b2420212fc379068a159455b8d2f0ece1b7c33c87a125fe337467a8ca719d6316c58d83c7158625740b394a1079a20fc405825f0ddd1e8655b87670dbe19e431f8d2f25fe2ae4564895d0f1200bc01584f90f412b2656f868320ba059c5644adf99b231646748ca5133247746174ac995be2b241b78a729593162c5644adf977a0dd453f4ac989d243d4451883b0aae10c41b48b94956f34bc36f87670cf22adc613835716352ade55c8357182a30245f186bd18462adc5fe4ab9962e2c2457f8af519f22b8455bc6830e2a40d22b2c88d0ac9214615f88508acb0d141bc92ff1a5e1b7c3b3863d0cf22adc2b284f719fa1fd4634892f023e2edc4a48f650d96065457082bf18b12ade55b837925fe0d1469786df0cf21fd4a1c8b2b02a6324255bc379068a34bc36f86790c7a1fd455b856518d213dc0914ab7a6b250e459547f5aa5a28c21a2c379068a1fd436f4989a8c2)) (q (ReplayFast.packedGroup 6 0x1ec0988321065a17cca8444cb8c2a2f82264c2bd0cb6210a240c24506fe2f921e9c69d108504b60fd83dd0259055e1c990c70dea13dc27a8157121a2502190c4430e761a74a7785c724763e440bc83d30b5e1c6c19042c1802e1db416044738b8256f2160c0170ec60b021efc1fb12690b06240953106e60b041ac8c3485830dcc239801705820d645fa83df212a30721efcbf509260f7c2c7894b21061c842f688a71a2a07ec409848517d2428c47a86f5126a2fc2239c47309030dcc1ac8c1088e754c400b83730e2a171c1ac894b17ea30d4601868d0b1e1d3445388a31076556c60e873b08e62fa485188f50dea2fc41b592bd171111ce41b865b095e129ca93869f16810dd61c088371fd6091415e95272b7a12049fe418383e23c5a0acc1d7061d02fe34f80be802f005ca28814714e6005c0c187610eb6295477e8a7f0b122a440ac8a8e8307005c3ad81472ae5056632c87e314c9051e00b875b2ac6005c1c8873905da337c8428fdd23a254fa082c39705ca497c94f83392406054c1138312815f19f413b8476802f051c3b38105015e2a4c5398715002e2a3c341818328de280c1ba83c914fe1d340ac88a713d220dca8794b286eb4b2c0824183815e041450d903906d227a2082c1050ece051a082c0af1462051c5398a93151e04141c08183079254bc53f84e90e2a4044451883b114e20dc7f58737004211b442b907f0a9e15cc52a86330c4a10c49488a03057a549ca4993fd04b3104c3b84183815e041451880af028e1c2c46b80172a5e555c2394147815e2a445498a730e2a051c1e48a7f22aa29920acd60d2951051e0a380af2ae504160578a1b06aa28c2057c0af099640e4082414782f60562089c3cf006102be0898767028e044c057856309960964aaf8017030645aca54837d02ce06a43a8910d114620ec1b98cc519b6529c6414259828e02bc089856309961e8c88684c922d606a4a544147815e158c38595570996158c0bd94a905ce557405780170226060c0a3837504b20dcc5b4437586e62c6212cc88103f60e2492f4147828e163c356414782f610f42b386f10e7a0dd412c814712d50dd6a038373190502be00b81130ac6060c26582e70d3251bc81c8375015e1af457f8c4d1efa2d6235ec0af09d21af40b3834f06fa1d44451883b216e0dbc57046bdab321a3c1b78aae8d5b33141b88afe899343441b884c88d3305eca5487672abd060e69481828cdf0f0c4d045638cde54d21bac36f0991051e0bd907b1209044e2658113259651bc0a3866f06ea0dbc57f4375a0b2059c1b785628227132c089903915be0e241769085024a44d457f8cc3057e2d6416b86ac8227132c0898bc920720dd458b46678872269a089c667099619bc089836f157d044e34c86830e2a1b2c2c584e906ea2bd43828113233e0b7c1c491fd210a0b5c5b386bd155d1b2e64f8b0902260afc1c482ed23fa421416b8b610d7b0494356c3831d4d1a6634181670d3256645de469982ce2b041b48b088cdf40e4265466789961dbc302c38919be4b942ebc15711c1158eacc8b0886a705ec33383528997558c3b383592ac6309c5fe8c0909ca1c5449c893d18461a0c26586bd182a1d3481a88a7114a22ac89f95991fd620dc41487830c661894216843317de0dbc0c38acf2b5a2ce4aa282bd2a4e524c14593fd075e104c10c80d3214a3b5a265c3592ac61c1c49f801706d60dbcaab8b81159e11ce010846d0cf61c1c39b83390e1e47443cd84f709ea156c0a992951fba0e4c23984cb035d1586236877f1386156448944a78cb6129a28dc3390f3513660a991d08997479c9b988d088e7110c010873705ca0ce4a86870f23a244cc27b81531fba0cb4030894912164c12214c5d712810f4e9849511041a0fcc48043ad8e124afa190c69d0dee31d424f426d99be4b920f6cc6b1b41060e38a871319810566a4f955e828f1a0c8ef410586de2c6a057c36f1611022e3f38918802f005c0428761151e1d6c1d64017936214bc00b808b015e2a4c53983c914fe04143e5927914ca5104548876715261c5454782db0d063e8487a8127209904160578a9314e6022c53f816714ca0414a208472820b2a4c5608a8e815f022c00b89b1015e1f2c93c81050ece1cdc16e82db00423e841248153028e4a443d18183197e4a3415082a30365051e2b98c68820b02bc3b3936924f21f2ca3380af0e0e1cdc045801713620b74010867b028e05640d381a5020a152c40a945b12221084a5e81810f46191404384770d95051e3e5801724f20b7416d8249015e00849b487070e6e022c4d896130ae64a443d18977251a0a8415181b4815f022c4d880af0aea051c66340af811626c42ba9369015e051e1b990d0815f3c440c88eb88117022c3b38147015e2994a33808b002e14bc0f694db247615ec27b84f508861cec392871d0da21afc36386071972256c24f8653011e339c01841ed94e62a4c38a8ac914aa408445288291fee0f744c84147815e022c0bd87dc815f1f2c0458017136202bc0f68767028d07b62b090810f9e0f4a0a3c57b00a61bc43e786bf028d063e0d98321035d051e21e873b1f8a051c8b480a2828f09b405140af81161d9c0bd95628117005c4d8852f01162a4c53987150f9649e453282db09ca02bc7d08127136e28d4564851b158502be0bd936903da) (q (ReplayFast.packedGroup 6 0x2c409792711a1a026a097d271260618640748d4d24ea04bc099872d0a4e14ac88a884509e217bc044928d13164f1204dc0b104ae02c493893030c321d7c04d827f00d609e412781cd05360f3c45c81390061026e04d926890af487480348438162055c3b785b30246028c421884d827a0e4caa3484382ae1dbc2d99045016114a65d284b117ad0a1e5e6828685f726e475182fb1d550fce39b825703020fcc27982830e5214a4095c5c702551fd60c58e928fcf0d645c046c596de061c0c98e4885330d1493893030c3204f4934885917fe0a643628249053a2c523bed0c90dee013c45986a18396222a337d32b024a480499394dc866b008419a412b80a2100439b83fb00e604ac04393f1004221e2095c40107f610647f38497025626fa256c24b116512a62568c2488d311a40c381911d1911a6767818b1d2d11961b5866e87b31d6c7c992fd1f1e06a43508443094a16bc0d39209095205e40ba94891a4e13bc39c94790e3a11a423283d912c5048e0928123240204ba3b8c24b118d1d7e1ac8ab48e0b0bcc36446bd8d7a2e7a26fc41909bd1a6e29591150a4e1074a844157816251441cb813d072a1a6caa4876302ad1a6e1cb87df28a204f40398071222a1ca434d4157872e1f7ca28813d26061a6c394948524e902c61b5815701623bf43ad866e866b093433d8b471696194a058c1570e0a1d741ac80b106d6055ca28838b06691c161b58157071619ba19acb8716fa2de419a8b7e8d7b16545768b9881af03ac06b928c8163055c0a3875f01610e8e5929305038d0d1631c864900020e8c1e1918c80d719f40354157868a055c1b58bce82af055c1b583450e09055e1b98715068a055c1b586bd0b2a25cc5e084e922ae212c5bb89428e0b0dcc5dc46bda5960dac1a2866f86b20dcc5c4434f870607221a2c345069d186602f8a08868b1d9c0dd866f06d61af42ca8973178618645d8834520da3eaa337c61906d619bc1b79039157519be35e859506d625cc38a866f177e13a48ab884b128614c45d6466f8d7a0dac30c87050cde41b4560466f83762cb41c1866e8e0b1af41b587050c311d5633c86668e0b0e3459e88a7106e1a0ca2d91fd02ce2b0455e82bf0cba570c3598b93096219e43338b9c8dc70afc32e86ac8d9712cc35646bd8c0a186234cc4b10b462134425883b1a35186630c836b06b22df230cc36b0c321af42ca89730d3118661b586190d7b0d645c540b78e2e02da30cc1bb2b421862356caf70b451a660dd871506b22dfc5bd84e90a62455c4bf466fa2f62ea230cc5850c3214c48bd85a10702212c49d8b868c332eb45c7858512b22cf230ac615187a12cc6384615896247ba301c2410e6a1a2a262c4b1132912f6384861907a1108638486190cee108439643fd8cae21221f9c4011302060409b891687db03147ac41e78496079c8d4434f802e0c863b480b083df523c0c381931c8906de3e88ae281630484a2880b082ff0e0caa88fe921bd04860ab8017016201b43b6870b07121cf419c8cdf020e0b9c8678f99036e0484063894106420ef44e84121871245ac0db925f024207bc7ec415786e6005c036817f02ae0e241768353069e3e2c0b3876d07d9055e036837302ae05fa1f6cb7319a2566c671415782ae0e24176834f02ce0d4c1b58ac117810b3e01783fc836f1a74a77856707120bb484284cb036e1314393860f0c2a24220dbd05f2a224c2416783ed040e05cc09b81b6859f544498483f3059d02c600b8763016111f6341902b2b3105fe1b58bd882af0dac5dc4121871252944aa40b180da005c058812106e6319c2a6873d18f652bc0bf8457097a2d7423e8c3102ae442a25ec68d07061d4c23ec8a31076556c64d417f86de2bba090c0b100da0dcca5792cb162102c6036801701620484633854d18f60dac5dc8ba309d2408421988a3107641b42ab412187c240e403640b188fa02c41f08b10816305eca46817f2946241405885b30242028a23ec24d06e611f41b58bc088fb05eca4694a3120a47ec2d99377014511d620092c880db01b41efc769002d0c861c994d48583170444141579ed651641de899e80db0b04a28837306b20b0400b8c3900da07f42498689180652545f48c110e2a055c60e858b206901b61b983591872005c1608b4100da12f41ac801705820dcc60883210926112c1c1868f0e2a252c23f82bd008255a461588a71fd620dc1ef8c1d0fee44fc3198625051e524ca9386030ee10f7e33a84bf214615a447a95f90dea11f465e91272c0a1df41ef8e30864312fc21c83831806139434787151296171c34e84c3288e449c05a83ed08ea30742c58755114e228c7f5883b0a9e18cc3b6828f057a30d2036cb411872304460184e50e2a2fa40368493064212f63b68c3486430e0c15e865b008255a46778c2b114a17f4410836f15ae466433b866f171101b66088c3916821a3c601838317d21a6460e84431296171c190922d00da03141f9856306de2b5c12584bc8643304461c8b410d1e300c1c18be90d32307438a8c350cb655a445388372a4e12ac19046998e2a162cadd461582360ca2183d1e7060d11f6937847d197a449a2f6c1b5036604dca6344758ad2469c47693f108e916269e784a08acf0fb430995108ac7240443143218d3a110c24f83ed07e64bc406080c529de225c48184cb112a) (ReplayFast.packedGroup 6 0x68c3ac4287801e49d20f6c0bd001e1bccab08fd7004d02f600780010de2151405e82871c3e00442938d571c4e36846b784fb0b32144464a40bd8656151400786f1017a00449b38527028d066e19c8026817b0b1401080bc801f066c2dc800f03364da40f685ab1765066e2b7800e82a305440a78d9482271bc437986e52a360322007c1ed0002171c2e483f1050e044c2a085b7184206240cd8d1f1aae389c70a8e0b033234ec06c800e822707b41f882870b7600041e186490c7211ec378855f0b2a1d8c1028e1f1a3e355c7138e1501b213ec0a5844d188216342c5811287e316cc0f6832a8643165409041ed80020f0c32483210a9207b408f80250c320fc407485b716990fc630c832103da4da41f885b517b50fc60a9939b035d07b619085410b2a186435e81ed07e200842f746bd8b720c82007c40b001e35ba30cc5ab064115c600f930a864315c437880110a4e165419045ef8ec604822b8c59500020f0c2b885b30b762754423939b1a76385470f8d871aae389c24480d32462102c27d814b219515c62a2856f8ec61da42ca86f102a6149c090421b808e01146b1405d8446086c6298dbc8087000401c805d0086384a02ec001007201743f5878d09f6356c6a993db1aa115169c38d770316350a0b2c1650f3114b65b88bf08313361c68f81891aad007e00f8061023d145665d8da289bf0b9ca5844b9a60607d2116c6f3266208b4196444583be15ca1f8c001078650e4a4389d486574dbc6654287a63236820a1c6e925ea073a09ac135030e0644745412f825e2adc0a18ef28457171c39d844323e1074e4de8193030e392a0d3c91f0ae106369cd8c9c82e304f412b945d0d920fb20abc0c5088904ce10890c882571a3c14740a18e6e008405040d79a120fea050c0eb014102c6a79832a8143035c78f40958be6317a013c0270ece025405840498142012472940a1830e064c7234049831a3b2a013c027016201247de84490c920284a3184ef0e76055c3b794890e0e21e2024c027016201240508157025618643b7874310f504ae024813309be48040514049814202c401384ef00920664095919b0a4d04ae0248199004e05ec09980a1016213bc0ab876f260649c4acf8d0f0a4e1c94894822b0ebd0126013817902ea04cc05080b109de1cec024812b2b3e1d143a1935929122f8ca2e82ff0e520a1c0b881a70a5a21e41f884b882e302c42778be3027a1be47fa832f036a074c1fa817083a713bc39d87e90a5a0fcc0e9849c8093009c0bc8133014202c4277873b0256567c3a1935929122f8c02481a70a5a21e41f884d709720a1a024c4df0e524d640248133804e02c409980e90a2a3dfc294c64917a5145609980270142055c28a959282670284013815702664e6c28ac56d0edd04ce01380b12912137c38e887b0162009ca4480a109be349c38e87e90a864e54392872909de34140d3852d0256567c3a295d7248e4f043fc807101d649340998aab09730dac35e412b8142055c3b740a1804e02c40508fe326b204ac25c44df804e517405844b99fc62cac0cc94f68257009c05880a11fc651542b295930255028601394c30161009e0ab80a10ede1c1c0139613093302c412b875e88e3275c39643f3806222cc7d343ed8a56014445c43a58dce149a050c0a10161081e02883ef040e248214cc0011aae36846c390d31c3d04ae2a085bc81cf039c0954203831a397201fd47d007d07ce7618eed1dee3b846448e7a8273165c77441358fea3b22099d41318a904be0a789528257126426f40c9825615ca024c951074a0322013c027009204ae3b485788093009c2b94043825601240218e8282571e2c76b88191d0e4d342448e828227104425c90b50b2102863b4809584ae119201fc03f027a5732013c0b104ae009a01fc6c9117204e40c04027804e1da4232402782ae009c058876f0e6e1d0c01f8095010e02841418d108143190401084c327e1025605881570ede048c01387370e8a1d0c01f80a112ee095c1b583592a8202545c540a184ae1b24200813d087218649819271033a0d14048829907ee24dc28a81f30e4e49d49f3918c80d715142a1807a8097183c3fc403f82ae1dbc3a187450e6e009c058813d04ae00fc043818109e60a0c095852c807f02c409e81570ede1d0c3a28737004e012c01f83932b9a0fca01fc15701621dbc09180270e6e1d143a1804b12ee095c0358021297a2d1c35392610bc60a1c1b587e70a5200fca7c406b85ae03245b38ab31a0e161c2c08c788097095c3648401027a4c0c938819d068a343414c94bd092e2d1c1eb81f3285e1c94393860f0d35009e058806b0226048c3a1856f0e8a1cdc21c813d027604bc237846b0f7a012c8d19067004e06bc0628e31014221e4018824b093a414409a87290a86080c4e64027827a0d1493380e924d2149c93a86f52a1243243be802718bd04be05882570146186404892690ebe18641f6827f168e092c2619113118d044e05881570ede16cc2d7804b022611c42a0813d1f4a414485481af0de2031424e87711c61044e05881230145026e3098c7680d702c4091806b014604f442681b0812b16045bf406b90861d0c2b787450136466c889926701c615bc058812304ae49c468693030c3202c43af813b04fe01ac5a580950496044c14d409b90861d0c2b787450e6e)))) (q (q (ReplayFast.packedGroup 6 0x4c00083c30c961bcc31c805b1fae4cec03f933f0f8e22b4213812900e24dac0ff407f801206843798fd7267624942fe800f0c9618e403f84ab115a04a40c4827b00020f0c2e285c7143a287c50a8a2113b61c0435b8dad19561a04132884880ff4d9c02dc0090342004c00786f31fae4cec4928a1a800f00240d0805b0252001c98d405b800e004c00780010786015a008c02100020f0c3248639207d001e004800701de0682003c00902a20684009800f00020f0c32586f30b8a18e42e38fd72676249400387c7115a04a40c482131a5609ec225807f13b6287450a88bb18ba0f1406a8dac800f0024b178009034237bc00481a10d9a0ad43798fd72676249432583510bfa0544009800f04ba00840758007017a2ebc1ad8b7a800f0cac000803900b64d8c913801101f204543d387a50f92001c10e8b82800f001c3c340eb8b8a171c5e28bc717562f245e587011bf1035e366876e80ff1bcc18980bd261901765b880010b8a099a02bc9d5267e0492021ca9706b628ca008cdb70b3a36d2004d15d00ae368439380570012004c00083c30c9218e436f801108f6010c08980d716b5010e39385c50dca2dc41d5886b0da22b92008c05700260024021801101da18e436f8727001e521c629934303b6192c37985c50c720c5413d823500fe1b4416d8e2b00ba0e3c4018fd081af03cc11a807f0da20b6ca9984d680bb2984994821480af035c02e87271b4e367c6a18009001e015a06bc72700ba010c004941500020f0c32585c50c7209fc0898ad080bb010c00494150dca01743688ae518a62dc202ec00900861c9ca0a864b0b8a18e413f8113075621aa02bc6d10fa5010e02187270012017402b8da080bb003c36880ea80af010c393805b001e000470f8d571b0e376420684fb00ba233408b40438012003c32586f30dca010c01083510ece1c9c57281130131010e00986f100a50026004933f001200041e189d50026003c0924009a6ce00240098043001e1bcc09289bf01ee507418a80212a7d010e009800f00020f0c53280bd07561ada004c0d70026003c021872700020f0c32485c50c72172c00492150a7a11dc02b40098c961bcc1a8832b00020f0c2e285c7062a1234010857b16923f442258b9b00b64d8c9a292270c02200c00440438c961bcc39383510026003c3ee8042824b00042e2956f14c9044e00083c30c72172c11891a081af003c32586f306a2314c04cc64b0de618e418a827b0919010e009800f000217142e38a65250e0fc405e40138026026408981a10f8e01d492481130342004c2d787630ed2026400786f30f8e25143248233025200041e1864b0c72035c13e847b0085044e089815d24920262089c013001e16bc3b6872701d7387c71587d31aad035e32486f10abe00442b29343097e027e4b68e268133004c04f8099034216bc3e382330459026604f801326ea192c37980990ed20d442964099a6ea0574325863901da049408f801f01320cfc01284d303c5027e2ca80130b5e0a62009c01303421db4983809f2492027c00987630eda1da40d086f31fae4cec06b8b711bde58ba06bc1a10de63f5c99d8925040a32a42fe800f0c9617142e38a1d143e288c510936b142a1c0434483ca813f004c04f81ed00020f0c324863908ee044c6d083a91bd9027e04f876d0dd61b94337409f8de6004c3b1820503421db43b4800f1fae4cec49286f31fae192c1a885c50b8e27047e88b4906c22854511839f0e020722009c7270026543499540138026314c3b480010786192431c8477001e1bcc18a8b71008700042e283e113122a5c1e38a4a8027314c1fd872702ca1bcc18a80110ec61db43b486f100020f0c00786490b8a18e42e38013046a03ac7ff92472bf2149c7c5906712da0d845a48c371fa1004e00880130656165432086f10c961bac31c85c70b921b949b5827b00e601c40709439055e112c04f821b01ae010a1fdc7270eda1da42ca8c530c961bcc1a8800f00020f0c2e285c7062a0d845a48fd10bfe2e6c1f8cd411c490abe18f82ae845b054c116415182a21f546cf432b8002102c2068e1282cb4ebc9df40bd80020f0c67d400f82ca02f400786f30b8a172c3949315004e0c3c1958b5b09710cae0b280bd001e499a0b2c0bd07e24da422c80bd001e0fec1f8936902ca057c0928543065600041e186f30c72172c394830f283e01c48d08021015615ea1fdc3f1065602f400786f10de61b949b4951b0e520fec22ccb6d1b410fee00083c30de618e42e592010aea49e41878021234107b637985c50b9607b21f8c027017a1bcc3948fd686571c9405e42c584660c3a133cd8f1a16099c6d3411d84660472143c6f30b8a172c01087672c064c1c08ec30f023908b600980010b8e172470f8d871b7237b46b7840d043a496407d87af1a4a495428493cf1c1507b618792152c5d06262358458817b066c0d080bd01df054c11640bd8de602f40c4935b031202f400780010786190432486f10c72171c2e486e5050e01cc02f80e301e203bc8c687271a121b4c1fd85250332051c303860b0ae6185470a418983da003c00083c30c921bc437986390dca546c16281a1004e25143e384770ae60622162c6f30dca1bc4a8d81ed017a003c00083c30c82192431c85c70b920a1c039805f01c603c48c68d090ae60fec4c185250f46) (ReplayFast.packedGroup 6 0x1b240e8849d035d00fe1be803f2089010e12b832080131d8c021857927824b6c02180b10af2062407593c107861db40048a4b14f628e4550871507024044453880b1fd6145c52e94d70942282c0abc0b5090100260d081751136224c4058f77034e03f4004838302ae1d340bf87151ed627fa0abc35b02ad05fe3a690830e2a29da004c0fd0ea6403c004871502fd069e22194d7093e1a7406a874f03470e0c1c089f683430d6c515417582ea33b20c4c8f30af105fe520851714a105d632c8665149105962c984ba8163010c2ca80b10af24f0496d8efd00d902c62ca80b10af105768cc81f10e4e0c32021c76d008505462208428829b0bcc0d3412985ca0cb201dc02b007503561ad8492819b0af41d740b1a8ba048202cc81714d9010e0218579019a0164a868a2106aa23cc51b40598af25174021950d019a1d8c07585790e7601642ad80b1025205ec0a640b180b2543439d817902ea05ec0a881b501ee02c40008bf127361a0c958871f06760cf4177831b120626b49e685df1fa209e400d82b5130e17dc1f48b490bfe526c06a41578e2228b20a8d50d02a2000466641518e5a0536191807c80b3543482c80588253000441840cd808602fea8680268087000406681530af21cec2ca94f702321c6c3b194dd024203ac47980bf0086053422180bd11d203141968863039646f2021c0fd008604a205fc00106fa0b940d895cd2bd5010e07e85fd114602fc3bd916d0086460c5f841198002046208bd01b232902f6221923b094a50a427a8647017903362bc945d0af223cc3b18595024203ac08b94d7019a0e0c8e880f8819b535c09091d10bfa03e4066868f0252229c41b8b8506c104a62fe900f0e9e1c5453b860f0251045e00085790ec6165409080eb11e61c9c38d873b02a20df41c181170ab605e4141864d05ca03e417789ad083a0ffc1078379034a04c4154898f17e1045e2bc85950ec60484075838306fa1c9c5b581b301f2030c393811711f613d42ac83290412158a0a8c00101fa15e447987270e3617f439d81570ab605e4141855d0c9a054418682e903ae26b420e83ff0c1e04a438a900f0086578405f41518bfa05444818393078210745f883ff0492083c1bc869f2c1d055e47987270bfa2dac0a8872716d623cc2fe81170dea13d41c9945906522d240fd887082a303f407c836106460af45078a390dfe40720a6c55b05ca19320a2c44302ae218a094ca4114c229ec86c8a74824b127c585869d02150476000958e822f000439d8d170c9904560008f9882271bf450a40fd8d061a3452d40bf817e292a07cc9f706aa27d207bd5cb145503be1ad8a2881d7205c53740bf94da02fc55040d5947a29043908a46819b292c1b68a10817f196c45388a3106e1dec357913d190d02f6115858881331a3c0bf40118726004203fc6cf060d01d616480be800b0334002405d8ebe1232007c687001d016e25b83e280af196c36e40518e060f6a010d19f0c5618a200ac145080d004e380894e80230924207400f86fe3fc2003c7011299000600380010e52430a003c00108120144026800f0c16234a000c007002600840088007000203c493a81a102520052010c0010b76001a008c0070022004e3d480008023015c00081a10f8e01d400380f1217100060088007262a0044009807f000e1c9400083c30c9618e42e59267260609fc8d080ea8027004400393150022001c2d687290c961bcc2e286390b96499c981827f03ea0c3c90080208023004400981a1000e003c6f68015073603f411b86cd1bee107493893792c5a128c3b1805a802b37b41d38dd88027001c00885b30342004c00385c50b8e1d9c1d14013800e16cc1a286e5000e16cc30385768023015c393800700020f0c4ea86390dbe003c2e285c700222164938876d002650d400a8e2b00864ca42ff83c7148d015e00385b300020f0c324863924ea463420186e50c0d0086003800f0c961bcc0d1834d0131004600083c313aa18e432086d3001e015a003c0ef218603dc07786f300ba0c3c003802102be08bc40a85c50b9648540088725001e492400083c32712192431c847b1b4238ac6f68e151a3e361c0a68225089a230c06a405d80423ed402e4011800e008407c80ef002203da02ec0f701de1f92008c15f0de617142e59201061e4854117853d102a0042010c0ef01ee0ad400786f30c720c44189892500421b4402e86df0179017607b80210da2001c17f80ef0622249437983130e4a003c235805d02261d6c7bc40bd8b8a171c50e8a1f14464c3c2a38a20804303bc07b8311124a1bcc189800f00020f0c01089d50002171450e8a15078e2842010c0ef01ee0c443798313001e00041e186490c9618e405e847702260084a0e8ba0822703e437286070ae902f607780f9000e1c9400781130ece02f2089c57b01f3001c03fc00f0a8216ac2da807e81ef58bc077c729000d03ae325863904f600041e185c51bb238ac6dc961f04c502f601086f30b8a172c7eb81f9124a28445108a1b261e12cc70e409fa4f20b7203fc7631852016e32486f10abe027a02bd35d002700042e28a6b152a0f1c524400994f2163c52d4007801e00041e1801300120684003805b017a1f1c03f8056817b1bcc03a811c80ff016c003800903420a1c00980010786192431c8571207d016e00380090342)) (q (ReplayFast.packedGroup 6 0x1ac46344598cfa03ac12784ac84e703fc139445786461136222846514711116232836d08830d6c50744278d0a10bc2578490884712c434286e2868f196c1a343cb89ce10c48a243478d0e0af4365423983f6003a105d5ad02f320dca9380f882c31d9c54780170eb62a4c10580f902f229fc1a38a3107962a341fb8d03047205821e5c3830e9e01044538a8b1fd60d540078a1b06ae07ec49389e882f31d6c5498017041603e41c187670e0e235c479959f045a28c41ab89e90cf604f417882ef10f63fd4a2e83e102f20f7447887250ff2487a105c0170eb62a4c46b820b151a1704389842314aa0f2ca37838d11fa44d450d8a7f05be30c4452880507b50f2e2118a550ece2a3c3ad8a9304162a343898689002e28c41c09011114e228c42d883b06ae27a433d824907b6556c1e58a7f1516567c52289611355108e00b88d70121082e1058767151d082e00b820b0efe27a41ab842284171d6c46b80170416109c6818a7f15262954346869f0c7a194436f8441106e129c522845f00962a2c32b9518888320fc45387f0884f1a7c00b88d711fa13bc518870706ae27a4b0991b50aba265a211c2571461107639b80d10ab611b2207c1fb013110368c1919908461c94962440b8f422eda0c4c189066110260239136880f1ed43d681412469100e01380f8859f107404a85f3059d0ffe0138aa2877700a41dd8b4c87f707b4a6343f1870224aa1e2c37d07890f8e06882e50a3d0f869e08d0f0a8614aa0edc6bb0e12177c97a94f303b631fa1edd44917fa299412b8146869308bc7eb434784ae005a0b0c16106b22a3a0b0c35915160e041ac92ed114620ec1a386d70e0205842a743478cae16fc6408a5507024bb4453873508661a4431a823b07024bb4451883b114e20dc532834709ce155c1a482c12a322a321e5c6570e2617fc67782a9a55e1fea11cc2390552009c53f42a994fe0d8c58481f1237908e61ac8a8f14aa0e0497688a31076556c53241618866318a071c69f041e17dc2fd83790472107442c816110be038c15443c582ce26ca1e0c2f7004d0e6e00485bc871f2904013839b15ba0e3ca578bde87370dbc520438f86b2290207cc9f701f20d6c50540f9868e280407c870b071e555c4fc438f874628341cd8a03068e280407c81df13fe1c544fb83810b0a1d44452882105ca464c1c789fd09ca44bc85e8a04871f27dc1ab89d8868f27dc1d18a0d07020e6c501849b105620942c09193078227ec4fe89b309ce0d541a389ff0e2a0e3a1a3c3a3141a27dc8c983f7140e0d1c16043c1874628341cd8a0313ee0e0424d88412a4a27f21d1c75b14160d6c4fb439b93ee0d6c967438f8afa26921b0c2e504490d3e013806d05ca43221a6c71521ea162c2748f68868b1a143c2433f849e262a195d2f109421a7461043298b560022190c10b06590c763418ed8863727245874319944e0d5450841b78fa2271c0db4315857a26a2004c7690b5e0022188c1df004d0c2612b8a2880030004222430780021472057c001015d0c1600092bc85ff000422e42d980023182164c001092d034600080d0855f00049584299800225a214ac00105290a5e0008f1e850f0004a90410d8002043213bc00104ed0a0e00094bc84e70004a3942678002255a132c0011059098e00084da84b3000429b4237800209ca119c001063908c600087ce83bf00040ef422f80021342116c0010fd1089600092b2843b0004a6e421b80021c3a10ac0012a95084e000940e840b000494841ff800253220fcc001280d0226000808883eb000414b41ed80020a0a0f1c0010611076e00083048393000418c41a780023f720c4c0010a4505d6000929482530004936410180020402083c001020d03f6000901281d70004329404380021bda01fc6592b8100260048569008600fc5438a6301d61d2440b40eb8ad22a24075835b145d03ae07588931eee04a416c949514a6408407e4129aad21c5407ec25714e103ae1b8916d13ce2a041b691af1431035612b896c807f1d8c0218009007e2a9453680d514720e040758a5d0b1a440c26e955281d72a94a4a8a0b048a11fc1c0844b0b2a1db455080eb0b1629ec8d18a9d0e9e229c7f58355001e288c0fd813d01df0ce409440eb857a1a3c2738753114e228c7f5883710764ff48d9854f0c4a524c12c952681ab29b455280d514ba115c0c440d58eda03542c5818881ab11fc55084e70896165407791a3153a1c4c8419157114e228c4398feb107646cc2a786330c4a03ac00084390e7a0352077c47f15421a0c225859514f61c5489f95972b32455c3198625114e21cc7f5949501d70b6415e95270706524c12c812a81ab4a443e689f10cea4b4c54b403f808600242b480eb02ea069ca20876d01aa03f40e4803f0b1a03ba01fc03f1db10356a2086fd03a2468ca4a80d506b628dc1a789f683a30d6c51641a78012010c07581750eda069ca208257039329e43918a50834f510437e825714f256944498f7705da0e24a4a908505b255a410b869d0996159c6004175834205d47c286ff0df628545338371235e278a075c04301d5062612b8a7a82eb095c53040438ec6010a058c46f0035010e19080090ad2010c05880270e1604f41728339284e11c434d40b18002469401394951f4a04f482882e50672543437684f3065a0fac3f08c5f1f9e) (q (ReplayFast.packedGroup 6 0x283427884f3147609141aa833f27462894a1b8a98806b049401a80490176289421c80fd0c8e3fe408d40fd81fa046e1aa8a3a81771cdc1028049141a1a1c21c86a90e160b948e8822f067246f40688a6f2a1a078c89981d70bfa04fc9828a990d3a1c0405784ab07f901263548737040a1da4024867b004e1c2c23682e523a215b40a9822f0a360ce48de80d12a1a0c140ba81e307120cb4899809523ce4c148288fc908ea09bc0e981ef057a107c2988b5e80931cdc5498017004e0fdc172833723a20c141088119219100d681c81250e0e1cdc10286a90cf600d4013846d05ca0ce48e891bd0ada44cc1a4817503c654348f393051f921a74137828300920e9c0f740358e0e1cdc10280f907060af408d95570e6e08143b4816108fe0dac07c8383093621042c082bd0e0e1a0c16780b9006a229c455852f106e1e0c3968333075e03dc2ce84e7125a1aca01cc3f7150500d615e83830d06126c2c080b910821e04412859f114e168425b84b51fd620dc0de80f709ce153c3198625086e0a2c147949301761e74204803500720ae2167c0f9057a0e0c2fe82cf0c1e0f0445388a3106e20ec23c862506d616042a784e701ed0f0605c874f15050b3e16780b906d7286418cc355145d0b3e15e88a7106e11e432b93bd1439046e3b48737040a03e438386830d5219ec23682e5067247442b6913306921cb40a981e3065a4c140fd811b1f92414411d83c905163fa49764125824a0ce481c80270631049609282cf0b2a13b409282cf0b2a1aa401380bd88861c1c39b846d05ca4704000841d06920c140f180630e5a252406280bc824b1c1c16785950d5219ec39b836b024a28421b5c70706d60934176961304da0d442ad80c8859f1aa433d87370a721c1c1e08b95024b11b417291c1001a00048db830502a604040f18573271a12b419684d100de252498291e70be20b3c14b812487830f040b045398a7215e40138a108af314dc2364539a0720dae1b593b489db15cc23680268497092ca5544eb8e02435c27f44d180d256b220fc2bd16a9091ea9293b30919090e32d84b32a4e21d441d82bd0d0e10c402b90b70aa6090c12384eb09da57920dfc65b0d0644fc2c084b30c62126c4bc9207007a2104406814f082a14e40df855329da05560aa882e866f0cdc0f5800c8723006488b422b8b2a2664672857d19a507a64f1817d86ae28aa020c56f0af22d1415e8391189608ac56d865d03d22f741c195f118921a0c3b483db09a2229c7f5883721be107c24681fb0bfa30ec9848c45008205f462144d187b60e446258579168a0e0c2b792ed0e9e2cf462284d1071d08ae1c88c4b0af22d141c195f1189215bc341822b25da403c3a78715188a0e3c3b484d0845707a45ee95f11892093433d8391189615e45a2856f057a1aa445388370b12310ca298041188a1da436f83db091a30ec11580c88b1307a45ee95f118921da40be83da8af33e2c0f48bdc8aef15041cd439187221d8c1ed43919a4615bc1ca8b45057a1a1c3ad8c4928a219641ad8c3b17ba12c41c883530ac615fc3564571804e0f22269c4ef09a615ec7de456f8ade1d9c623456fabe23122268c3db07ee161c61d41e986b228fa0bec2ed0b2a1cdc2b792ff01a246f40f4857320ca13d4268817c8adf009c51f4567886212cc4d14565827a533a2b1c56317f60d64531456394c640e41b78af28abb0e4c172813d23a9155e04880f88a9317f42a3d25d01f115161c082571455150e8b68a668a7b1a3cad945378b5e16cc2d5839a8a67019409440a5aada03e200ec01d014901ae00e806a88b3007422c40e3803a038a1cdc01d07350cfe00e833e82a300740a84009803a0022194c01d0651051600e8144829b00740a6452d803a2daa04dc01d01350fce00e83f28a4b00742b1407f803a01fa291c01d1119147e00e88fc8a3b0074639425f803a097a26ac01d09a90b3600e82cc85a300741684511803a263a283c01d0ead10a600e842888cf007423344fb803a4f5a270c01d0a0d137600e8bd089b7007448a44d3803a244a268c01d0bb9132e00e890e8123007404844b9803a240a256c01d0e5d129e00e88fe8947007447c449f803a23ba0e0c01d0381127600e88e682fb00740be4497803a35321eac01d0c5d0f2e00e88ca85bb007445940ef803a22ba03dc01d112d01a600e886880cb00744334063803a218a018c01d0061018600e807a80bf017c7a6859d1e95017e2cc8740809b14cc0de85a0803b00740268026809f1a0c6594023987e167a00fc66107950076030805f003a071c24b876911b9007624e804f092e23743b388db093a017c03180650ed2235c00e88c509c212cc1c4839311820b6c1aa8aab067222f200ec49711ba008c3b488d7003a12741be806100be018c032856d11aa233c00f89b323a2059c45a8355293e2302011c06100be018c03288b1003e4744034401d892e23743b388db0e0e017c00e802300c6019436f92ff2c2619e43b488b1015a0b7446283d509c22142027c39711c90136027804d01dd127624b88dd00c2017ca3e8769038d125e027804d06b623041c482ed0661121647585e1090912461d5848d8d0a571223dc6750ff111de15b89ee88e326140d84465857a03e209cc59b027111763a1856d09f2010a052c70b11ce010a035c43909862674052824f0496) (ReplayFast.packedGroup 6 0x87c218870300aa165c20886610b7e1ccc47180330f6e0d540b7403381b200cc40d87970976027424384830f0a0ecc11f87768253009c51240f789ce0f1c3e2814b09fd02c621881be814302c407b80a1025252a457c836f14d504a605880a1025203dca378b530706158c0b382570fee3262050c12901ee51bc38585630cda1dac3a3813302ce05cc2b9813706fa45ac17982570f1202843068383169e45045a8413781ee1c2c33687470ed604cc2b981290ac60e243b583db0e1602e4453886502ce1ad4271897102e651bc173873722d60bcc0a687890142186c2fe860d07ba02542f48189192d04ce26f80f682531d9c058875b196103de0588767004e29aa058c0b1289a1da4058867b0dbe00142b940b18eb602ae0558027131102ae2b180ab01621da41ed82e709be059c07b837d0a3503de39b86b509c61aea055c0ab11ee0dbc53340b195f60dbc53740ab8eb602ac2e680b10177136464840b195f60da45d840af804e29ba055c563015e173405885ff015622a43c088a70cae02ec7c580f7070627f207bc837062a123407c89e314d2293c11e83d2817717f42c080272a2a250a055c5810e6e4bb459e837d0156009c173826712ce0892058c5810cae02c443b8873103a3ddc43792ed167a1b542ea81d70176009c05540bb8e6e0b9c11240b18d064aec35895d3008219e418a82bf0cce2b9a057c76907b502ae2a28a60814305dc24f878881170e84293406b89621c4c2c38c0c809301240458b3e8093100c0248b370156077c59a404980d62d0420180a1167201245a18581166602ec18e406b8806028459c80491686160405d897b01562cd40508b3900922d0c2c08683080603e40dd869916621cdc17b8b33015e2cbc21c80bb240e126c25584b5096e1e048b28943092614d438980f716760dbc553846d03e2460c058806a81ef20dc432885b0cae1c0496985ff205220042ea40bb8156346459a40afa1ba159c59d40ab80922d0c0508b3901162cfc59e88a90f0203e40dd85850155022e0458767168102ae05585a08143022c3b48b4081170dcc07c40498092514459840498116012459b857f16665494670884b0ec22cfc25885a303760e8a024c04928a22cc40508b328093012403683a281431d8459f804901422cd2055c531166502863ad80f51681012602483d916610126024808b8ec62ce2024c04916661d8459f84b101f21d6c5a094eb113a1e0401384a30376169a024cb330ec22cfc3b187df0eb62ce42498b4109621964a75837111362a9c41b88eb231217f459d91990899010e274858b0581006e3b480058e0e40e400286a9089600d402480af2aae009c1be8d0325da228c41d812906d603dc881802a800b1aa42258035009202bcaab868328b6006c01381611a064bb4451883b025200140dc9207096200ae1aa8a12800b112c01a955728b61aa402480af0036009c68192ed114620ec09488a71fd6097401580f902ae17b40d98e811cce059c002944306d5006e354844b006a02bc013844b006a0124b09838301f2006c05580a908c611bc3bf802b24e24c0c0e384fb24ea04c4842872d12621bd429392728057584c00d84632aae112c01a8d0328b619ec39b802b0bda07d414f402bac26006c237846b01560924354844b006a02bc33d873706761c9c394807b08f610ac021827b028627ac205831703120ef4015845c8087584c00d846328b6555c33d873703ea17b200dc24928b61aa422580352c2602bc33d873704fe4bac0218dc10035010e0838275097a079c9fc85110a6604c4099401b849219ec13f844b0092555c39b801b026e04f41198475077e07d40c7401b80361c9c19e833b0cf61b7c38395570e6e1aa42258035015e19bc15a8dc1014209ac02184bd03ce11ec288898708be0f3c07586a70176022c01381a28117516c34189511a0603e497688a711463fac41d812910da07ec19882df0972022c0b38f58825328bc5149103145502ee39387072aae1cdc354844b006a02bc0e4831f09c617e48a482dd1eb2059c81c837d004e058435a836a8087028400d87290e4e1c1caab87370d52112c01a80af26220c5c0e7802f0056010c19884f9072650d493080bb0bee0f5c94740bb8d5250d488a401b8e4e0cf419d8707089600d433d86df29e2006a050c727067a0cec38386a9089600d433d86df08de50fc894801b8d52006caab867b0e6e40c492d941304f20a0c09480ab26e6071c0d7401baaae19ec6e0801b015202847ff82a305420a747c5833105e206040d6401b9b82555c33d87370502006c126824906160a0ca1a80bb07ae0ee40e481ac82671a9c150829d065d02ee9308fff21dd02be39b82e5015e474419c91bd02a608bc0d39133260a2222045c08b0a79012605d80350092009c17291d10a360ce48de815307260c8205dc03500921aa401380af8e6e1c2c172857923a2086c0a9822f0202078c08c8225060a54345da832d29c201942f880ae8093297c383876902c212c4537804914fa14c465095571511012633d86df009229bc52f876902c212c4342856d1512340c2199525194220fc2978813091e0f7429086f504ae28ec05d80fd86aa289205dc737066e146c19c8305072604ca024ca6f14be1da40b084b10d0a34bc2b68a891a061ccc2199525194220fc2978813091e0f747b5852104ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1f45198f9d285e0f840eb844b0f1e09a209fc12d07060e0409f80f8826704b409980f902860e0409f4143825a01ac2fe874f02a204cc07c812d0a120dc409b8357028504ce03585fd025a0e0c1ab813323920c220a8c76906e229748e48a9c825b04b407c815104ba02ec12b8bf082a3197415f8587091a4064ae8412d84ba095c1c9813d253e017205dc76902c101ae32e82bf08f221d441d88731eee02ec096814d10ee20741ab8257027a0e4c94f8a0f06da198c51c8a330ed24fe40b0806b09250536810847f0d061d24019825323fa53ec0b3896d14e21d3421986da825b02ec32e82bf08f221cc7bb887720060d5c12e814d027e04b45148a5104a653ecacb8a52825b0df434181fd02fe1d2c0a884930bd204b42f541518d061aa42809009045251ec05e414d8176197415f847910e63ddc1ab8cef0e9e1c5409f814b806629441c38a768287014409fc091061104de0b08a908177097432e82bf08f202bc4398f7701f20e0cab4888f03f61f64341823d051e574439886d91f86122c35482d706ae0da409980bb208e183c5098de32a1a0ce41f141338e9e04a612b8492815f21cc7bb80f92ad21c54057805114e502ee82380bb1425044692e87ba81b3267c92e8f6b0aca07f41de9456800f2a640038a8880ab015406c875b14f903660198a790ece0152019c03301b2285a07bc00514f1036e0fe80f881b30d5451640d585ea0532009c48d002621ca05ec7490e9a55a407c91fd29fe05cc4b686a5018e054425240af93ca0dc404ec76914f50206a578033806601560e88a7a806728b4019800514e500ce2bc835713c9001602888a30ef6229c02a80f9000a29ec32c803280ab01444538feb0d060154516838928b627941c190df03f6497c1b48a1680ab01541ad8a7a80ab014445388370d061d2415e83572b86279400d838e80a31d242ca805101f20204976874f0792161c53b92cb14a228b434e8245013a29ec02a8ffb13ca132401a409d81024bb43a4859507924b2c0e84081834601463418393013a02040bf886f00a207f492e8f6b041e1b5453d8a510bfa183c1ee925f0cb212c444f848514ea285c538838f07fa3f1c0ee89e481031d242ca8080813b4bb43a7858714ee07f452840558d061d242ca88a700aa03e40288a7702fe1d3c040c3c925960e045164055914e1aa43a485952ba20f242c392cb14a228b41aa8a1706ae0ce4ad080bd13c9014639b801103fa3dac4f29459077a267c1368a1706ba28b2002c05514ee20dc34187490b2a02bc2fe85ff14ea44a465e8051071e00144f28081013a421a057c83710ca1a0c3a48595257617a41c783dd000a279432e80810d5e027652884ab0872264a02ac83700aa49744be838e81031a0c258908680ab19e439b869f00aa10f42b680eb04a2132a02ac8130d061d242ca8a71079207f47b58a5107ba4b8a028c8370d06196c259908713ca0924a8c89e50cf620dc95d85fd0966196c409880b050a1a0c53b918914ea1c342b392f514e232f451a8a510b0e10bc213801908a500ce6768a60803f12cc32d8683109621cc449859f0b461acc357913d082a053c06d822323b500262d88008800f009c00380fd1475001e00f80070a9a1cf4013803300a209340fc80d480a300cc013854d003e001c2e684c101a900ce0138033154a197c057801f0b9a25bc0038055049a014202acaa50e7a139c0fc92e914bd0146013837700671d9c00fc12906da007c02880070ed200141ff401f804e2a92009c73308660d12003c0af000e004c0138a3a802704cc1e384e702521c0c009883f107a216c41091b106021412009c051049a53d40994007806604a400385d10026207c00f8c4b149a139c4d0401f8026207c0038129015e0c043e24013815e04a41a18de702520b8438185bf0e66139c3c88033000e2ca467094c1196a10c42e785fd0a9a004c3c285e5153e007c53e91c90ed2340a00fc54d0a12143c1e4801f0eda1aac55140138252001c5948ce1294215340b6816b05c21c0c2df873309ce1e44a608cb50476091407c80130a121c5c4b681fd153d004e02888e30cf63384a50816709ce10c401985d1025207642e7803703ae09743818a7d0026007c27f84131046202c8f1809701b209f49d382cb0f2a2a8c3ff87750bfe145c02a40138a5e075409e8fa901860fb2003c0070c66020467080131896544c52640138102001c319862702520b84028825d0e0602bc67085bf0e66139c1e38013079a46c43df8c2f29821e44275885d0a1e2034412844f01ee03640aa8590800f001c27380ae800f04a417087030b7e1ccc04080070f2102060948855165246c41af8a6e800f04a41af8a4d02520d7c01985bf0e6610c4330878514de0f1c00991b10f7e30bc003885d082a143c406844f01b21aac243816480a304a4013836913e500ce099803302521c0c2df8733086202bc273891d078e1f0c2fa8fb9043e215442e8ce1104a52843e289a101020444028850d0a1e0ecc3c882e105c6238caf24051815e04a4028803280ab0f9c2e140518e66139c3e1821f0e0610c402a80d9096610447dc885519c2528442e88250f8a03dc1e389a1010214ec41a882f0f26027432b826100a24fec38c4033815e00cc099c027149900ce0948fb910ba20943e281110f86215467094a101020f1c27389a10bea) (ReplayFast.packedGroup 6 0x1aa4225800901020134217868500a2196c1428c19068e21d443988091eee203ca02802b222e0f0c0458a992a52012c08595431e3a386c144868a81170f1c53740818e8a0202004c4d70b520022040c7690cf61cfc028844b0d52135c09b875b0102022c6818f6081171d6c33d863d0d523c247de825f0e522b4ca828aac8103112c35484d70c7a01340dc927123ee02047de855f0a46458c02a858319e102060268d0300d61a6421189f280d7279c0238a88809b013452e806b0eb6297a035c0510cb61a0c01588a7106e01ac0578a5880d7014432d8683009a297401588a7106e1abc2fe86b3056a549c07c880b008e278433d87072312295c7ce83c30cf611448dd404d80d6013452f407582f60f52035c051149e1bf4311805b872a0e8a028c4af00a2112c58f8817149d0146257804d089612bc52e8769163d013601c913d149d00e6449877b1eee0132019d441145500ae0238683009a20ec02880f9005600e41be838100d6031c03a803313ba016cacb82492b72400c51782b510ee07fca6b8655200101d60288f8b01f101ae02880f90056013441d8039029a0e041be8749145202f405d40398d061d3c8078715029a052a015c05101f200ac1b680390e9e0d6c7c58a0f0aba124a01cc02b06da014407c804706fa0e0412b809106122774507824903be02ac517858d00d500ae02880f900560e0412b8091011500ae02880f9005611fc09e80990726038c92e837903625734395817080571d3c02880f9005629748318a9c80570144341875301f21c1c64280750a9a047401c802b145101d63a487690122340a028c0470e920e0c028807501020d6c1aa809b013a2784509801b03be0324236409d8706014403a808106b60d5404d95d1008e554c2c38137013a517c50c409d83be15e44f3409b94ba288caa981df150d0206040805100ea0e0c04d8a288103095c028d5690e2a011c02889e514e602043b48a1706da29ea03ad5d107061d3c02380750b02095c1fb849313da2a341ad8355153a15e450f407584ae00e2026c0751f1601d405d874904ae4b2c1e4804d10ea03e4ab495270e2a196404e40bd84ae0d4c4b640bb85da1a0cae892ed0e9a03e41be9611042d01d6341886100b601d404583810ea6013443a80470e920264057865b0cb202ec2c3813728be554c4f38a4300362a1a05dc9e1147a006c52e40af8d5e549c2a440998e9e1a0c3a98a592aa6161c04c408b808e2774514809b06fa0e0c07c8249015601ac2c6808a81571a7c1078f6b0aca0acc1fa80c30971026e34187532aa6022e2c38a2f28be28c203ac86100b6022c1fb874f009a21d4023874913da024407c95270cb6196401a8a9c8073022c3a7807500721d3c49981df06aa287a03aca2f1266124a02dc0470d06015438a95972042403cab4837d070203e44ee8a29145e07f4124844318661eea026c7db0d0612ac026805b00aa1c54acb9021201e55a41c0812d01f1016e02d808b07ee01d2045c3830aad01d6035805b0956011c34187490e9e124c4f680751506024409e858101f22a3415e886d0a8215dca1381fb038a0fac03d808a80eb3e4c1ad8a9d003615ac09284b31519016e02d806b00ea1d3c52c955309620266541945f151901d61c0874b145230c425884af145e28c4a2a8a2680d74bb484187ba80b712ac02385e300b601acae892ed01f20df41c0811113ba184c03a813d00f60de2035c54d0e92340c09e85410aee509c7d281c5040e0fbc37a807b2191016e255868300b628bc529838109621d4c53f8489027a15dc2a084810a56070c0e2820701f2026cad7405b80b6574497680f906fa04f40f0945c80b7011c02d84b1095e1224a2f8a31148a27a42408fc701f1016e51481df0055013625580470d064b2c02690f50712095ca2d89e4809b1a0c12b8a710e2a02f2023c3710252011c53d83df02520014023c047015e016c1ab88bf0252005c32e82bf0e2a161402784b3167a228c05584b1017610e427488a90f0220ec4528829096e01ac20984ab04ba07a4591905b10a6154402683dd01f610dc4c9816f01f21ed4204809881570d5c513405b815e04a40238017167a22a43c088a31076229441488a71fd61f5c32e82bf0e2a1614027806b04ba1a0c354874901a603e41c1809912360a443b782190a9a02ac5918853009a179c21a805a81a711f4057c129008e005c59e88a71fd61f5c32e82bf0e2a161402784b3096212ac05780f901a60e3409994d702f6175c58f959114b904ce5438a430eaa294a069c0bb29ae0d5c51740bb86ae28a2057c129002e12cc258865d057e1a0c3548749070608f44a3878f06ae1dbc134870706d2075c05795572596289a057c73706c22862023c0bb025201ac12e86830b2a04cc09f80f9015e14dc84380470a461da454340478d060e0c38a9569114e3fac4a380d30fae246c45288290826026410c8047057e162c274836902860ebc852939882871f040a7814120ed04fe7c5813386ae1da451c40bb82521a0c3f787ed106e3ddc1ab9087095602ec38a9597204255a407c80bd025b28a4a6b8a2e81771fb47bb812914f6014405d4129825a01ac2fe812923920d5c184412982660d5c09441338266229c41b87d706ae01ac2ff813f0d06421c2558feb025a17f432e82bf0612024407c823d051e02d4a148257027a)) (q (ReplayFast.packedGroup 6 0x2065b2857d16bd019e0138034808b555c04e403f950a011c4f3403580ce288c01a803f1426286407e8a25142a1d9caad8a21108222a4015403f806a286407e8a25010204340268581016a285c38a84e922ae212c01f8a0f142a15d42b985310cf2168433380f90d1e0e0cacd913f093610dc415905b01f6101c0b7403f8182284421c80fd144a00d450c810d009a160405a8a1709d21c548ab884b08fe22dc50a85310b3e168425580dd018a0f74202899301f21a3c01f83850a7a126c453882b1fd6416c0a0804505620aec90d40c58a621c542c08b23069a209c31695da818300d450c80fd144a02d450b8431227e1a3c34480da816b04f41fb8a1f01fa289401a8a19021a01342c09083114e219405a81b9010222a43c085a10a5e14ac1ee85e90bfa0e942d184ab11561e0c2b9843920ce1cb408b80f9066628841c180cc816b0fdc50f80b504ae283a05ac0fd144a00d450c810d009a160484188a71fd61a24048812301f20e1401f8167035e04ec05a80c50182486c1f982b5056e00bc1ad82bd13b6288c5108671067e1cdc34b81f905b20a5c5a5410d8a6e0206040804d00ce1da451140678226019c51080fd144a00e4ad2408180ce28840868a2302221b54040411180ce03f4512810d144600d450c88071429043651080fd144a011c69789da810300d450c80fd144a16047c28201142e1c4c1fb8a1e80cf019c3b6804c80cf00d450c80fd144a16040339083143e02e407e80811449019e03387671445019e45180fd144a00d450c85811122285201ac0f5088603f4512806714461d9c510802b008e1a0c45389db106e56b43b480f9009a0af4ae1803480cf03d403394db02f6034a033c0f501fa28940888a23021a1db4033410d8222288c07e8a25144204342b48a1501322842086c1111442013450a8a2301fa28941fc810d142d044607a844301fa28942b6856b142201343b38a210056011c32d84b3114e082c4ed40f581ea288c0888a11003e1d9c510411181ea288c07e8a250ece2884023801b13b503d60888a17022e03d2088c0fd144a284c08e804d2042163c07a8111142904763b680f59442007c50880f5291a034a07aca21003e284421e8a13009a034c50a80f520aa285a07eca150e92205c02680fd142e1d843ad8a21144603d4a9c40fd8e9203f40268817142903f6a288a1301fa28642bf811d14421d6c51186590fc6285208ec6950eba288c82b844081fb514477e8a0f06b6288cacf875d1422007c51040678d2e013450a86fd022e285c2988f850e2a161450c915b0e76110c7cf84ab01fa28448a58a1d0cd6019c07540fd88861cec34b81f900ce287432f80fd2355019e0338617039a08dca1e41178ece0432088c8a30ef6229441086fd112256dc50c8a1d0e12176c06983c3023a539c50b40fd86fa0d4c07e40db81b6287a086ca2304ae110207ec381141d02062f186110102068a071ca4b003e2a82070c0f908ca11da04ec09d06c9036617280d881a71cfc22240c98dda1162061c73d066902f62c686988177105c08640af812210a2055c70b0e7605d4296409d813a0d9c1b18b26813b2b541bd8c34803b127400e830505b9026e1da83ba80ff38c419b93730e164e6c33e80e1063e01fc350800d0422040413783ca80ff4e6c1c993730872038414c86970519016e20d854a808b03ec02280dd0ef10166032950a80a301fc2708495040a4c02026c01704ae28c41ad8136809706ec1c09206807f14f4370958c803f016402d802b003e00640268051114e228c454880b10ca20ec3bd8781227a012c01f84ef0e76196c3fe9405152e0f0c04d92db03b60f742fe860f0bd22a7204dc52f0a8256c409b404baab62a1a01fc8a90f02228c3bd88a7106e204c00f8019009a10bc34280510cb61abc89e85fd14f6163c95b867f091e2a7409b83dd0a6e17e410684ca803f0064026805114da00ac4538837003e29842c7804b183203e200fc8a7106e00fc2fe88a30ef64104531873b119a232422584ef003e161c1ed854125c24f040ed8542803f14242178685114e3ddc409801f091e0f6c1ee92e0813300e489e405b8032014402d804c80970134217868500a2229c4518813106e1dec247803f227a0f742fe804a80b7196c5528a6f203e44f402d83711532226c2fe89f31016569c33b405b8cb6045c89e40598896006402c85370af5016639c8019009a014422586a900b629b402c84d7026e02642978729045e021441c82fd150e134c5114099826e1aa41ca890701f249a468940598032016402dc763009a014422586a909ae016c53280990ac615fc7b040999dfa068202dc6fd1252016a02cc74900b1022e02389e28103497450f401980321c1c04087468097453c3d540198ed21cfc026842f0d0a014432d8137009614bc04580990b3e213c4058813106e115488b86690031022e025873f026e1d6c39b804d0b0e340c11792cb0e5228ec8e080fc80971d6c39f8137009a012c2c185871a06517453e404b8e7e04dc3ad8081009a10bc34280510cb6026402580470056229c405881307221152025c73f026e196c025880b101a213c43e84910b45012e32d94050096022c54c404b8cb650141e1842f08aa03e439f81370d0a112c894804b0bfa2a7cae9881110e629f440791170032180c51d851f0ae502663ad873f026e) (q (ReplayFast.packedGroup 6 0x1c943b380790e0e00142b980b701864a2c818846f279902de0aa80a78eb6006a03cc737004e0b940914063800a55aa025c76900b100063b480010eb61d9c0318067004e012c374867b000a1d1c03c857280c70bb4025c75b00020014013804b00c6006c3b38a8480c7000401380630ece04fa031c00100ce1da4013804d0ece018c03c4075870201d203cc35500eb006c51b4063800a45dc05083c50089012e3b480050ae634ba022c24d06a100760028769009a2a1435a8aa2800311b400287690e6e0004022801d087615ca022c46d000a1da421f85728083423431081eb282500661748304800311b438587690e6e034419c82e500020cdc28d91d10726432406482310e5a0c142f8821080131da41d8876906b204b2002c005004e077c9658009000a011402080dd00c6029c0dd801917da2b2c2c3842280331a0c1ab8ae90b0e12c40254009800a009c20e8005004e086c002802708da15b40538767001219ec06e87370dea13dc27a855902460cfc0758079029a03a413f4005808a010406e8063000a037403180450ece029c3b4959f09ae2c7c00c801f0b0e1c1c1168075144e0e0405b835501e902de7a589790a5e128a022c0b706b2011205bc045004e01043b380b7181e05eca54836f160902de188804580821d9c022958b14f101160228767146d0116020876701ba018c1c080b70b0e1a3483088a71152204c3c08a7909de567c02292cd07ba45cc7c340b78ece029c52d40458ece2922020c76701ba018c3a487690e6e161438a8041028a18140a7804513de28dc810835d114a288419c82e5105229ac29880b720b62a6c09380d9065a103c07c404582c2053c302876700821c1c02241618c0a0514020876701ba018c81088a90f0206ec7ba8be707e215ba0a7c063028a053c013902111521e04236856d0c0a01043b380dd03760d647ba8be6829f0514020876701ba018c0a78a2108da29ac2b688331491053e3b380410c0a05520a2c0410ece029c0a292cb17e5051606e80630ece029c0208a5b07e23192020c7072aae010400c814500c603742c2871510de22a43c08767014e1da40dd92cb0762168a020c06301ba1d9c05384b1008226540a74041814e018c06e85850e2a21bc454878102c212c40dd85a50a6201020b0c01f03763dd20a2d5a100c603742c28767014e0584262814482c3018cad080dd0b0a1d9c0538161028900663b380a7003228f20b0cd2d07e228f20a2c6830082053c259804a81bb1da406e40638ed2018c06ec0dd009904fe00d8aa280c7018c3ad80a72b42293400f87671545027e3e5809e80c71d6c0dd80270e16029c3b495570ece135c254806302c204fc0a28e5702f62d8a0b0c02703761da4053870b2aae1d9c26b84a900c60d649658f0b17ee2fac6028583182610341a582d51859018e013870b2aae1da402c81450cf6512c0a6806301d3009c38595570ed203a4423959324ea14b20a6c769260649c43b380270e16555c93485112336370498b856102b61dcc31094f31fad018e33d827f1696093c20e8062828b0dbc1ac8ad8807b17fc01e40fd8e0e1cdc10e40af94f2053453e40a781fa019c39b80d109ee13d405780a701570ce4172870b0e6e46f426c834919220cb433983ad064d029e0b080fd00ce1cdc068855b09ea0ce42b684430cf6512c0a284d901561494053818c82c303f403394db088605840cc93ed253d0586a2880fd00ce3e4437a8f9302af1da439b812304bd03f607e82f7004e1d9c965815586aa28da07ec44301fa56b4a7f920e81fb514417b802701f24b2c08d8687057a1da402680470056229c41b95c306aa03f20a8c70b0ed21d1c3b3867909ad033638394750cf21cdc06680eb0f661c9c4cd900a829f29ac00f8040829b011c4f2414b87020e0c024414386de0da401a4137807e2a22045c08b14d50426526804713bd041e7f1810904590336066810704b2095401840a9806210f42b4867d01521332084c6f505de0424253413386660ea427e412f89fa0e7c77740b58056229c525801f192602441fb80f908e62a7203fc4d724c2116c0fa40538462014a005c07f004e13640da83890e6e241c01381af270a06d43b386450e8a02d4005829523ce069a05ac6450d3a419c17283212379002e0da875b0ece009c00582a50d4e17c4a86400b835e4e140979423001602d457895a1248d002e4ba800b0b2e2aaa03fc079004e06a40d2929e80f3009c39b813300f204dc0a981b1054e0b9419c807f065904de01384d9035d01e623480790322062c76885971da904ce0e981370d8a165c099414180b20e240da41238e520d2202cc02700b24fdc0ce895c80b3009c1738123259640e482f838920b24f1417982f501aa1e242b983cf00b1006600c8a5a827f47dca1c943b125e11a209dc0ff0a0d04de2cc859d030e3b6a099c2031da9002e0f9859d001504b6377804c824b160c2be8a5280f312ac0a4859b0b2e3a62038c07900e2251403084dd0589048e2dd80f1055a49d47eb411d87123f8208bc70b0c110206040858516ad044e11a85548223057c12f410d8702277207eca270036277206ec311002d036e44c88a522b1033e40f88211eee22648ac40cd85de5602062c5ad0651030629b876e816b04bc06781931cc639047178c8b1cc102762bd825e80bf017c77d8ef91dfd) (ReplayFast.packedGroup 6 0xb9419c832d01f208e44f74011801600044f9400b80160014050817c8017050c00580170ed201343b3875b0022001c00080af002604a41ab8a3680272a8c32e82bf048e004c52f400b800e1d9c000875b0015005e39b822f0e5247040a14013867204f417280912a1a432442b80f90bfa07ec1be888e8023000400281368017095c05740078eb6004400d800b0ed2013400080050ece00744b280f90042008c03582bf008e28ec120801303fa2a7c340800700ae005a003c96501f21a941be84390a36000400280cd000d008e5518381146d0086000810d13e500763b3875b0036002c3b4804d000200147c580f901c20e0c4f98a89154608f43438057149a002c1be82ed210a001438380010e6e069c8e880d528ea001a009c00113e619740028a890ed2013452f8ddd0025006e3b4804d0a1200141e49451024900463b385090eb6002c3b480011eca3f9400882d706fa1cdc00e82e501a2497c19c82930452070400d874502ad0076000805d00023e2c16b401b853a082407780ea80230004844400b801600143ad80111511002e3ad800a802f000400d400b8ece1da40268001002e002c298808a8017005c38a8769009a15f424d882b0ece000483b812701161da4026800b136645ec0b381b90361005e3b38769009a15f4005850900022a8c4f982bf002e00747a680010ed2027a00ec7691e4e1ca43e5911300f1005e3b4804d0a6229ba005c0170ed20134005858509362104274854f086e18cc4b887150ea2229c7f5882b0002007483b80230a3203ec3b3802106860e340b780f901c21edc095879f242500860058767000200844ee8047146d00860058769009a005c24d88410e2a161483f84e90a9e007441580230a320f74255842d00020d5401a835713c2264c055401d8ed2013429887670002022a00dc1091491005e0058005002300043b3803e801700041c4839713e60d5c51d4001800a1da4000875b0042059c3b38041002e0134008804300160284272801b0039010e9638040802303dc53e400b8022005c07c8769009a002c3b3875b000a010c5448a8514861c5415e84b30cb6013a021c011002e03e43b4804d001601041a187670042059c3ad84e912e2007447188df0486293200bc0010ed2005c01381bb0082012c021802100821cdc173812300163c3c33d80050186459c14f808704c60abc9c2803107723a7416180a0808700843b4804105ce45ac025800b0ece00440d481131ffe25dc0a98140801701041268767002200843ad80010cf600143b487370ae20f243d1801702e645ac17391af00b208ac04081a9024632b415e86870cae002cae187650d6612ac09c84a1022602ec7ff953b04960e3c1e5857d18ad002e00080050eb600443b4801701021d9c11582bd079206ec02085710e6e0b9c091916b06fa016401081730f4609340b3867b10ea21fc3dc8783075e0ccc3d892d9021e07ac0f2819700d2025c075827f001603cc16d40418082008400080050e6e11d4068404180020014010801102ce1d6c033802700aa03e418c959b023500461c9801100421c1c000867b000a1da439b82632072531c8dd8dc108e211d411940118726004428d80668023001401083930e0a01040d28011049219ec17b8079058e516c2f681310502144421081f68083001401083930e0a19ec3b386df00221d6c00087690e6e06d4ac387a30082019c0138079054601fc4d7812d0a660bd405b404180220e4cae68021000a3e2c200813b08e10046020801100420674a2d4011804e019c0228010808300840ce851a80431d6c000867b000a1da439b802124e24c0c82c8043004e1d9c02f80630082466c7f2815b02ba3f5c18682eb05d253cc13884d1211a01443d1877f030a019400440418ed219ec01092712606010c013805f00c609243b3846d0e6e4aa48dd827b04ca499c9cb82770efe3f5c02094f280c70d046e084972375017e021802723a21da40108043004e1d9c934846d24e219ec9cb82ad04fe09e40f8805f05364a2401683d680bf1da40218063004d010e000905900aa010c06480668087416402180458eb6006c3b38154808700043ad80050ed2005c82c8055002203e44b293b506324474420849b02350046002831900020154008804306aa289c4af849280870004008876900aa005c3ad8a4d14762a7c88e82e10b821c5c41e880514dd008682c802106fa037406c83550ed21d9c026875b04ba00145178a3b146e02c4053402181d2037406c804523fe06cc3b4800100aa01343ad800505ee15c4010805f0292259407c835506060be40088a2f1476010c24940218ece1da400080550eb6001417b857101ce01d47a68ead1e8e144c285835506060be45178021147501d63ad876912ca03e406384d700ea04fa074c0d905ee03f206cc0d901bb009c8e8851b0ece11b43ad8707000200143b4873705ca0ce4080811f0ae6054c037801b065a0a3400b822b053d036601a800129520154064c3392382043c2368769000a15cc3b380010eb60f24026873705ca034400d913309c62a8c5358a85152a1c548ab8701103e47e2053c0a7144d01e6099812e808b1ca43b38001000a1da403c867b0e6e1f2c93c822f238200d406482db04921b7c2b980b7008a408c1508466819301e43948737045e470401a867b0dbe0bdc3b4800124f2)))) (q (q (ReplayFast.packedGroup 6 0x28cc01985fd0e4e0564a354033807e00e40268763147616e403e805f0065018601c804d0ec628ec3b68a370056229c432804713ba00fc1b68035000e28a439090c50bfa1fca003c061007201343b18a3b007e001c02a836d006a0b940198537088600240818fd680c3018401c804d00c60e6a019c033145d0186003805500c600e40268763147600fc0628a2b288228bca3194db0656069404681a900122eea003c039009a018c01f8541073601f41b6803505ca15040e281c3000e147403080710e59018e01c804d0ec628ec2638a37007e12fc5138099145500e6031803928a228ea031ca29007228ec01f8063146e19642588a2b29d6226c1ca817880c700e43b08a3a807300fc01c8063002e01941b889dc80c728ac03180550b0a00e401f86fd01b620a459183dd22b63e7c25581ab146e201c517867f139e28a2031c063007328ac01f8067146e00e4a7540678e26124c38a8055007e424c87d95f301f20e0c7e68a2f03be0db401a4065807e28ac37e8807145e018c02a85850356139429880cf146e13fc10a83c301f2176c3478a3301960aaa031c07d145600fc4038a2f045a0b940694017802e0dcc513405f80121cb202ec0110091014e9b4805280130ce40044001800202d2029c00100a5016e00089b480b30004b1a40578002038a028c0010645013e0008c9280970004090404980021dba022c00119e5010e0008a86808300044f8403f800228e201ec00114d900ee0008a9c806f000452e40318002292a017c001154100b6000857480530004552402580023342011c001191d00860008d00803b000461a401b8002338a00bc00117d100560008a968027000465740098002115c00080090a460e2c06040098e761c7c3b68013067a005435f86c7001213d411981c9022a1cec22380eb005e00a400d8fe5036a0c2c1f495f480131ca4a2e80150d8e1afc19e876d0ec21cec00484b9055e005c07585591fca097a00bc7610eda0054004873b09720abc27b8031067e094485694ad002e03940c740098d8e1afc39d802508920024075833f04aa023c856818e80370b44166825a802f1cec38f8729055e08b42ad825e802b000400987270c7e53ec22b40138e525174009807b01e20cf419d84d50eda1d84394825f000215ea009c76d0ec21ca420c92db00021ca403980770ede133c00081c7013900468e8800100261d840f281eb067219c4172870b02a60cb400a81e30022193c39d807305a61f2c13f8575092e097a00ac00102be0054396857b0aea08545cb401185ca0ce40a9832d002607940f586710e16078c26d80610c86193c3968011084a0f94361401582b60442009c00106720b9438583130026045c396876101ae184430e8015279e4494016864f0e76560c08f857500de026a00ac00100260ce4385872d0d72187c308876101ae045c96c82e5062619c40a9832d1fa6560c00a80d1034e0404075806f0a520efa00ac00102a61cec2ba8af11c1a376c6dd8e17044236247108d71006e037c00a401386720b94189815f00b60f94009811f02a600ea009c33905ca0c4c0af822f0c8619c4212854a8023106c94c400b85de53a2004c6bf0d8e084a003c53f07d63db40cf852a800b00045f8400388ae00060008003000a094c055800a800b002c08e800380161c2c39b800302ea4742001c75b000a000c005870b0e6e0fec00380171656005c0098007000a000c0b3876700021da407f8af10302023400d80110cf20024845819519ae1d9c0008005036e2acc18d84310b02154c420814b09350026001801b0012001407f8181011a024c25240098016005c001801b002219e40028af10ece001c0a8800908c1006e00b800b0e1618dc3a340178036002c10d8003000a1da42b9801708e9006e8e8800a8027001c0058769028e004c8e88017800a000c005870b0e6e19e414183fb03da1004450938502a61cb400b82c90bb2007200bd40b0a55004e0018007000a002c38587370ed2051c1fd86c9000215cc00b80130e4e006c0a992ff2c06007690e830e80371da4003800500061cdc005870b07f615cc5954017800e005c5954013aa1a002a001c0030026002c3b380070002028c4e995e88027000c00087671eca002c385873703c5000e0018001000e07bc09a8e3102a606ba001c767000e00048f480210006006c00382bf007e06ec15e8001003a0124769839d0e8a3b34009839915b1000e15e82bf0042001c0008737007e06ec01182ff0006007402486a50d462b1c05e8ad88007002c000800701da50ec39b82ff09560afc3858767000a1da40b4831b0d4a1a8c34f927b00062bac5898b0d07a2161c1c08cab007a23da011c2bf007e0084020801b000e06ec15e82bf000238c402480231e11010600382bf000200fc0dd82bd0e8a006c00e804900260e5456c401380021cdc05e8ac70d4a004c2618286807f00043b4801b159d008e25884b3158e53f45624021800e028c01087370231008600d802100021d9c56a82bd00920e4c03c402186de001a00ec7670002001456682bf1835006e1ac8006802f1cdc117401380021cdc05980ad0cf20222008c0050e6e09ca005c027000f1d6c0058007000227940058001000a279c3b4804d001600044f180110016000412b810d13ba126c05c8841114e54947f589e106aa00d409e80910ece) (ReplayFast.packedGroup 5 0x4c81c8002802b005c00a401187120012003c011000d00863b68006803f1aa402c401d972e001a00dc6a9009100663608006802f1a4c00340158da6001a007c00f069d004e24c805a800f001c00982570029004e009801728a2008200bc02f00320074012801700d900660099451005e003c2ca8048802700640b380250046004c010858f003e221c00d401f803e05ec00c4013803e004c77e801a8027008c0128763008a160c01781bb20fe33844258012803f0074012802f00da009c08280170041006682c8015802a0072009d1eb0025005e1f88012802b0d64017400f84ae012a003c00706da0dcc01a80098712146a003c3730003000400c8397000e003c00b800900861d840178001009a4bf401b857f09620e5407c8f4b057a49847954009800e0024007c37d06fe0292004c00f00aa2c040ef80350eb200240418227003d003e00b80010ec25144017804d006e12c42c18509010a0e5407c803d057a14c479b92611ebd000600b80070ec614dc3b68029005e00b40188057001e00540008054802b005c3b180290056229c41b804f292603e435286830d620ad4018885b008e010401980390e760edc01e8fb9002900e601888850085003e3b68017005a015c3b18029005e00ac4538feb008e010400385fd0066466400a85ff00761a742fb81fb001e151a019c051000d00067c9804308620002016c0170ec600a43b6802f008e0104003802d006617f48cc8050806700b400b80070ec600a43b6802f008e01041c08355006a060c01d887103f6249a016c0170ec600a43b6802f008e010433e802b114e20dc42d8537000e00542df8657007a00b401b837501f2092401982a929bd00ce2fe85ff24ba00ea016c015007a1c0432b8f7107864bcc49185d3007617f4a8840198092001400380170031007e004873b28ba3fd438e822f060e0c9417d40198ec200a41c0876d009a014402e833923a251140ef810f002a010c016849b104a007ca8681170d9a00cc308801880673cd41d58c4e803f010c297803d09ce1c04281401986720b9438594cd2192042c4aa816302e9005e1ad8007800e28ec01c87630099001e01c804d000e1db451b400780c2001c02f8055007e00e40268033065201f400f836d008e005c01a89dd05ca28aca208a2f0e76518c8998fd7003204040544061807e0db419c803480bf00fc01c804d000e1db451b807d00660ca40838a2f14521d8c3918a3a8067001c5148039009a01f43b185370eda28ec51b802b114620ec0198055020e28bc219858d1ef628aa019c039009a1d8c51d876d146e00ac453885b007e0db401a82e5008e277403084930306)) (q (ReplayFast.packedGroup 2 0x57c9248514800f009c3858339045e0016396800506720b940038ab9299a00748644003804e0b94001863b001a048c00c80be801b000c847801a8007056c156819b02a6009c00192b90035002e0f281cb00220cba001c027001a3f940058027001a0b947ef8393065a042c00e80148003000c00480008007) (q (ReplayFast.packedGroup 1 0x1d8c2ca804b027a009c172870b067246f400f9427001e533400580948007009c001833900360e5c3cd4003804e002401383390e160014001800700a6) (ReplayFast.packedGroup 0 0x1004e474400180210006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33395 : (runProg 6 (evenMask 217) (s33395,get4 s33395 0) p33395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z4776 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,(R Z5547 u106 106),Z1817,Z1817⟩,⟨Z2670,(R Z6614 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),Z3833,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),(R Z4877 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1981,Z5734,Z1981,Z1981⟩,⟨(R u53 Z2807 53),(R Z7006 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4186,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1305 30),Z5159,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2158 u46 46),Z5871,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2954 57),Z7462,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4570 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1557 32),Z5333,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2404,Z6266,Z2404,Z2404⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z4795 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5567,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R Z6676 u46 46),Z2715,Z2715⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨Z1164,(R Z4899 u78 78),Z1164,Z1164⟩,⟨(R Z2025 u111 111),(R Z5767 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2846 117),Z7083,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4286,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1373 91),Z5182,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2224,(R Z6018 u111 111),Z2224,Z2224⟩,⟨(R u124 Z3092 124),Z7637,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4622,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1611 32),Z5369,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6334 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4840 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5664 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6759,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z3996 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1200 32),Z5084,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2059,Z5797,Z2059,Z2059⟩,⟨(R u128 Z2896 128),Z7197,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4402,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),Z5233,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2274 124),Z6106,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7719 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4692,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z5395,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6406,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1084 30),(R (R Z4859 u78 78) u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1957,Z5704,Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6813,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4046 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z5131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,Z5828,Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R Z7420 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4518,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1507 30),Z5285,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2344 u111 111),Z6178,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7837 u46 46) u111 111),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z887,(R Z4757 u78 78),Z887,Z887⟩,⟨Z1787,Z5524,Z1787,Z1787⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),(R Z4780 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u60 60),Z6634,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1141,(R Z4882 u78 78),Z1141,Z1141⟩,⟨Z1986,Z5742,Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z7053,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4210,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,Z5165,Z1329,Z1329⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7475 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z657,Z4590,Z657,Z657⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5338,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2412,(R Z6280 u46 46),Z2412,Z2412⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4815 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5572,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R (R Z6692 u46 46) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,⟨Z1176,Z5061,Z1176,Z1176⟩,⟨(R Z2029 u111 111),(R Z5778 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,(R Z7114 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4306,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5189,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2239 u123 123),Z6038,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7656 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4642,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5374 u106 106),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2491,Z6350,Z2491,Z2491⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4845 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R Z5670 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6773,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z330,(R (R Z4009 u78 78) u106 106),Z330,Z330⟩,⟨Z1211,(R Z5105 u106 106),Z1211,Z1211⟩,⟨Z2065,Z5802,Z2065,Z2065⟩,⟨Z2901,Z7295,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1464,Z5264,Z1464,Z1464⟩,⟨(R u124 Z2287 124),Z6122,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3211,Z7782,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5399,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6434 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1099,(R (R Z4863 u78 78) u106 106),Z1099,Z1099⟩,⟨Z1964,Z5717,Z1964,Z1964⟩,⟨(R u53 Z2763 53),Z6856,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4126,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5139,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z5839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z7429,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z609,Z4526,Z609,Z609⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5296,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2376,Z6206,Z2376,Z2376⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z899,(R Z4761 u78 78),Z899,Z899⟩,⟨Z1792,Z5530,Z1792,Z1792⟩,⟨Z2634,Z6510,Z2634,Z2634⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R Z4787 u78 78),Z966,Z966⟩,⟨(R u4 Z1836 4),Z5557,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),Z6646,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,(R Z4887 u78 78),Z1154,Z1154⟩,⟨Z2001,Z5749,Z2001,Z2001⟩,⟨(R u53 Z2822 53),(R Z7065 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z450,Z4230,Z450,Z450⟩,⟨(R Z1337 u94 94),Z5170,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2196,Z5982,Z2196,Z2196⟩,⟨(R u121 Z2981 121),(R (R Z7483 u46 46) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4596,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u79 Z1595 79),Z5354,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2423 u15 15),Z6298,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4819 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5579,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z6732,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3980 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,Z5067,Z1180,Z1180⟩,⟨Z2038,(R Z5785 u106 106),Z2038,Z2038⟩,⟨(R Z2881 u64 64),Z7152,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4380,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5224,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2243,Z6054,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7674 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4658,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u1 Z1663 1),(R Z5381 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z6370,Z2495,Z2495⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4850 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),Z5675,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2751 117),Z6781,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4014 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,Z5109,Z1221,Z1221⟩,⟨Z2070,Z5812,Z2070,Z2070⟩,⟨(R u128 Z2905 128),Z7302,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4470,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),(R Z5272 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2318 u46 46),Z6142,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3234 u64 64),Z7801,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4718,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5404,Z1750,Z1750⟩,⟨Z2576,Z6466,Z2576,Z2576⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R Z4868 u78 78),Z1114,Z1114⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,⟨(R u117 Z2783 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4150 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5148 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),Z5846,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z7438,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4538,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5306,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2395 u106 106),(R Z6220 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3318⟩,⟨⟨Z908,(R Z4766 u78 78),Z908,Z908⟩,⟨Z1802,Z5537,Z1802,Z1802⟩,⟨Z2646,Z6570,Z2646,Z2646⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4791 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z5561,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2706 124),(R Z6662 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z242,Z3876,Z242,Z242⟩,⟨Z1160,(R Z4893 u78 78),Z1160,Z1160⟩,⟨Z2010,(R Z5757 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2836 117),Z7077,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z464,Z4270,Z464,Z464⟩,⟨(R u91 Z1368 91),Z5176,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2210,Z6002,Z2210,Z2210⟩,⟨(R (R Z3024 u27 27) u60 60),Z7513,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u79 Z732 79),Z4608,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1599 79),Z5359,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2461,Z6318,Z2461,Z2461⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4824 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),Z5586,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6742,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3986 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1186,(R Z5078 u106 106),Z1186,Z1186⟩,⟨Z2052,Z5792,Z2052,Z2052⟩,⟨(R u128 Z2890 128),(R (R Z7167 u46 46) u111 111),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u79 Z532 79),Z4393,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5228,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R Z2266 u60 60),Z6082,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7682 u46 46) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4674,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2499 128),(R Z6386 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4854 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),Z5689,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2755 53),Z6788,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4034 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),Z5114,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2078,Z5819,Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R Z7373 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4498,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5278,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2326,(R Z6156 u46 46),Z2326,Z2326⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7824 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z873,(R Z4751 u78 78),Z873,Z873⟩,⟨(R Z1763 u106 106),Z5417,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,(R Z6478 u46 46),Z2602,Z2602⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),(R Z4872 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,Z5728,Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z6941,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1294 30),(R Z5153 u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2131 u106 106),Z5856,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z640 79),Z4552,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u30 Z1519 30),Z5329,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6238,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3327⟩,⟨⟨Z915,(R Z4772 u78 78),Z915,Z915⟩,⟨Z1813,(R Z5542 u106 106),Z1813,Z1813⟩,⟨(R Z2663 u123 123),Z6594,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z945 91),(R Z4777 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1818,(R Z5549 u106 106),Z1818,Z1818⟩,⟨Z2672,(R Z6618 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z186 1),Z3835,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),(R Z4878 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1982,Z5736,Z1982,Z1982⟩,⟨(R u53 Z2808 53),Z7017,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4190,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1307 30),Z5160,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2159 u46 46),Z5954,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7464 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z653,(R Z4574 u106 106),Z653,Z653⟩,⟨(R u32 Z1562 32),Z5334,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2406,Z6270,Z2406,Z2406⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4797 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5568,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z6678 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z253,Z3882,Z253,Z253⟩,⟨Z1165,(R Z4900 u78 78),Z1165,Z1165⟩,⟨Z2026,(R Z5768 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z7086,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4290,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),Z5183,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u124 Z3094 124),(R Z7639 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z739 79),Z4626,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1612 32),Z5371,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6336 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4841 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1911 117),(R Z5666 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),Z6764,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4003 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1202 32),Z5087,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2060,Z5798,Z2060,Z2060⟩,⟨Z2897,(R Z7199 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z554 4),Z4404,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5234,Z1447,Z1447⟩,⟨(R u124 Z2276 124),Z6110,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u128 Z3196 128),(R Z7720 u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4694,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,Z5396,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6418,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1087 30),(R (R Z4860 u78 78) u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1959,(R Z5710 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z6824,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4047 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),Z5134,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7423,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4520,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1508 30),Z5288,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2345 u111 111),Z6182,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7843 u46 46) u111 111),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z890,(R (R Z4758 u78 78) u106 106),Z890,Z890⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨Z2613,Z6488,Z2613,Z2613⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R Z4782 u78 78),Z956,Z956⟩,⟨(R u4 Z1831 4),Z5553,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u60 60),(R Z6638 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3856,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R Z4883 u78 78),Z1151,Z1151⟩,⟨Z1992,Z5745,Z1992,Z1992⟩,⟨(R u53 Z2818 53),Z7056,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4218,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,Z5166,Z1330,Z1330⟩,⟨Z2191,Z5970,Z2191,Z2191⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7476 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u30 Z658 30),Z4592,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u91 Z1592 91),Z5339,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2413,(R Z6282 u111 111),Z2413,Z2413⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z5575,Z1865,Z1865⟩,⟨(R u53 Z2727 53),(R Z6694 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1177,(R Z5063 u106 106),Z1177,Z1177⟩,⟨Z2030,(R Z5779 u106 106),Z2030,Z2030⟩,⟨Z2865,Z7119,Z2865,Z2865⟩⟩,⟨⟨(R Z515 u15 15),Z4310,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5192,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6042,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u124 Z3098 124),(R Z7657 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4646,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5375 u106 106),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u128 Z2492 128),Z6354,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4847 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5671 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6774,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R (R Z4010 u78 78) u106 106),Z334,Z334⟩,⟨Z1212,Z5106,Z1212,Z1212⟩,⟨Z2066,Z5806,Z2066,Z2066⟩,⟨(R u128 Z2902 128),Z7296,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z5266,Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z6126,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3230,(R Z7784 u111 111),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z840 65),Z4708,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z5401,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,(R (R Z4864 u78 78) u106 106),Z1103,Z1103⟩,⟨Z1965,Z5718,Z1965,Z1965⟩,⟨(R u117 Z2780 117),(R Z6859 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4134,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5140,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),(R Z7430 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5297,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2377,Z6210,Z2377,Z2377⟩,(R u128 Z3304 128)⟩,⟨⟨Z901,(R Z4762 u78 78),Z901,Z901⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z4788 u78 78),Z970,Z970⟩,⟨(R u4 Z1837 4),Z5558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2700 124),Z6654,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,(R Z4888 u78 78),Z1156,Z1156⟩,⟨Z2004,Z5752,Z2004,Z2004⟩,⟨(R u117 Z2833 117),Z7070,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z459,Z4238,Z459,Z459⟩,⟨Z1338,Z5171,Z1338,Z1338⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R u57 Z3010 57),(R Z7484 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u30 Z666 30),Z4598,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5355,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R Z2426 u15 15),Z6302,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4820 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z5580,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3982 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨Z2044,(R Z5788 u106 106),Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R Z7159 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4382 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1394,(R Z5225 u106 106),Z1394,Z1394⟩,⟨Z2249,Z6070,Z2249,Z2249⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7675 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4660,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1680,Z5382,Z1680,Z1680⟩,⟨(R u128 Z2496 128),Z6374,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),(R Z4851 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,Z5676,Z1947,Z1947⟩,⟨(R u117 Z2752 117),Z6782,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4016 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,Z5110,Z1224,Z1224⟩,⟨Z2071,Z5813,Z2071,Z2071⟩,⟨Z2908,(R Z7303 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),Z4478,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R Z5273 u106 106),Z1499,Z1499⟩,⟨(R Z2319 u46 46),Z6146,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3235 u64 64),Z7806,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4720,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u106 106),Z5407,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,Z6469,Z2581,Z2581⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,(R Z4869 u78 78),Z1115,Z1115⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨(R u117 Z2784 117),(R Z6879 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4154,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5149 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4540,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5308,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6222 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3319⟩,⟨⟨Z911,(R Z4767 u78 78),Z911,Z911⟩,⟨Z1803,Z5538,Z1803,Z1803⟩,⟨Z2649,Z6578,Z2649,Z2649⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z4792 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z5562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2707 124),(R Z6663 u111 111),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z248,Z3877,Z248,Z248⟩,⟨Z1161,(R Z4894 u78 78),Z1161,Z1161⟩,⟨Z2016,(R Z5759 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2843 117),(R Z7078 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z466,(R Z4274 u106 106),Z466,Z466⟩,⟨(R u91 Z1369 91),Z5177,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7518 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4614,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5362,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2463,Z6322,Z2463,Z2463⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4825 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5653 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),(R Z6744 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3987 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1187 32),Z5079,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2055,Z5794,Z2055,Z2055⟩,⟨Z2891,(R Z7168 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u91 Z535 91),Z4394,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5229,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R Z2267 u60 60),(R Z6086 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7699,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 Z774 32),Z4676,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1698 65),Z5389,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2500 128),(R Z6388 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3780,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1070,(R Z4855 u78 78),Z1070,Z1070⟩,⟨Z1952,Z5692,Z1952,Z1952⟩,⟨(R u53 Z2756 53),(R Z6789 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4036 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),(R Z5128 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2079,Z5821,Z2079,Z2079⟩,⟨(R u57 Z2921 57),(R Z7385 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4506,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5281,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2328,(R Z6158 u111 111),Z2328,Z2328⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7828 u46 46),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z877,(R Z4752 u78 78),Z877,Z877⟩,⟨(R Z1764 u106 106),Z5521,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2607,(R Z6480 u46 46),Z2607,Z2607⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),(R Z4874 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z5730,Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z6943 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4174,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1299 30),(R Z5156 u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨(R u57 Z2951 57),Z7456,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4554 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u30 Z1520 30),(R Z5330 u106 106),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6242,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3331⟩,⟨⟨Z917,(R Z4773 u78 78),Z917,Z917⟩,⟨Z1814,(R Z5543 u106 106),Z1814,Z1814⟩,⟨(R Z2665 u123 123),Z6602,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),(R Z4778 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),(R Z5550 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z6622,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z4879 u78 78),Z1129,Z1129⟩,⟨Z1984,Z5737,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R Z7024 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4198,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z5161,Z1316,Z1316⟩,⟨(R Z2161 u46 46),Z5958,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7465 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z654,(R Z4582 u106 106),Z654,Z654⟩,⟨Z1568,Z5335,Z1568,Z1568⟩,⟨Z2407,Z6274,Z2407,Z2407⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4798 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5570,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6682,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,Z3883,Z254,Z254⟩,⟨Z1173,(R Z4903 u78 78),Z1173,Z1173⟩,⟨(R Z2027 u111 111),(R Z5770 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2848 117),Z7107,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4291,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1378 91),Z5186,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6030,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7640 u111 111),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4630,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1614 32),Z5372,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2479 u64 64),(R Z6338 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3750,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4842 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z5667 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6767,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4004 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1205,Z5103,Z1205,Z1205⟩,⟨Z2061,Z5800,Z2061,Z2061⟩,⟨(R u128 Z2899 128),Z7243,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1450 30),(R Z5248 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u124 Z2278 124),Z6114,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u128 Z3198 128),(R (R Z7727 u46 46) u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z793 79),Z4702,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1726,Z5397,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4861 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1961,(R Z5713 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2761 53),(R Z6825 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4048 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5137,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2086 57),Z5834,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z7425,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4522,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1509 30),Z5291,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,(R u128 Z3298 128)⟩,⟨⟨Z895,(R Z4759 u78 78),Z895,Z895⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨Z2618,Z6502,Z2618,Z2618⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R Z4783 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z5554,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,(R Z6640 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1152,(R Z4884 u78 78),Z1152,Z1152⟩,⟨Z1995,Z5746,Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z7062,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,Z4222,Z436,Z436⟩,⟨(R Z1335 u94 94),Z5167,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2194,Z5974,Z2194,Z2194⟩,⟨(R u121 Z2977 121),(R Z7479 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4593,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u79 Z1593 79),Z5352,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2415,Z6286,Z2415,Z2415⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4817 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R Z6702 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3971,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,Z5065,Z1178,Z1178⟩,⟨Z2032,(R Z5782 u106 106),Z2032,Z2032⟩,⟨Z2878,(R Z7142 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4374,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5200,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6046,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7663 u46 46),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4648,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1623 32),(R Z5378 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2493,Z6358,Z2493,Z2493⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4848 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z5673,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R Z6775 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4011 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,Z5107,Z1215,Z1215⟩,⟨Z2067,Z5809,Z2067,Z2067⟩,⟨(R u128 Z2903 128),Z7298,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1495 u94 94),Z5267,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,Z6134,Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z7788 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4714,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z5402,Z1736,Z1736⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z4866 u78 78) u106 106),Z1105,Z1105⟩,⟨Z1966,Z5719,Z1966,Z1966⟩,⟨(R u117 Z2781 117),(R Z6870 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4142,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5142,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2102 57),Z5843,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),(R Z7431 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z619,Z4530,Z619,Z619⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5303,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2382,Z6214,Z2382,Z2382⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z903,(R Z4763 u78 78),Z903,Z903⟩,⟨Z1797,Z5533,Z1797,Z1797⟩,⟨Z2639,(R Z6518 u46 46),Z2639,Z2639⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z4789 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5559,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2701 124),(R Z6658 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨Z1157,(R Z4890 u78 78),Z1157,Z1157⟩,⟨Z2007,(R Z5754 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2834 117),Z7073,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z461,Z4258,Z461,Z461⟩,⟨(R Z1339 u94 94),Z5172,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z7501,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4602,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u91 Z1597 91),Z5356,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3730,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4821 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z5582,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z6736,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z281,(R Z3984 u78 78),Z281,Z281⟩,⟨Z1182,Z5074,Z1182,Z1182⟩,⟨Z2047,Z5789,Z2047,Z2047⟩,⟨(R Z2884 u64 64),(R Z7160 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4386,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5226,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7678 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4666,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u65 Z1689 65),Z5383,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2497 128),Z6378,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z4852 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),Z5679,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6784,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z4020 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),Z5111,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2072,Z5816,Z2072,Z2072⟩,⟨(R u57 Z2914 57),(R Z7304 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4482,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5276 u106 106),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2320 u46 46),Z6150,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3237,(R Z7808 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z859,Z4730,Z859,Z859⟩,⟨Z1761,Z5413,Z1761,Z1761⟩,⟨Z2582,Z6470,Z2582,Z2582⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R Z4870 u78 78),Z1118,Z1118⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨(R u117 Z2785 117),Z6934,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,Z4166,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5150 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z5849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),(R Z7440 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4546,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u30 Z1517 30),Z5309,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6226,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3321⟩,⟨⟨Z913,(R Z4768 u78 78),Z913,Z913⟩,⟨Z1805,Z5540,Z1805,Z1805⟩,⟨(R Z2660 u123 123),Z6582,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4793 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5564,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2709 124),Z6666,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨Z1162,(R Z4896 u78 78),Z1162,Z1162⟩,⟨Z2022,(R Z5760 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2844 117),(R Z7079 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4278,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1370 91),Z5178,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7620 u111 111),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u79 Z734 79),Z4618,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5365,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2472,Z6326,Z2472,Z2472⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4838 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),Z5654,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),(R Z6745 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3988 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1191 32),Z5080,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2056,Z5795,Z2056,Z2056⟩,⟨(R u128 Z2893 128),(R Z7170 u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4395,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5230,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2268 u60 60),(R Z6090 u111 111),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7703,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4686,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1700 65),Z5390,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u111 111),Z6394,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,(R Z4857 u78 78),Z1076,Z1076⟩,⟨Z1954,Z5697,Z1954,Z1954⟩,⟨(R u53 Z2757 53),(R Z6790 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4044 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),Z5129,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2080,Z5822,Z2080,Z2080⟩,⟨(R u57 Z2926 57),(R (R Z7392 u46 46) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4510,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1505 30),Z5283,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨(R u128 Z3292 128),(R Z7833 u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z882,(R Z4754 u78 78),Z882,Z882⟩,⟨Z1765,(R Z5522 u106 106),Z1765,Z1765⟩,⟨Z2608,(R Z6481 u111 111),Z2608,Z2608⟩,Z3540⟩⟩,⟨⟨⟨Z175,Z3831,Z175,Z175⟩,⟨Z1125,(R Z4875 u78 78),Z1125,Z1125⟩,⟨Z1976,Z5731,Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z6976,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4175,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1300 30),Z5157,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2152,Z5865,Z2152,Z2152⟩,⟨(R u57 Z2952 57),(R Z7457 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z644,(R Z4558 u106 106),Z644,Z644⟩,⟨Z1553,Z5331,Z1553,Z1553⟩,⟨Z2402,Z6246,Z2402,Z2402⟩,Z3333⟩,⟨⟨(R Z938 u27 27),(R (R Z4774 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,(R Z5544 u106 106),Z1815,Z1815⟩,⟨Z2666,Z6606,Z2666,Z2666⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3671,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z952 91),(R Z4779 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),Z5551,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2690 u60 60),Z6630,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3840,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R Z4881 u78 78),Z1135,Z1135⟩,⟨Z1985,Z5738,Z1985,Z1985⟩,⟨(R u53 Z2810 53),(R Z7028 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5164,Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z5962,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7471 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4586 u106 106),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u91 Z1590 91),Z5336,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2409,(R Z6278 u46 46),Z2409,Z2409⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4814 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z5571,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z257,Z3884,Z257,Z257⟩,⟨Z1175,Z5059,Z1175,Z1175⟩,⟨(R Z2028 u111 111),(R Z5773 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2857,Z7109,Z2857,Z2857⟩⟩,⟨⟨Z493,Z4298,Z493,Z493⟩,⟨(R u91 Z1384 91),Z5188,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6034,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7655,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4634,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5373 u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6342,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3754,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4844 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1914 117),(R Z5668 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6768,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4008 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1209,Z5104,Z1209,Z1209⟩,⟨Z2064,Z5801,Z2064,Z2064⟩,⟨(R u128 Z2900 128),(R Z7280 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4408,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1453 30),Z5254,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u124 Z2285 124),Z6118,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3209 u94 94),(R Z7779 u111 111),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4704,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3794,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u30 Z1093 30),(R (R Z4862 u78 78) u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1963,(R Z5716 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R Z6853 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4122,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5138 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z5837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4524,Z599,Z599⟩,⟨(R u30 Z1510 30),Z5294,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2347 u111 111),Z6202,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z897,(R Z4760 u78 78),Z897,Z897⟩,⟨Z1790,Z5528,Z1790,Z1790⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R Z4785 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),Z5555,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2694 124),(R Z6642 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z4885 u78 78),Z1153,Z1153⟩,⟨Z1998,Z5748,Z1998,Z1998⟩,⟨(R u53 Z2821 53),(R Z7064 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨(R Z1336 u94 94),Z5168,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2195,Z5978,Z2195,Z2195⟩,⟨(R u121 Z2979 121),(R Z7480 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z663,Z4594,Z663,Z663⟩,⟨Z1594,(R Z5353 u106 106),Z1594,Z1594⟩,⟨Z2418,Z6294,Z2418,Z2418⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4818 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5577,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z6726,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3978 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,Z5066,Z1179,Z1179⟩,⟨Z2033,(R Z5784 u106 106),Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R Z7148 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z523,Z4378,Z523,Z523⟩,⟨(R (R u91 Z1392 91) u123 123),Z5223,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7670 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4656,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5380 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u128 Z2494 128),Z6366,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4849 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z5674,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2750 117),(R Z6776 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4012 u78 78) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1218,Z5108,Z1218,Z1218⟩,⟨Z2068,Z5810,Z2068,Z2068⟩,⟨Z2904,Z7301,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z564 4),Z4420,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1496 u94 94),(R Z5268 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2316 u46 46),Z6138,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3233 u64 64),Z7797,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5403,Z1744,Z1744⟩,⟨Z2573,Z6462,Z2573,Z2573⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R (R Z4867 u78 78) u106 106),Z1108,Z1108⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨(R u117 Z2782 117),(R Z6871 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4146,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5146,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2121 121),Z5845,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4534,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5305,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2388,(R Z6218 u46 46),Z2388,Z2388⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z905,(R Z4764 u78 78),Z905,Z905⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨Z2645,Z6526,Z2645,Z2645⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4790 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5560,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2703 124),(R Z6660 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1158,(R Z4892 u78 78),Z1158,Z1158⟩,⟨Z2009,(R Z5756 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2835 117),Z7076,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z462,Z4266,Z462,Z462⟩,⟨(R Z1340 u94 94),Z5174,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R Z7508 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4606,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5357,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2459,Z6314,Z2459,Z2459⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4822 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),Z5583,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6739,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z291,(R Z3985 u78 78),Z291,Z291⟩,⟨(R u32 Z1184 32),Z5076,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2050,Z5790,Z2050,Z2050⟩,⟨(R Z2885 u64 64),(R Z7164 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4388,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1422 91),Z5227,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2264,Z6078,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7679 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4670,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u65 Z1692 65),Z5386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6382,Z2498,Z2498⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4853 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z5682,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),Z6787,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4024 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),Z5113,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2077,Z5817,Z2077,Z2077⟩,⟨(R u57 Z2917 57),(R Z7339 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4486,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5277,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2321,(R Z6154 u46 46),Z2321,Z2321⟩,⟨(R u128 Z3246 128),(R (R Z7812 u46 46) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z864,Z4732,Z864,Z864⟩,⟨(R Z1762 u106 106),Z5414,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R Z4871 u78 78),Z1121,Z1121⟩,⟨Z1973,Z5725,Z1973,Z1973⟩,⟨(R u117 Z2786 117),Z6940,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4168,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5151 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z5852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7441 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u79 Z639 79),Z4550,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u30 Z1518 30),Z5328,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2398 u78 78),Z6234,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3323⟩,⟨⟨Z914,(R Z4770 u78 78),Z914,Z914⟩,⟨Z1808,Z5541,Z1808,Z1808⟩,⟨(R Z2661 u123 123),(R Z6586 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4794 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5565,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2710 124),(R Z6674 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z250,Z3880,Z250,Z250⟩,⟨Z1163,(R Z4897 u78 78),Z1163,Z1163⟩,⟨(R Z2024 u111 111),(R Z5761 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2845 117),Z7080,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4282,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),Z5181,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,(R Z6014 u46 46),Z2219,Z2219⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7634,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4620,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5366,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6330,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4839 u78 78) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),Z5662,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6746,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z3993 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1197 32),Z5081,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2058,Z5796,Z2058,Z2058⟩,⟨(R u128 Z2894 128),Z7191,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4396,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),Z5231,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2273,Z6094,Z2273,Z2273⟩,⟨Z3158,(R Z7715 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u32 Z778 32),Z4690,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1703 65),Z5393,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R Z4858 u78 78),Z1082,Z1082⟩,⟨Z1955,Z5701,Z1955,Z1955⟩,⟨(R u53 Z2758 53),Z6791,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4045 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨Z2081,Z5827,Z2081,Z2081⟩,⟨(R u57 Z2927 57),Z7418,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4514 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1506 30),Z5284,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2342 u111 111),Z6174,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 Z3293 128),(R Z7834 u111 111),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z885,(R Z4756 u78 78),Z885,Z885⟩,⟨Z1782,Z5523,Z1782,Z1782⟩,⟨Z2610,(R Z6482 u111 111),Z2610,Z2610⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3832,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),(R Z4876 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨Z2806,Z6977,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,Z5158,Z1302,Z1302⟩,⟨(R Z2157 u46 46),Z5868,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7458 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z645,(R Z4566 u106 106),Z645,Z645⟩,⟨(R u32 Z1555 32),Z5332,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2403,Z6262,Z2403,Z2403⟩,Z3335⟩,⟨⟨Z940,(R Z4775 u78 78),Z940,Z940⟩,⟨Z1816,(R Z5546 u106 106),Z1816,Z1816⟩,⟨Z2667,Z6610,Z2667,Z2667⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33395 ok33395)
