import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 828759092486406192) (lf 90117)) (node (lf 99517413499043) (lf 1135032459483644004) (lf 99517413499043) (lf 99517413499043)) (node (lf 129755929673868) (lf 1144034160575987790) (lf 129755929673868) (lf 129755929673868)) (node (lf 893003) (lf 666610814203101198) (lf 893003) (lf 893003))) (node (node (lf 1253521) (lf 3359091) (lf 127556637229126) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 8265123224305089069100) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834326425623) (lf 1022398488803180558) (lf 47834326425623) (lf 47834326425623)) (node (lf 8892402629997261095088) (lf 6051252713483388846100) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 442373) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 139652339056726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020317460381850) (lf 124805307662368) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2039929) (lf 828744798835245078) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 139646903238710) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 8855464075059188760628) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 16845930564) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 10737909792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3260753) (lf 882806686598266936) (lf 1335431)) (node (lf 10847144912192706764806) (lf 117659287601196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62127843434513) (lf 9298167937122211463254) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958091) (lf 693632414114856974) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 3441021) (lf 15570108508) (lf 13624254603)) (node (lf 1369121227708629008) (lf 9298276000423524368428) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976631495) (lf 16845488142) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 8191147083631627206676) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 15033475168) (lf 1220629) (lf 1220629)) (node (lf 136901614280857) (lf 136354743648356) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909938767) (lf 1022425978070679588) (lf 52232909938767) (lf 52232909938767)) (node (lf 1121531563521933496) (lf 8560226081394077073430) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214813719) (lf 123154228576334) (lf 2214813719) (lf 2214813719)) (node (lf 118210990497987) (lf 1035945568885194806) (lf 118210990497987) (lf 118210990497987)) (node (lf 65427854647335) (lf 1044959922616074328) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211543) (lf 972865486616985632) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3539291) (lf 972881979022753852) (lf 1613957)) (node (lf 7046897705) (lf 8855247897879028072492) (lf 7046897705) (lf 7046897705)) (node (lf 5839151171) (lf 9298185957018279116896) (lf 5839151171) (lf 5839151171)) (node (lf 16980517101) (lf 792711603769704462) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 810742494416699397) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 14362001462) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495359512) (lf 16845537300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131061) (lf 1044916484390486036) (lf 8121131061) (lf 8121131061))) (node (node (lf 3691175955) (lf 16912539772) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998013082) (lf 1035926877187260468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144037465621479638) (lf 1130525563401519142) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 68726792364093) (lf 96767358402586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4228046863) (lf 1026938369496236037) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 1080966172667134010) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 6493893502061884063756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 101166076067876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335877) (lf 3408231) (lf 936853182272372798) (lf 335877)) (node (lf 11611234467) (lf 9297996777246626889772) (lf 11611234467) (lf 11611234467)) (node (lf 16443449541) (lf 1022398488668962828) (lf 16443449541) (lf 16443449541)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 1026915279751708679) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 1044959918186889238) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 7305631311597431685142) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 1116991671687872519) (lf 5972959257) (lf 5972959257)) (node (lf 12819308721) (lf 1144013269854961716) (lf 12819308721) (lf 12819308721)) (node (lf 12986944728738600517664) (lf 1130512370469748792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 140203773386943) (lf 10335518746) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813465) (lf 1135026961925505114) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 9298185936127558189114) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 8191093036038052151308) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211577) (lf 96768163708966) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 101166881374256) (lf 548871)) (node (lf 125905692598437) (lf 1135033558995271782) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232238784527) (lf 1135032458745249870) (lf 52232238784527) (lf 52232238784527)) (node (lf 909355) (lf 5682272792713718054926) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3539315) (lf 118761215164496) (lf 1646745)) (node (lf 97318390243469) (lf 9371927868729675431980) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1022405085873045518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 8560009907512451268628) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136309) (lf 131956025983066) (lf 66524279136309) (lf 66524279136309)) (node (lf 191323345518685) (lf 1022435873407041568) (lf 191323345518685) (lf 191323345518685)) (node (lf 13872496543863466164312) (lf 101165136543766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120409073868947) (lf 1026922978548154426) (lf 120409073868947) (lf 120409073868947)) (node (lf 1614019) (lf 9150620987438333214772) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280612) (lf 1022439174492110918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 8191210140623480274976) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3473751) (lf 104465953177656) (lf 1335443)) (node (lf 126455112851590) (lf 126455380754476) (lf 126455112851590) (lf 126455112851590)) (node (lf 12396716465226540187664) (lf 8412724223781565628506) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056395) (lf 720654009731645454) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 12080234548) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 1022407285298987028) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 828743701471100948) (lf 2023635) (lf 2023635))) (node (node (lf 1243022085866012676) (lf 15301927012) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 1022439172210409508) (lf 6376087631) (lf 6376087631)) (node (lf 1121530463204868280) (lf 10067083286) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214780943) (lf 126452897726542) (lf 2214780943) (lf 2214780943)) (node (lf 1035937878814244998) (lf 1135030259721961526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777063) (lf 124809468690524) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 10738171936) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3342685) (lf 13153894460) (lf 319495)) (node (lf 15637749927) (lf 981879282806997036) (lf 15637749927) (lf 15637749927)) (node (lf 1761491) (lf 9372026976508780085344) (lf 1761491) (lf 1761491)) (node (lf 1941733) (lf 828740400788733966) (lf 1941733) (lf 1941733))) (node (node (lf 5301739535) (lf 837764097616855084) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 15435874358) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1022408384944848918) (lf 14564384969) (lf 14564384969)) (node (lf 16980582645) (lf 5903651740395191353366) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 98965106638900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 7896044232040197341236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1022418282294476848) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 101165404979226) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613844508694) (lf 1117010364392734806) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14027399367) (lf 8043744288718243676218) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 6493920523659648335884) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260721) (lf 999889283538452516) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598041) (lf 3228009) (lf 12751437886) (lf 598041)) (node (lf 12550758539) (lf 1026915279751987244) (lf 12550758539) (lf 12550758539)) (node (lf 134154915823812) (lf 1022407284762116108) (lf 134154915823812) (lf 134154915823812)) (node (lf 1974385) (lf 8560289127390813863950) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1080958476085460999) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319140) (lf 14630469710) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52233044189211) (lf 1022407285701640218) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800663) (lf 8191075027137100775446) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 9060335670) (lf 12416393367) (lf 12416393367)) (node (lf 104465954111648) (lf 9298122882434240004148) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025179297) (lf 1044959920468590648) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555359906676926) (lf 738678303845810208) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11208532131) (lf 1026943869403299936) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 9372062984415078187066) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 8191147079233580695564) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 855775192826740774) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 104465416306736) (lf 286739)) (node (lf 8412490009117514285188) (lf 1135043454599921784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929465414) (lf 1144046255204073550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 7010438366023221690382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3424633) (lf 122059750096976) (lf 1006739467)) (node (lf 792728653582860428) (lf 9298167914032467279916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748167) (lf 1022418280012775438) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 738671708923527188) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1089614) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 125359358771296) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701915) (lf 15235022880) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456473) (lf 999881586957058070) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094669) (lf 1116994971229945914) (lf 10403094669) (lf 10403094669)) (node (lf 15369576645) (lf 9298276004821570879540) (lf 15369576645) (lf 15369576645)) (node (lf 128108474179749) (lf 1022435876628267088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 107762877497376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3277145) (lf 114361557975096) (lf 1089541)) (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 16175079633) (lf 8486529214475047567450) (lf 16175079633) (lf 16175079633)) (node (lf 1941613) (lf 8560009904213916385294) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080961228892078224) (lf 125356405981236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571222) (lf 1022418280415428628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 81370034962452) (lf 2056371) (lf 2056371))) (node (node (lf 1220755) (lf 16107044869) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604055) (lf 1022413883576811558) (lf 8523604055) (lf 8523604055)) (node (lf 1007707) (lf 720660606801412122) (lf 1007707) (lf 1007707))) (node (node (lf 6375612431) (lf 136347495546887) (lf 6375612431) (lf 6375612431)) (node (lf 1646665) (lf 1135033558256894006) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1044959923018727518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 747687702123823140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3440993) (lf 13959299132) (lf 1368199)) (node (lf 12416589993) (lf 1144008871808253996) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 9372026978707803340900) (lf 14698602707) (lf 14698602707)) (node (lf 1941677) (lf 891790796243042318) (lf 1941677) (lf 1941677))) (node (node (lf 9664848006) (lf 963864887317676076) (lf 9664848006) (lf 9664848006)) (node (lf 31339638464533) (lf 17046683702) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 124804636573718) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549861) (lf 8191048005539336503318) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 1008905281637974068) (lf 1677910037) (lf 1677910037)) (node (lf 1423205656064065580) (lf 8855274923874838855732) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332690018385) (lf 124806381666352) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 999883785980313626) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 1008926172224684122) (lf 6509830169) (lf 6509830169)) (node (lf 14564270277) (lf 8265123232001670463546) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487591464) (lf 6051207673089068548108) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424565) (lf 118758262374436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3391851) (lf 118760409858116) (lf 1187975)) (node (lf 33538124898341) (lf 1135001672419491884) (lf 33538124898341) (lf 33538124898341)) (node (lf 134154513055892) (lf 1022425976460066828) (lf 134154513055892) (lf 134154513055892)) (node (lf 13577312605488510795824) (lf 6493929535256949604372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940559) (lf 1135001672419213317) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296204436) (lf 16107044942) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357895706) (lf 1022431474957811738) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 738672806287671318) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 123154362794038) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 9298140896832749518900) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709957996704) (lf 15234465852) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293443) (lf 8191147090228696973344) (lf 3293443) (lf 3293443))) (node (node (lf 12013854883) (lf 1035953267681312868) (lf 12013854883) (lf 12013854883)) (node (lf 15906513093) (lf 1080981565829988430) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052579048063176) (lf 999876089398919180) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 108862791794726) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 118759067680816) (lf 1204357)) (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 8855419057754612645974) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 8559964868217642598414) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 3219847) (lf 14496268376) (lf 1812062219)) (node (lf 1062944631225090188) (lf 8855473077860397006892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 124804099964942) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 7305703368091958116372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (node (lf 6510338135) (lf 1022413883442593828) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238713) (lf 107762206408726) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10738679956) (lf 117656670355534) (lf 10738679956) (lf 10738679956)) (node (lf 56630151028807) (lf 1144016568389681206) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 15235416144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 936836689597956128) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3391835) (lf 12348784696) (lf 565253)) (node (lf 3825541157) (lf 8043591158634331406380) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353681) (lf 9298276025712291807322) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501029) (lf 738668410388643854) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940491) (lf 9060139013) (lf 9731940491) (lf 9731940491)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 124804502618132) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 108861583835156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957909) (lf 16643981317) (lf 12147957909) (lf 12147957909)) (node (lf 105015911276699) (lf 139654889193596) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 1022431475763118118) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056411) (lf 87971265249306) (lf 2056411) (lf 2056411))) (node (node (lf 6375563287) (lf 981902375437156438) (lf 6375563287) (lf 6375563287)) (node (lf 7047028807) (lf 1144052852273938486) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 15571116136) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335879) (lf 3391845) (lf 15570108476) (lf 335879)) (node (lf 1400875) (lf 8264979109117012951084) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 9372026979807314968678) (lf 14698569875) (lf 14698569875)) (node (lf 7584211023) (lf 104463134605326) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 1008900880973791239) (lf 2214731791) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 123157785346106) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272217) (lf 1022435872735952918) (lf 15101272217) (lf 15101272217)) (node (lf 16443547829) (lf 6789122477532624715798) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 1026919680147488820) (lf 2214797333) (lf 2214797333)) (node (lf 8523341883) (lf 1008905279020580916) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 11812167728) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544365527102) (lf 108861986488346) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100813465) (lf 1035947770123173978) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 8855446063959214129210) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 84671790792716) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 6789194543922755797030) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3408241) (lf 118760544075846) (lf 1187973)) (node (lf 59927477755949) (lf 8412679162496524402732) (lf 59927477755949) (lf 59927477755949)) (node (lf 48934106587159) (lf 1022439170599796748) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057660081) (lf 8559964871516177481748) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 12080021509) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 123159664394326) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 16845586458) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 91269531746326) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576596) (lf 131950321729590) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 8855446060660679245876) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1859644) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 8560118000500578123808) (lf 3178761) (lf 3178761))) (node (node (lf 29140078338083) (lf 1117018059967332359) (lf 29140078338083) (lf 29140078338083)) (node (lf 129756332376260) (lf 1026940568519524430) (lf 129756332376260) (lf 129756332376260)) (node (lf 9150666052579047833768) (lf 9395994636) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277117) (lf 999890383050342438) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7674674293757002055728) (lf 548869)) (node (lf 125905692565667) (lf 1144039658134208517) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332327052) (lf 1080987063388209230) (lf 129756332327052) (lf 129756332327052)) (node (lf 892971) (lf 7674512145478718750734) (lf 892971) (lf 892971))) (node (node (lf 1384593) (lf 3391859) (lf 972891874896052304) (lf 1384593)) (node (lf 97318390292645) (lf 8412697176895033917484) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 1022399588314824718) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 6789122476433113088020) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 1089590) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1022424878290599968) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440295481) (lf 7969822184643240591382) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 139647037456438) (lf 12550627467) (lf 12550627467)) (node (lf 1459205866317692932) (lf 9150611980239078457396) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7674701306558673305632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3342673) (lf 936849882932019256) (lf 1204363)) (node (lf 92370185240710) (lf 119858310889516) (lf 92370185240710) (lf 92370185240710)) (node (lf 62128917192777) (lf 9371954913417183887446) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958059) (lf 8191048001141289992206) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 3473789) (lf 127558247841886) (lf 10403045515)) (node (lf 1369155862660448272) (lf 9372080991117006307372) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 118211661586583) (lf 1022399588717477908) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 96766955749396) (lf 2007219) (lf 2007219))) (node (node (lf 10182836929063844724740) (lf 15033491552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622825) (lf 138553766936676) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 1022431475628900388) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521802424) (lf 114359276273686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214813711) (lf 123154362794062) (lf 2214813711) (lf 2214813711)) (node (lf 127008023060679) (lf 1008926169741606966) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 14496325720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 8191327234213792120864) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3195229) (lf 999903577189630012) (lf 1105927)) (node (lf 11342766245) (lf 9297969755648862617644) (lf 11342766245) (lf 11342766245)) (node (lf 5839151123) (lf 9371972933313251541088) (lf 5839151123) (lf 5839151123)) (node (lf 1974509) (lf 7674638246268285353998) (lf 1974509) (lf 1974509))) (node (node (lf 11611021453) (lf 810742499852582956) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 14630469686) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 1022401787874983958) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566565) (lf 9932865556) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838921751) (lf 17046683653) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 1135006070465806388) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940122) (lf 1044959919260631078) (lf 139653010940122) (lf 139653010940122)) (node (lf 14020088513050675347548) (lf 828746997858500634) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375530511) (lf 1026938371845161046) (lf 6375530511) (lf 6375530511)) (node (lf 7047094345) (lf 1116994970222968890) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755017) (lf 6789041407241773760524) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457325) (lf 855774093315112996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598021) (lf 3424615) (lf 114361960628286) (lf 598021)) (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 14564237461) (lf 1022399588180606988) (lf 14564237461) (lf 14564237461)) (node (lf 17114734831) (lf 118756785979406) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 1026915282100977708) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 138550948364346) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150593986187843141784) (lf 15234940950) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147479) (lf 7674566193072293806102) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 1135006070465789957) (lf 5973155865) (lf 5973155865)) (node (lf 12819308705) (lf 8043744285419708792884) (lf 12819308705) (lf 12819308705)) (node (lf 12986944728738600452128) (lf 1022431476971077688) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1148555360443678942) (lf 122056126218266) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813457) (lf 1144034161046044762) (lf 15100813457) (lf 15100813457)) (node (lf 1794251) (lf 9371972912422530613306) (lf 1794251) (lf 1794251)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227961) (lf 828753594928267302) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 936845484885508144) (lf 155659)) (node (lf 125906229469349) (lf 1144040758250029158) (lf 125906229469349) (lf 125906229469349)) (node (lf 43435743043599) (lf 1080990361923141710) (lf 43435743043599) (lf 43435743043599)) (node (lf 811083) (lf 5903633721598635327502) (lf 811083) (lf 811083))) (node (node (lf 1646761) (lf 3252619) (lf 999913472794525776) (lf 1646761)) (node (lf 130304007577765) (lf 8412724198492798189612) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215052822) (lf 1022407284896333838) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958547) (lf 87970862596116) (lf 958547) (lf 958547))) (node (node (lf 5570224147) (lf 12482723847) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 124805307924512) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 855766396733718550) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 981886983751221386) (lf 1026922978682372154) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15369543875) (lf 9298194940028278063156) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 1044959921408114758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 104464342564896) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3490135) (lf 107764488110136) (lf 1597587)) (node (lf 126455045701766) (lf 131952938975276) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396716473473078722576) (lf 8855446081551400173658) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056363) (lf 7010483402019495477262) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 117659824472116) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 1130493676355878932) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 8560117993903508357140) (lf 2023603) (lf 2023603))) (node (node (lf 1243022086067363844) (lf 15435874309) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638710399003) (lf 138553901154406) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604059) (lf 1044959919126413348) (lf 8523604059) (lf 8523604059)) (node (lf 2056315) (lf 8560289131788860375062) (lf 2056315) (lf 2056315))) (node (node (lf 4228128791) (lf 131948912164869) (lf 4228128791) (lf 4228128791)) (node (lf 8486466154191170060422) (lf 1144037459110920246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 127558583386204) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 8560289137286418513952) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3318163) (lf 999907975236206652) (lf 581639)) (node (lf 11879653541) (lf 1008900880973873196) (lf 11879653541) (lf 11879653541)) (node (lf 1794259) (lf 9372081019704308629600) (lf 1794259) (lf 1794259)) (node (lf 15906676909) (lf 8560117990604973473806) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 94566926106668) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 16107044918) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 1130494776001740822) (lf 16711885015) (lf 16711885015)) (node (lf 16712114405) (lf 693636810013884438) (lf 16712114405) (lf 16712114405))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860077) (lf 8043618184630142189620) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051161) (lf 1022425978875985968) (lf 53332690051161) (lf 53332690051161)) (node (lf 139105000128748) (lf 855768595756974106) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10551960982613844508686) (lf 1135024762902249558) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564270279) (lf 8265105217603160948794) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 7674512144379207122956) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 11006345252) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3260777) (lf 122058542137406) (lf 598057)) (node (lf 837764100167843978) (lf 1035922479140945964) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 118761350267028) (lf 1022408384273760268) (lf 118761350267028) (lf 118761350267028)) (node (lf 62129454063665) (lf 122055320911886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 1080958477629521964) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 15033172046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278171) (lf 1022413882771505178) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800631) (lf 8560009908611962896406) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 117656804573238) (lf 14563877015) (lf 14563877015)) (node (lf 12752191664) (lf 9371909858729212428340) (lf 12752191664) (lf 12752191664)) (node (lf 123710025113761) (lf 15235219512) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162371) (lf 90170691190816) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 14027415749) (lf 9372080998813587701818) (lf 14027415749) (lf 14027415749)) (node (lf 136904835899561) (lf 96766418878476) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 11140562982) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 107763951239216) (lf 548883)) (node (lf 8412526037914533249156) (lf 1144050653250650119) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100948774286038799349235726) (lf 1135043453861691470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958125) (lf 7305586271203111387150) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3449251) (lf 127557308317776) (lf 1812045835)) (node (lf 1062946280693907620) (lf 9371954890327439704108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748119) (lf 1022425976594284558) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 90169885884436) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1105998) (lf 14161191059) (lf 14161191059)) (node (lf 94300641405253634983526424) (lf 126458870415456) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338139) (lf 10738425888) (lf 6510338139) (lf 6510338139)) (node (lf 136905775456441) (lf 10066821142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805747853) (lf 1135009369605242938) (lf 10805747853) (lf 10805747853)) (node (lf 1876165) (lf 9372080995515052818484) (lf 1876165) (lf 1876165)) (node (lf 9003074085041039229124) (lf 124808529150032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 7674737335355692335136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3293529) (lf 118759604551736) (lf 106501)) (node (lf 3825541159) (lf 810742494550982700) (lf 3825541159) (lf 3825541159)) (node (lf 15101206673) (lf 9298185953719744233562) (lf 15101206673) (lf 15101206673)) (node (lf 7584194661) (lf 87970459942926) (lf 7584194661) (lf 7584194661))) (node (node (lf 1206973497100812292) (lf 3506559) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 124804502355988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 9932603412) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 16107217008) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 139654083887216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523604047) (lf 124805710315558) (lf 8523604047) (lf 8523604047)) (node (lf 1007675) (lf 7010483408616565243930) (lf 1007675) (lf 1007675))) (node (node (lf 6375858209) (lf 136348502523982) (lf 6375858209) (lf 6375858209)) (node (lf 4899528773) (lf 1144040757645852726) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 14898978910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3490145) (lf 14496235580) (lf 1630343)) (node (lf 15637815465) (lf 837764093925867564) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 9298276031209849946212) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 999877188910546958) (lf 1957999) (lf 1957999))) (node (node (lf 9597698182) (lf 981879285692973100) (lf 9597698182) (lf 9597698182)) (node (lf 33538661720085) (lf 12482887738) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 1022425977131155478) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072821) (lf 84672461881366) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 1026919677798285317) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1044959919931719728) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529118) (lf 10335256602) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509830161) (lf 1008926172358901850) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 9150566947541339553850) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 6124994649384040972300) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473717) (lf 11006607396) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3457387) (lf 122058944790596) (lf 1253511)) (node (lf 33538393350181) (lf 1144008871808450604) (lf 33538393350181) (lf 33538393350181)) (node (lf 134154915709076) (lf 1022431474018287628) (lf 134154915709076) (lf 134154915709076)) (node (lf 132507192074417) (lf 6789077440436839301140) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 1135001672419213319) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 16643981390) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584816600607743361050) (lf 124804905271322) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114800375) (lf 90170020102166) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 125351036895237) (lf 12416458905) (lf 12416458905)) (node (lf 12349472928) (lf 9371927873127721943092) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976446263456) (lf 124809468690492) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3416479) (lf 96767761055776) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 1080989263955099748) (lf 12013887651) (lf 12013887651)) (node (lf 14027366541) (lf 1135024762163740750) (lf 14027366541) (lf 14027366541)) (node (lf 9150666052579048063144) (lf 9395732492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 8560226090190170095654) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 11811913776) (lf 1335429)) (node (lf 10846928731713944436742) (lf 11543167020) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 53331750412361) (lf 9298140915524447191126) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941675) (lf 82472901722126) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 3375485) (lf 122060286967896) (lf 9597722763)) (node (lf 1062946280693858444) (lf 9298194935630231552044) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415303) (lf 1022439170734014478) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 14630469637) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 139653010145376) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 1022418281489170468) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905641107641) (lf 891795195766030358) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10738679948) (lf 117656804573262) (lf 10738679948) (lf 10738679948)) (node (lf 56630687948871) (lf 123151745400886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 16846028880) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 8191291205416773091360) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3440987) (lf 122058139484216) (lf 1155205)) (node (lf 7046766629) (lf 8264952087519248678956) (lf 7046766629) (lf 7046766629)) (node (lf 1080987069898621072) (lf 9372081016405773746266) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315693613) (lf 90169483231246) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155211) (lf 9060335621) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 139650057355316) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 1022439171136667668) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 8560226080294565445652) (lf 2007157) (lf 2007157))) (node (node (lf 1482901) (lf 16644104312) (lf 1482901) (lf 1482901)) (node (lf 105015911211163) (lf 837768490630168628) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 1022435873809694758) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056379) (lf 90170288537626) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 981902375571374166) (lf 4228079631) (lf 4228079631)) (node (lf 5436416069) (lf 981886979388588090) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 16846225512) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227943) (lf 828752495416639524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598023) (lf 3424613) (lf 8560181067388035842110) (lf 598023)) (node (lf 3959791659) (lf 8412553061706957799468) (lf 3959791659) (lf 3959791659)) (node (lf 14564352197) (lf 9298276032309361573990) (lf 14564352197) (lf 14564352197)) (node (lf 8523735143) (lf 107761669537806) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 1008900883591462956) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 125356808634426) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885001) (lf 124804636835862) (lf 16711885001) (lf 16711885001)) (node (lf 2007221) (lf 720658407778156566) (lf 2007221) (lf 2007221))) (node (node (lf 3825410069) (lf 1035926879402246196) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 1026919677798498356) (lf 8523341879) (lf 8523341879)) (node (lf 53332555735073) (lf 101161714024504) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457101795695841518534718) (lf 114359544709146) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1319057) (lf 1117012562409111557) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 87970325725196) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 7674638259462424887334) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1253509) (lf 3441009) (lf 999907975236386886) (lf 1253509)) (node (lf 33538124849165) (lf 8855401020266358947884) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775721031) (lf 1044959917515800588) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506789224625) (lf 82473304375316) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 12080685108) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 1022407286104293408) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783959) (lf 7674638250666331865110) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 136348368306230) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 2056252) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 101165807632416) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1117018060974129252) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362766885004) (lf 1080983764853276750) (lf 114362766885004) (lf 114362766885004)) (node (lf 9150666052578913616040) (lf 122055186694156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309885) (lf 11140825126) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 8191183127821809025072) (lf 90119)) (node (lf 125906229436579) (lf 1144039658604183652) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232238784583) (lf 1135030259721961550) (lf 52232238784583) (lf 52232238784583)) (node (lf 909411) (lf 666610816350584846) (lf 909411) (lf 909411))) (node (node (lf 1646737) (lf 3424627) (lf 8191327260602071187536) (lf 1646737)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426780905495) (lf 1130485979371716622) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 720657308266528788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812111379) (lf 1105974) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (node (lf 191321466445914) (lf 1022425977802244128) (lf 191321466445914) (lf 191321466445914)) (node (lf 66528305946681) (lf 8191183113528157863958) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 102263641718842) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 9298185932829023305780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 7969849211738563002400) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3408215) (lf 101161244262456) (lf 1335435)) (node (lf 1035920284480454790) (lf 123156845821996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192721) (lf 8855473100950141190230) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859787) (lf 84671925010446) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 12080037940) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653068487) (lf 1022401787740766228) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 828743699323617300) (lf 2056439) (lf 2056439))) (node (node (lf 1243006692703223812) (lf 15301640197) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 139653278580836) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 1022435873675477028) (lf 6376087639) (lf 6376087639)) (node (lf 9187586568371679461560) (lf 118757322850326) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128795) (lf 125351037091845) (lf 4228128795) (lf 4228128795)) (node (lf 127008023044291) (lf 1135026961187029046) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 15235481688) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490079) (lf 118757993938976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3244381) (lf 1044939574134423612) (lf 122887)) (node (lf 11879653543) (lf 9371756731943835041836) (lf 11879653543) (lf 11879653543)) (node (lf 6107586627) (lf 8855473106447699329120) (lf 6107586627) (lf 6107586627)) (node (lf 16175177901) (lf 8191147080333092323342) (lf 16175177901) (lf 16175177901))) (node (node (lf 1417357) (lf 810742494416699399) (lf 1417357) (lf 1417357)) (node (lf 12550824083) (lf 15033172022) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 1022405086409916438) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389566517) (lf 122055723565076) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227823600260169882) (lf 1144013269854765108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010940118) (lf 15235072038) (lf 139653010940118) (lf 139653010940118)) (node (lf 14020088513050675347516) (lf 8191183115727181119514) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375858199) (lf 1035945571099918422) (lf 6375858199) (lf 6375858199)) (node (lf 7047159881) (lf 1135009369000886330) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 639588116927201292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 936838887815741476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3457383) (lf 972881979291402302) (lf 335889)) (node (lf 11611234443) (lf 981879282807193644) (lf 11611234443) (lf 11611234443)) (node (lf 16443449493) (lf 1022401787203895308) (lf 16443449493) (lf 16443449493)) (node (lf 17114718439) (lf 999877188910809102) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 1035922481355735084) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 139650460008506) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 16845553686) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 7969714098252183502870) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 1135006071204577332) (lf 10268893333) (lf 10268893333)) (node (lf 12819243169) (lf 8265105214304626065460) (lf 12819243169) (lf 12819243169)) (node (lf 12986944728738332016672) (lf 124806918537272) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1148555360443678910) (lf 127553684439066) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1335331) (lf 1144034161180262490) (lf 1335331) (lf 1335331)) (node (lf 1663115) (lf 9372026955618059157562) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 91268860657676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277113) (lf 8560118003799113007142) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 999895880608219184) (lf 286731)) (node (lf 125906229502117) (lf 1135039056553410672) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232104501263) (lf 1135033558256894030) (lf 52232104501263) (lf 52232104501263)) (node (lf 811051) (lf 6493929531958414721038) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 3375481) (lf 1044949469739319376) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038389123694614) (lf 1022408384407977998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958515) (lf 7231862348601457147924) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 1022439171941974048) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466033208) (lf 882787994900594710) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797013) (lf 1035930177937129530) (lf 10805797013) (lf 10805797013)) (node (lf 15369543875) (lf 9150666023434607001652) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132901) (lf 15235334214) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 7674728328156437577760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3211609) (lf 108863999754296) (lf 1597603)) (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 15101206729) (lf 9298167939321234718810) (lf 15101206729) (lf 15101206729)) (node (lf 1663147) (lf 720654011879129102) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 119858847760436) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 1022408384810631188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 101165002326036) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 15436128358) (lf 10268876947) (lf 10268876947)) (node (lf 33539064422427) (lf 139653412798566) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364418639) (lf 15235055652) (lf 69825364418639) (lf 69825364418639)) (node (lf 1024123) (lf 122055857782806) (lf 1024123) (lf 1024123))) (node (node (lf 6375612439) (lf 136347495546885) (lf 6375612439) (lf 6375612439)) (node (lf 1035945575462789254) (lf 1144039658134208566) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805189808295) (lf 1859676) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277089) (lf 122056528871456) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3375457) (lf 13288128572) (lf 1171591)) (node (lf 12416524453) (lf 1035922479140749356) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 9298194966416557129828) (lf 1728707) (lf 1728707)) (node (lf 2072813) (lf 101164599672846) (lf 2072813) (lf 2072813))) (node (node (lf 79174434898054) (lf 94567060324396) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286613) (lf 16643981366) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 1022413882503069718) (lf 14564384921) (lf 14564384921)) (node (lf 2040053) (lf 7010456384819777716246) (lf 2040053) (lf 2040053))) (node (node (lf 117657945956486) (lf 98965106835508) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570810925) (lf 8264979113515059462196) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 1022431476434206768) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980590828) (lf 882790193923850266) (lf 16980590828) (lf 16980590828))) (node (node (lf 10551960982613441822734) (lf 1144031962022789206) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 15638012103) (lf 8855401027962940342330) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 81373255860236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 104464611000356) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 127556100358206) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1080958476085739564) (lf 1417261) (lf 1417261)) (node (lf 134154915823764) (lf 1022413881831981068) (lf 134154915823764) (lf 134154915823764)) (node (lf 13577312605488510992464) (lf 127552879132686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 1116987274514333740) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 15301640270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961290) (lf 124804905009178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 87970996813846) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 119855827861558) (lf 10805780629) (lf 10805780629)) (node (lf 12752191648) (lf 8265123228703135580212) (lf 12752191648) (lf 12752191648)) (node (lf 123709622460577) (lf 16845832248) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 8560036935707285307424) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 1144037459580928096) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 981902372551442510) (lf 14027415693) (lf 14027415693)) (node (lf 136905372803273) (lf 828739301277106188) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440955) (lf 104464745218086) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 108863462883376) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1144052852743716988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929465358) (lf 1144052852273938510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 675618015605342222) (lf 1941731) (lf 1941731))) (node (node (lf 2885787659) (lf 3473785) (lf 999917870841036888) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 8855464070661142249516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881991) (lf 1022431474152505358) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 8560036929110215540756) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289750265880) (lf 131956428636256) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 16845635616) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775325369) (lf 8191210135125922136086) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87971266199692) (lf 1135009369739460666) (lf 87971266199692) (lf 87971266199692)) (node (lf 1630279) (lf 1008908577555300406) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1022439175163199568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 108862389141536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 172037) (lf 3342681) (lf 999900278654992440) (lf 172037)) (node (lf 7046766631) (lf 810742496161595436) (lf 7046766631) (lf 7046766631)) (node (lf 16174948497) (lf 9298239996915272777818) (lf 16174948497) (lf 16174948497)) (node (lf 8389533805) (lf 6493992582353198022670) (lf 8389533805) (lf 8389533805))) (node (node (lf 1206988890263601156) (lf 3539327) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 1022425976996937748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 104463537258516) (lf 1859763) (lf 1859763))) (node (node (lf 12147957909) (lf 16107044871) (lf 12147957909) (lf 12147957909)) (node (lf 94905178115550791936065562) (lf 138555109113976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025195735) (lf 1022425978204897318) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072827) (lf 720660608948895770) (lf 2072827) (lf 2072827))) (node (node (lf 1812127759) (lf 138547525812302) (lf 1812127759) (lf 1812127759)) (node (lf 5436416071) (lf 1135043453861691446) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 15235530846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 6789194542823244169252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 139271) (lf 3514795) (lf 753724) (lf 139271)) (node (lf 15637881001) (lf 7896044227642150830124) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 9529950222) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 1008900880973791237) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 117660227125306) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272265) (lf 1130512368188047382) (lf 15101272265) (lf 15101272265)) (node (lf 16980549813) (lf 6051252714582900473878) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 4228341815) (lf 9371783757939645825076) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 11811971120) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902529086) (lf 8191210137324945391642) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 1026940570734198874) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564335817) (lf 9298140900131284402234) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 8191029985643268849676) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 122056797306916) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384583) (lf 3285391) (lf 127556503011396) (lf 1384583)) (node (lf 26941055082509) (lf 8043744281021662281772) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 675621311992741908) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 1135001673158066220) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 16912449614) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825607806998102042) (lf 1044959918455324698) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 747680005542428694) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 126452897726518) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 8412724202890844700724) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 127558583386172) (lf 123709555343520) (lf 123709555343520)) (node (lf 3514795) (lf 828750296393383968) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 1117018059967332357) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513037) (lf 1144031961552699470) (lf 15906513037) (lf 15906513037)) (node (lf 8855486620552901755048) (lf 104463000387596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195197) (lf 114360350015526) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 122057602613296) (lf 1138823)) (node (lf 10847144904496058220550) (lf 102266124582956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62128917192783) (lf 9371927891819419615318) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958115) (lf 5903651735997144842254) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 3391869) (lf 127557845188696) (lf 10403029131)) (node (lf 1450033) (lf 9298239971626505338924) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 7969786154746709934100) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 14630821978) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 126459138850916) (lf 16711622837) (lf 16711622837)) (node (lf 6510338127) (lf 124805576097828) (lf 6510338127) (lf 6510338127)) (node (lf 136904835801273) (lf 8560181045397803286550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10335977612) (lf 119855693643854) (lf 10335977612) (lf 10335977612)) (node (lf 98530627489893313900199942) (lf 138546787237942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 124809066020952) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 8560226086891635212320) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3473755) (lf 127555697705016) (lf 1220741)) (node (lf 3825606697) (lf 8412526040109193527340) (lf 3825606697) (lf 3825606697)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 8389500973) (lf 747675609643401230) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 11543814188) (lf 11610988683) (lf 11610988683)) (node (lf 12550840499) (lf 12482723894) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1044959918052671508) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 114359142055956) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 981883680853508148) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144037465621479638) (lf 124805710577702) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072701) (lf 8191102050933888303130) (lf 2072701) (lf 2072701))) (node (node (lf 6375563279) (lf 1008923973201428566) (lf 6375563279) (lf 6375563279)) (node (lf 5973286981) (lf 1008908577555464250) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 5460875833932270125068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260711) (lf 7674674287159932289060) (lf 3260711) (lf 3260711)))) (node (node (node (lf 139269) (lf 3457381) (lf 108864402407486) (lf 139269)) (node (lf 3959775267) (lf 8855274919476792344620) (lf 3959775267) (lf 3959775267)) (node (lf 14564352149) (lf 9372063008604333998182) (lf 14564352149) (lf 14564352149)) (node (lf 7449927759) (lf 8560181040999756775438) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 1026915279751708677) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 126456320278586) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711884953) (lf 1022439171270885398) (lf 16711884953) (lf 16711884953)) (node (lf 2023543) (lf 7010483406417541988374) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 1080962874132037637) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 1080962874132250676) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 124806918275128) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310388927) (lf 118757591285786) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15100813457) (lf 1117012563281772634) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 9371954898024021098554) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404841) (lf 6789140486433576091660) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 8191147093527231856678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3457393) (lf 13288308806) (lf 1384581)) (node (lf 59927477723173) (lf 9298122878036193493036) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232775720983) (lf 15234859020) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587536) (lf 693635710502256660) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 12080021511) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 136353804124246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868826) (lf 1022408385615937568) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577781975) (lf 8191147084731138834454) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 138546787041287) (lf 6107389979) (lf 6107389979)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 16845881406) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 855771894291857440) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 1135032458745249797) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062963874826322060) (lf 1117012562409111630) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 909421) (lf 127552744914956) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 122056931524646) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 8560118009296671146032) (lf 155655)) (node (lf 99517413531813) (lf 1117019160485757030) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535523106831) (lf 1144037459110920270) (lf 44535523106831) (lf 44535523106831)) (node (lf 909387) (lf 81373390077966) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3473779) (lf 8560262142076933308496) (lf 1384601)) (node (lf 95119232770189) (lf 9298140892434703007788) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1022401787338113038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085497268139327664) (lf 7674566191972782178324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5570207763) (lf 12482723845) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 126458467762266) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846489067610) (lf 1022431475360464928) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 66527500640313) (lf 8560117995003019984918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 1008908580172857402) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259681832964) (lf 8855473082258443518004) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 107598678076773038304280644) (lf 124807858061382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 855771896305139744) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3424599) (lf 12348522552) (lf 1597579)) (node (lf 1035920284480454790) (lf 125355869110316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396644407632502259728) (lf 9372026971011221946454) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859755) (lf 6493974567954688507918) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 102266661453876) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 1022405086275698708) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 7674674278363839266836) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 131956831289446) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364451407) (lf 124805576359972) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531562716496056) (lf 999881586957320214) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612443) (lf 125353386082382) (lf 6375612443) (lf 6375612443)) (node (lf 963880284776317062) (lf 1080987063388209206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407277777095) (lf 16846094424) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178785) (lf 999887084515459104) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3277149) (lf 12751192124) (lf 188423)) (node (lf 12416524455) (lf 837764092583657516) (lf 12416524455) (lf 12416524455)) (node (lf 6107586579) (lf 9298240000213807661152) (lf 6107586579) (lf 6107586579)) (node (lf 16980484325) (lf 96766553096206) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 94567060127788) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 15301640246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272279) (lf 1022407285433204758) (lf 15101272279) (lf 15101272279)) (node (lf 7852564533) (lf 127553281785876) (lf 7852564533) (lf 7852564533))) (node (node (lf 83573018345606) (lf 17046757502) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064504365) (lf 837768491972378676) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 16845684774) (lf 139652943790294) (lf 139652943790294)) (node (lf 14020088513050138345532) (lf 8560117997202043240474) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6375858191) (lf 1117010363385823237) (lf 6375858191) (lf 6375858191)) (node (lf 13490512069) (lf 1144016568389845050) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 78074720927756) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244337) (lf 90166127984676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3506535) (lf 118760007204926) (lf 598033)) (node (lf 12550758563) (lf 1008900880974069804) (lf 12550758563) (lf 12550758563)) (node (lf 16443285653) (lf 1022405085738827788) (lf 16443285653) (lf 16443285653)) (node (lf 139654084813030) (lf 9530212366) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 5436088337) (lf 1080958476085460997) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 14362001486) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52233044189267) (lf 1022405086678351898) (lf 52233044189267) (lf 52233044189267)) (node (lf 8523800679) (lf 720658409925640214) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 102263507337270) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 8855401024664405458996) (lf 12416589985) (lf 12416589985)) (node (lf 123710025179345) (lf 1130525564609478712) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443547838) (lf 6789140497428692369440) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2617548835) (lf 1026943869269082208) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 9298276008120105762874) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388457) (lf 6789194529629104635916) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309881) (lf 101166210285606) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 11811651632) (lf 548875)) (node (lf 6641602578041397330052) (lf 1135043454465704056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 61028197523471) (lf 1135039055815114830) (lf 61028197523471) (lf 61028197523471)) (node (lf 614443) (lf 675618013457858574) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 3408249) (lf 13959397456) (lf 1138699)) (node (lf 130303739076749) (lf 8855446056262632734764) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110882003) (lf 1130494775464869902) (lf 122610110882003) (lf 122610110882003)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 638981) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 139652607492186) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034767) (lf 1044959918857977888) (lf 53332690034767) (lf 53332690034767)) (node (lf 113643491687329514818043960) (lf 891795194289553430) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805797005) (lf 1080966174210916410) (lf 10805797005) (lf 10805797005)) (node (lf 1646789) (lf 9372026952319524274228) (lf 1646789) (lf 1646789)) (node (lf 134705812644005) (lf 16845946950) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 8560172043696106668064) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 8560226100085774745656) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 16174948553) (lf 9371954915616207143002) (lf 16174948553) (lf 16174948553)) (node (lf 9224444023323630321834) (lf 8191075022739054264334) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 123157382692916) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 1022413882368851988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 936830091722719252) (lf 2056403) (lf 2056403))) (node (node (lf 12147925139) (lf 15436144742) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 136355548954736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376054863) (lf 16845668388) (lf 6376054863) (lf 6376054863)) (node (lf 1040507) (lf 127553416003606) (lf 1040507) (lf 1040507))) (node (node (lf 4228128783) (lf 136348368306254) (lf 4228128783) (lf 4228128783)) (node (lf 1035945575395639430) (lf 1117019159478976566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 2056284) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 127554087092256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3408225) (lf 999913472794427452) (lf 1237127)) (node (lf 15637749925) (lf 1135001672419295276) (lf 15637749925) (lf 15637749925)) (node (lf 1728659) (lf 9371981942711529554020) (lf 1728659) (lf 1728659)) (node (lf 16980484269) (lf 882783596854083598) (lf 16980484269) (lf 16980484269))) (node (node (lf 79174434898054) (lf 963864884028997637) (lf 79174434898054) (lf 79174434898054)) (node (lf 64325524332597) (lf 16912449590) (lf 64325524332597) (lf 64325524332597)) (node (lf 136904298930391) (lf 1022418280549646358) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114357) (lf 693636812161368086) (lf 16712114357) (lf 16712114357))) (node (node (lf 117657878806662) (lf 963869285364187188) (lf 117657878806662) (lf 117657878806662)) (node (lf 1423171021246464044) (lf 8412553066105004310580) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690051105) (lf 1022435874480783408) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105000128748) (lf 891797393312808986) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1318945) (lf 1144031962157006934) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 9298122885732774887482) (lf 14027399365) (lf 14027399365)) (node (lf 108807751456828358694338600) (lf 5903633720499123699724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 114360215797796) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1106053) (lf 3359083) (lf 108864805060676) (lf 1106053)) (node (lf 33538393350187) (lf 1116987273641574444) (lf 33538393350187) (lf 33538393350187)) (node (lf 1098997070428668052) (lf 1022418279878557708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 1116987274648551468) (lf 11879456911) (lf 11879456911)) (node (lf 1098977826827436180) (lf 15435874382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357961242) (lf 1022425977399590938) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 6789140491931134230550) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 123151745204231) (lf 12416393365) (lf 12416393365)) (node (lf 12752126112) (lf 8855419039062914973748) (lf 12752126112) (lf 12752126112)) (node (lf 123709958062240) (lf 124807857881148) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227907) (lf 91270202834976) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 13624713357) (lf 1008923970718318670) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803241) (lf 101164465455116) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473723) (lf 8560181054193896308774) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 114361021104176) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1144052852877934716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100949364644899552838074382) (lf 8265123247394833252438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056429) (lf 8191029986742780477454) (lf 2056429) (lf 2056429))) (node (node (lf 5033271307) (lf 3187075) (lf 1044953867785830488) (lf 5033271307)) (node (lf 1062946280693907596) (lf 9298185928430976794668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653084887) (lf 1022435872199081998) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 91269397528596) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 14362386518) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289616048152) (lf 136354475212896) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 1022408385884373028) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238745) (lf 104463671476246) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87971266199692) (lf 117653516173317) (lf 87971266199692) (lf 87971266199692)) (node (lf 47834058006599) (lf 1135009369000722486) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003056068993060733092) (lf 1044959922079203408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 7969930276531855818784) (lf 3227925) (lf 3227925)))) (node (node (node (lf 303109) (lf 3359067) (lf 1044936275599786040) (lf 303109)) (node (lf 3288670245) (lf 7896017206044386557996) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353737) (lf 9372026973210245202010) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 738668408241160206) (lf 7584194605) (lf 7584194605))) (node (node (lf 1206988890464952324) (lf 1105925) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1022431474555158548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 107762072190996) (lf 1728691) (lf 1728691))) (node (node (lf 1253525) (lf 16107233392) (lf 1253525) (lf 1253525)) (node (lf 94905178124557991190806554) (lf 139654620758136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862875) (lf 1130512369261789222) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089211) (lf 8191075029336124031002) (lf 2089211) (lf 2089211))) (node (node (lf 4228079639) (lf 139647037456462) (lf 4228079639) (lf 4228079639)) (node (lf 5973286983) (lf 1144050653250650166) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 16846143582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 8191147092427720228900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204807) (lf 3375461) (lf 14898937916) (lf 204807)) (node (lf 8560118009301034123428) (lf 8043618180232095678508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698569923) (lf 9372081021903331885156) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 8191210130727875624974) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 1008900883457245228) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 119859250413626) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950553) (lf 1022431474689376278) (lf 16711950553) (lf 16711950553)) (node (lf 2007269) (lf 6493974572352735019030) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 981883680853704756) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 15235153968) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902398014) (lf 104463939911706) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1319065) (lf 1026940570868416602) (lf 1319065) (lf 1319065)) (node (lf 15638077641) (lf 8412724206189379584058) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 82472767504396) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408183) (lf 127554355527716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3375473) (lf 114362497499206) (lf 1646727)) (node (lf 33538393350157) (lf 8265105209906579554348) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106587207) (lf 124803965747212) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856689) (lf 7674521155976508391444) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 1144008872278605868) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 17046683726) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 15234973722) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130775) (lf 7674593214670058078230) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 131948911968261) (lf 14564139161) (lf 14564139161)) (node (lf 5570601027) (lf 8486511179185817124916) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 811068) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 7969822190140798730272) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1117018060839911524) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 1008926169741606990) (lf 15906414733) (lf 15906414733)) (node (lf 9150634525732254580904) (lf 114358605185036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244349) (lf 118758396592166) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 127555160834096) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 11543363628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412305) (lf 8855446079352376918102) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056431) (lf 7010456380421731205134) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 3416479) (lf 14898937948) (lf 11476770955)) (node (lf 62125695672337) (lf 9372026947921477763116) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 15234875406) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 792714904452071444) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 131956697071716) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620447) (lf 137999715631140) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933528) (lf 108861718052886) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10738630796) (lf 119855827861582) (lf 10738630796) (lf 10738630796)) (node (lf 98531217821732469624815622) (lf 1008923970718318646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 1022439175700070488) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162391) (lf 114359947362336) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3490139) (lf 936853181466918972) (lf 1351813)) (node (lf 7046832169) (lf 8486313016404165951532) (lf 7046832169) (lf 7046832169)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 91268994875406) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 11543830572) (lf 11611021453) (lf 11611021453)) (node (lf 12148170915) (lf 639030) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 15234924564) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121131109) (lf 118757188632596) (lf 8121131109) (lf 8121131109))) (node (node (lf 3691192343) (lf 16912523388) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 1008905279020384308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123160269373654) (lf 1022439172344627238) (lf 123160269373654) (lf 123160269373654)) (node (lf 68727329235005) (lf 91269800181786) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6375858203) (lf 1008923973335646294) (lf 6375858203) (lf 6375858203)) (node (lf 7047028805) (lf 1026922976333381690) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 6051171644292049518604) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309863) (lf 828752497564123172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204805) (lf 3359079) (lf 7969930293024530235454) (lf 204805)) (node (lf 3959775243) (lf 9150422824656682041388) (lf 3959775243) (lf 3959775243)) (node (lf 14161584277) (lf 1022395190134030348) (lf 14161584277) (lf 14161584277)) (node (lf 8523735119) (lf 108861181181966) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 1026915281966759980) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (node (lf 136904298930377) (lf 1130525562327777302) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523817079) (lf 7231844335302459260950) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 1116991672560844852) (lf 3825475609) (lf 3825475609)) (node (lf 17047216314) (lf 1135006070466002996) (lf 17047216314) (lf 17047216314)) (node (lf 12986944728738600517712) (lf 1022425979412856888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310257855) (lf 999883785980575770) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1843361) (lf 1117012563415990362) (lf 1843361) (lf 1843361)) (node (lf 6107521091) (lf 8855464078357723643962) (lf 6107521091) (lf 6107521091)) (node (lf 136904835915977) (lf 7231862344203410636812) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178809) (lf 8560081975002093977638) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646725) (lf 3482023) (lf 122059079008326) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 9371909854331165917228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 16845471756) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 84672327663636) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7674638256168252850316) (lf 12080701492) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 1022413883174158368) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1144050661371723990) (lf 96767089967126) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12550627475) (lf 138547525812278) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 8486529193584326639668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 15235317828) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 999887084515196960) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 1135032459349426276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756332376204) (lf 1135026961187029070) (lf 129756332376204) (lf 129756332376204)) (node (lf 893027) (lf 6493920524759159963662) (lf 893027) (lf 893027)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p32842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c18e895914b62d3a4acc34923ad255618e895921ea26241a4895492b3262c1a4895893ff27fc50091db886a02328ecc0fb01191ac68ea86a50d3a1c842f785ed0d6147464ff8a0123751ac66b68d7b23a21ac41a38349059a2a5c8ec8cc0a3a3187c39d898b131247448ee808c8d631ac4315861f0d3a475c175803d23b6280404691bb23bb1a0c07d8372a3b70d2c01e91d911c602348dd81db06e5476631582ab06e6064c14b51d792b22e144aa834b011a46ec51e80bf052d475635886a50e761a748e985e31af60c943918d6d02ea05c41758cc1059a2e145a7837306960aac51e51d38d4a1a7438f81770e41296e1a68a5a93af0e6c4d349d593ae275404649e793ce27a404651d1931626248dd51cfa3461f4a3bfc77f024a21d43cc51cd898a44ce03691331061471e8e3877ca3970f040b0855d098a10ac8e4c82f238f222c40f47b391161eca8e2c0f10119470e45891a3232547060bb808ca37f133c25851bd8a4e2fca8ddc2af055a02328dcc25b06960cca3f9c3330fe613d2239c23703f911ae23586a108e546de8cb85010c5e116422b8265236b098401751b386fa0de423451b1858a0b0c1f047f38fe61ffc42051af8e6e1be43328764a35b1ccc1ab8852a32b1bc48ca50ab8e7242aa19ec33d0ec9209e4498826a357112c27d51a990aa206a8d3c0fd011946963ff87f2a34721fc43251418e660d5c8a047e98e660ae41aa832e8eab22a43f4872f0eaa1a4419751a1a1da226a8cfc43f0a1a13b28cec73302fa144c278519b8736363240ac89b115620528ccc6e70cb61d4a8cbc6250d6614028cac1430601464e1cd85a2a2af1ddc8ab51918d460b0c234918f871200ba8c6c0ef019d1d2e320874aa2bf131c2a350a787a602321a1c73b0be60d0c85382c3058a457a8c5d13300d917ce39d862d04ce09a42f951898f561f8e44587e2a30f093c2fc518586c615ba8c1c8330fcf212c3f35181887e12228b9c4c722e545fe0ef917d898e15ba8bdc6430cf90cf6355833c90e7195c3a9461190e618428bcc6630ec5429637d8762913b1cec27f84fd0c5a42923b9c773113945de06281df033545d61c983f8a2e7112425850c58ca243128b8c263218920de4558836a2af1cc427884ef0c0e455a3acc72f0eb145be32f8758a2db198c3b448538dd61d5a3bbc72d115222b43bb8773113620e48b647758eea214a8b6c4f109de18043458742a2d704540a743418e760d0225ac44d089e00ba257c4b50d5212ba8b4c72f0dce196c3aa42258afa1604112486f8eee21bc30851678c22226c455886e907f1dd441f51658e760d0a8adc73b22b5458e293872f22c61d0c44d8777106e22a486e51638a4e0f7432f872f0d121a2c3a990e709d9458644f8838a2bf0fa41f3802e87c30f941f0802ea1cf439c41c515d8ca2450a8adc17f068545668a388aea2af1a3c3a951558afe160401751538dd214b43a95151913a227c43c514fa16221da8a6c65722971cbc3aa51178af6192c88b5149a27222a28a3c89310c54516311861f067921c643886109053219443f8828a287031414c514185720cba89fc16b028d1d4e3978752a27b188c30990c4a27720dc89cc8ab1135052606980d1004602040a4513780a2088a89ac31500da1f94899c8750efd44c61bc83a88b5301442d4822485e300fc12181e904250b9e17386a305e144be0288245044544b63ca912b91321ea2894c45109f9044e08981110d7101860328061012602c2893c2bd0679449624784970d71448e01e816f011944860f48210a23b1b6c175511b80a644727cec34b0fd53e3e88d8f8f07763e7288fc6490c8617d288ec37b074d446e1e183bf1f1944661e383c907f1445e39d82630c5d443e028910ea22b0144123808c9d0b06447424001801a000411c81fca22713e4317511187c618ba887c227005a0eaa886c3c90875442e02983cd011944267d7866b1f3d441e1b08f72a20b15f439b86f90d71440e0c682eea203064c17750ff86c60d9c80847b191321ec287dc24321f543f61b18feca1f701440f48226a1f3014412282289017225c40550f7885a0232368c72d0fd21fc43bb8775113620fc27784f10d1618043a446478e6a191c368874aa1eb0c8c192808ca1e71cbc375835b0eb543c61eb808ca1df221444987eca1db22ac3f450eb8e5e0ae43758337219e1d52874d0d70abd439e3b988aca17b1cec85e50c98aee1b1c31d90c8a1cb0af417750e38af6164a870c44b218f1ce486350df8276066286ec72f0cbe0f743a9868f09d9436e18e82eaa1b305f419b50d7a162213286ac143039142de36490b6a1a7075c103808ca1a308342bd83930b31432e362863d069a1d12861c72f21a11fae39790cb0eee226c86187eb0ee622b4868c7570eb21a242fe8744a1870cc434690c2a19f22b4866c89f0fd5432e39787e911520cc434887568e9f1cd43a750c983f6162a863c3e30a0143160628296a16f1cd485b50c38666180c3a250c18e760cf285fc72f106e20e43bb8773113622b43a185fd0ea542f613183408e9b1cd43a650b98e6a42e285dc543096142e632690aaa16f19343a750b58c2222b4438c89f10e142ce398817d066542c645588a8a15f0c74856c13b05d542ae369874ea1531dd445950a78a02429635b83428be7140422b8459005d17c62f8808b0be5) (ReplayFast.packedGroup 6 0x1b3426d871e844742c442b406f807a00fc8e388fb0082164c493862b127e22a4037891703f63eec484894506b22482037c8fb0082164c493893f0c5622a44618903122e0ad4362806f00fa006c11191e706a61cb401e80410aee2424496825b065e1bbc3f68893110a476a4a5c6210801230e01d803f23ba230c4a5834d11911d563968754a1cb056c89a4917807600fc8ee88bc9153439401f803b23de01042c988a91f76240c48b88bd128a23ec49381fb056a1b14375806f00fa006c111803f124247cc16a82f51f6547ce2bb872d007a01043ea87ff1112476a490c03f1f9922a601f803b23de240c4548917917a0d3447d48a98082164c493807d003601bc03d803f007647bc11191e706ba251400c8147117a23ec0fd892d056a1bac1a9803f0cb622a437b891702863bc2454c6c30c7215dc39686cd237e22ac44088a90d321d6c21e850b0a6224828dfc57710ae1f342c482d50b720c0c39049218a3e245c8df8920a3e31b0c31c87458e5a1d128f3c57d23cd47be155826305293eee3798d408fb31bc40a188930fb20bfa7d8cfbb1de20be47d847c390fe1f0a8f6cfcb1d660b4481351eb807601042188402a3d30c0c17350e5807a00fc36790e4a3cf176437a8964a3cb176489cc6610cfd1d563a291390ea9206643f8818a3c7148c3a9449189221ae28f0c62d0801477e16386b8a3bb0aac14d485d807a00fc87247d385aa217443f87d2a3b71a6421e86cd08e1471e18e82e6a2c7188c3414d81912610f46c050efa1de1a626cdc1fb1a39359e1178d42991f323c0364d6180da323c05b4d418cc61d924c6c4310cf9259633085b08b2715ec2c9486390c6224c40b45938d96178c2c9462b8c5600ec02086298c5210024acc87f10b9255632d85a28efb222c3be806c9053471c03646b190b6224c45046a582d20232315c6b112aa18ac4c688290c3e1a0c4ac87390e6e1a9434e82af237643d439184d309c225924ffc9ff09851e7e44b879e9a6f138404648298c7217642dc8577009a014c414871d1a6e35846a04883913e220c34c4d619b36363c2038ca09a831abc02780530d4a12cc4cd8da708fe363a69bc04f19c920a602787390e6e1a9434e87231052339469b82f91ad934de0288d46905312e44c1896d12ea25a432d85271a6e133c4b5843f073620a269bc98312e2337e2819162982f339417c8d46931b25544ac8435182d256e4c6834912b5305e352869d182e1c8c66f90f48eff1dfc0364cdf9b4e1abc352804f00a633946c784b308fe246266ac82d0f2b22643ca4ccb86922962531ca450692298a647cdbb0ef520be417888b190b1eac0ea4c17886a1c742f78c1709c2159c26791db2216013c0268c8f19be321466a840d1225323e6478d37199630746b34ccb8906332a69bcc1d1ac1332e39c87371336273c29389ba991f0144026804f191e332c69b8d41090610344cd4c17982e01440278d6d19ca351c60ec2f91209305e39c8737011a134c4b2c53d1b6e1cdc4b28bed97da1434287851117e92fb65f68c070a42308a5f6c5230a4e2fba4b2c7390e6e259461789e197ee14b460b49658e721cdc3958865983a1454600472b8a2e146c5f6462b92aa17642f785b90d62256430f89e10d0618ac352869d0e461cac39b873912ca2504432512b985a148c6104787a2561e1a432d1db0aee2ce45868b191656144432d86e70eb622c443f886509962bfc8c98af4a3b7138468fc439011925961a989651a3e02340ba83709a3f0d4c07d837092cb1cdc39d8a17132a0d5c4bf462b92aa187c4f086830bde1ac42c189590c560c7419289651a3e43d401082130525347e30f86830c5603dc14b49658b06085c8ed873b132a23d468f8964a3af149c5af4d1f868e07ec68f51d5856e0ae45a151d391261f628e8c6c72387224c6c0c8850d311f3e44f87ce94b7222c4174791912e1e424ffc82f11161eaa4f0c9590d4a1a744f08723064a25048dd49e192aa17bc4f089590e6e285c4ff8c4b14b61ce4157808d09a614f2414c6ed090e20a42d14a5b8e6e1ce461d8db70a1e30524ffc95912aa17bc39b89e1142e19ec270808d01ea18a41ff49e192aa19ec2ec85ef0b721ac42bb89590e7218a44f084e1099e27fc6c091d10dd21cac39d89951412296c32d875b238626d28e8c08d01ea0ffa8dec81d1b7722643c34d81939646ea4ffc9ff0a4646f24ffcc1b0a5a2ffa4f0c73913fe30b44f08d810a362ffa4ffcb1912aa176439d85110e561ac42bb85b913fe36064ac8db70e721cdc29e84d3237534be0ba80f90119296e1ab8ace93ff14444ca8a090cb61b9c4bf89b506ae1d6c458887f10ca464c26589ca92ab1ac44ac86ad0d4a187c34e867f0cfa1c848e9825101fa255452d808d222a014c2d889ff141125564aa8a5b807e01046dd8d2f0b0a3602461c34b0692230a4aac0fd0d3a1a94390825123a61cdc356861f0e76023488a802100a616c418e82ab06c225544ff898d1416256c4ba88e503f60d241ab8fc293ff36ec6a3859d1b1d1ac64ac86ad0d4a187c34e91d50d62178c33f867d0b261c842ca825101fa0104046802112ab094418e82ab041d1ac64ac861f0d62255412885ef0cfd2566352861f0d3a17b433e83d50e3d255635891d512b2474439d8d7b055e25524acc6b123aa18ac30f873b0d0627fc6bd895501ee)) (q (ReplayFast.packedGroup 6 0x497e33286f90b6e16bc12485faa4bb1124234525b83423c5a92ccf9f1f2a101c7195257849244da92ac8a50e85494e0f89136a4a30e0c404806c89bf137c216924aa49f217c446524d9f4a3e5423f8eeca4871bdc268808b011202143668449110a442c1e99242a497077c2ba52498c920e448715247910622b2922c6cd09b61c8a921c46f096649060868146a47f1dcc447523d822a441e0b481469e6b1bdc79a8169028e441c01583a8a477078c87a523984aa17d291bc6bf0b7a1c2a8d4c1db0182066a433c4d70d9a1c7a20bc3dd087e21844339161235220ac27a8417036a1232243c487104e20ea91ac7cb0ef548ce05180d2a33f19248cf52319f5e3e943838f7aa45f1dec3e582a2a16742cc8514889848208cc444522d889648ae1c984688f3f05143cf8770a453114490f52278726112426386d708d145d63249174a31b028c8c652258146033a911c6f30ec5488626b8726a43f0f8c27d521d8a06427a8dbc649236d486e07880d0a433068c2b15217892a138a90ace330356386a909c24b042d477612985f4a3970f7427651bf85520a9c04651b9822a051a8dbc6d7233f0e4c87151938ef61f2c152519187261b5c2cc5107895e12b422a8146a1d712ec38450dd84a617e240bc817104e121a86cc0ef01a13fde7fb859d20f142ce81d8707213542a61bc83aa9d0b21c44304d618d8e46fa4aac2c52321245e0198d6091571ce48db47f38e661fca44fc25b2165029602680a4852b15ec14a489981ce472a44bc6ed23250cf639b833c9127149c86e48918e664362445c35721d522262bc90a8910f1ce448b48818af2255243fc64523b921f639991b890eb1cc48cf4473806e11ca0a4c04f0291214e397885290d7063c742486986c6441a2c3c5770b0d168e2bc85a283ff00dc0ff41fd806e07f21c1c03907050e1601c8384816b00cc05a40b1806602c2059c033016502de01980b6828b011c0a24127806a049a065c04501950876024821c843f012410f421b8092086a095c03502550e1e01c8386844301241104129806a04a2092c03502490e7e025839e873b012c1ce47578e5e1d5a2d2c5790b49216644f88588f0322ac3c0485f9156217a403c875100d1ef643a87bc8f6b21d43da478b90ea1e2a42ac87510d51f2643a87c8904321d4410481190ea20423b7c88b0edd203e4458868900b222c40247bb91161eea3d1c88b0f451e5e44587968fff222c40747dd8ffe1f723eac7ff0fa920ae42a882a8f4b21543d2461190fe1842436c87f10f9216e44988908fa3224c3e848499126216a3fec7fd109120263fe8808906b1ff441a48238ffa208a409c7fd1025212e425886c8ff7212c3fd47cb90961f2a3dfc84b0f7d1ede42587b68edb22643b648439132210a401c89910051fd644c87f48ed7225c3b547b9912e1ee234cc8890d311e0e44386988f03220434c406d8f0601b23bdc78100d91de63bd806c8ee31de403640158ee200523b7c76f00291db63b68014866714ac1ac817d06621a5c39783330c1e1a44304875b107322b444f883909e945be397916e865f1ccc19743378e660cda198c73306610cd639983348e871cb43a147498e5a1d223a3c72d0e8d1d6e397875a89e31cc427844f58e6213d2276c73109d913be39884ee89e71cc427945898aee16222c5c5770b1534de2bf8d36a27f013c89f4fbb8e6e3eea6a0c7371a814636026918c92cb15f44b251718ca245c28f5c64323d518ae39a862aa2db1cdc8b6474b8e6a1d2a8bcc73722f1429639b90a48b5309142d45211848644da898c053226145ae027916aa2a7197c8a951298e7244a2893c73b224d44861219120844f0144113422b80a208aa1d5c05307550ebe02983ae8753014c1d443a780a60e9a1d6c05307591d9e39b87668ecb1cdc3b247698e6e1da23b1c7370ec508a60288228842300fc10844ff8e7213fa27ec73909f90d1639d834489f71ce427d45018e7214028d5c739235507d62c081f486ff15fc1bf40d3809a034a2dbc57d0b6d052e027814a829f013c0a7414d809e0532068c04d01a1033e02680ce828f013c0a345958af616522cbc57b0b2d16d62be85b48b6715f42d945b18afa16c22d7c57d0b5d083e01f820e842f00fc10b4213807e084a10ac03f04290cfe39d833ea1971cb486545998af616628fcc72d23f147be39691ee918700fc46145938c7e164a8cbc739232d08960288224a1670d2c0be86d12165483e13b82731bc51dae3b58014819b1bcc053c6cd0e41029606680a5014e18ba091c06d02461e543bd520d9e7e3dbc0d18e3ea4173ffc3358ff4a41339b40d18f64a40f12ec7925205a03e40643839008a407189c13482670d7248062298455005d47fe7c090510aba414a8fec6270c4a02b48aa50a98cb6169240dc72f0cbe10543ad90a9103547ee34f86a70e3d47e6398873317a947de299853117e547d636585e30e3d47ce31d81fb04fd47be398872f18753cd679a8053095d0a562c0862704260a528edc6cd09ba1c8a602cc050a36145c5f94c05980a14b461047299dce1ca28e3c6f70d9a132c3914f358dee12bc258837d07513b9e28d851117fd1ca6602852718591c9e393869b0e5138b649685749a6f0f2c1e8837e925b137c69b492182d605a439149178d9a112c35c48c380ea008410948a99e6a3b9c0da8e2c910b) (ReplayFast.packedGroup 6 0x452a9e6d3cd111950762818742a837093410b54198afa1bf498ac4492629505e374843f09d950569378752a27710fc89d44ed8a0613b2343d1bb0d0b1a1c3098684931b190c4c648978af2225aa09c167029517ce35b84f70be60d1289dc5030e8644ec8e5541186ba1d9291fc6e30a0612ec3a1923f0e11105620e83dd0cb218d428187431146226c4528819106e1dd420a921909e1503e0b4814ca81b217c44d540b914621b433651e38dd2478aa04c7730e8932163be8c84a80f10642dc866ca80b1714384540385961622a00c39b1e3d4ffe457885b0e114ff68d288b5229544a629a9128a7f714d490f47c581c20a840588dbb0f894fe6384924f0b454fde160811305dd4fd638593f390b621ea9f8c5d30cc219f29f7c66321491e0e30887828ec714dc3b153ed849e085a3c0c2b50f014fae12d832ea7d316e414e866ea7cf0e4c2c953e58b7246da9dec6570dbe17149de914aa1a3194486850d586b643529e7d3cf11614f8e2c8846ea7c308343258292a7bf216443c5341a68222ba8cfc393233e11ac23883d90892138a9eec5c50b0d4c3e4ac930ea7b742c48a553d9858204bc17553d78c920fe420090e301ee17ac2f4808ca7ab112c95753d382760b9a9e8c5bb0b0d4f3e436866ea79b42c43a953cb8d8a0d243a253c9a29e1d4a9e3c18721c14f16159817b066d4f0e1c98470a783061c9dfc451218d4b5e32592d6a4071cec90153bda29e19b2929c5e124a616da9ddc5ef00de0232388c7170e221ae238dc1690e361c549dcc14b276f046408b86b8a5cf040c09344038bea4b9c2fd43fb880618641fd53b58586099c8b253b3824e4ec618893af8fce1e6a9d6c3b306ea04949c88382a75705a41238326a753037c019804702061dfa9d3c61b0c5a0ffa417c82f097d4e961ba8382a7470e0c9d0c8090f1d4e7e2fc939d810e138a9cdc08109c53fde7fb909ca73303dc21d5397879a0eb29cac69b0d5211b29c9c6130c420ffa9c8c8090f394e3e0ba84e2a71b19ac851538b8116020c21d53898e3a17e29c3c3b90ef94e160a1932f1e494e0e30c862d05254e0618c836887eb0fb41fa862ea6ff08e401b804702aa462a9bec25507b21c742fd537b89c61b3437a86b888c3116c23086b8a6f30afc193537784da083a9bac11b0d714dce0818124a6e31c442fd85f70dfa10c4271536f83da084a2c7c58f04254db62c885faa6d701a4033806b03fa1edc3cd878d26d3049c00580b0a6b701a4033800d00224d6a9b3c49d02954d9624e9268a6c71ecc3c480b6a6c31c74193535f8f6e1e329aec78901614d6e0589359a64604929abc10502494d5625383a6a6a71e5409253518f6e1e6a075c09b01d6033a9a7d14b269b433c197534b852e0a649a4c24b04254d1e36d813b268b0bac177824d04214d0e2818511259d429e02090a6995700d401b8caaa683216c385533f8db612d4237533d8bfa452a348c691065d3a3601a8039006e3a3299dc22f08514566373916922b22202854c3c721514ce642d88aea66f079c0fe533585120842999c04100760ff2998c6a322c94cbe0b3814ca65b03b4068532b824e1e543d05329836a38aa993c35d264b0cfc1a086ab0c461d92991c78b0f314c8636f8756a63f04540a5531d856a0bfa98dc7590eae17f43448742a633050c17f5317897249ea98ac6db0d714c4e327874ea6230c0c175530f83ee1622986c1fb0d8e1622985c35b10a54c2615a91c2a60f183c19b5305a19a2242981c3590eb21d5c3048691066d4c061a887fb00294bfe37091c2a5fb037c05b52fb82fa0cd297cc1fb05a949c63799270a4070af49019126a5ef04ec88e52f58b060e12979c74322921d5a857c6cd057a42ba971c4cf25c54bc62be86fd0d714bbe36c90e29e6b471c26592431e6945161ae87670ed21aac8a252ed8de61d9a975c09b005d4ba631e8742a5cf1bd42db52e58dea1b3a971c6f70d9d4b8632f90f2a5bf083417352dd8de61b3a960c2b925811b3e367831d0e4542fe85f9156a5b705940a352d9857a459296bc20d0b294b5637e85b0a5a715e437791c2a5a30af419f52cf8eee1d5a921c07f24854b3636d813b08dd4b2e1348340a5930d5415c817d066e183c8ce50d18dae4342963c85b0e194b163fb8797024d4b0e3c0889aa5830ad45a850db8d9e436a95fc62d052d4af60a186f123014aee15c8330a5731b4419852b782d6053295ac35515bd4ace1238228a5631a6c35191450ec94abe36d813b08d94ab6224846ca5570e2423452a984ce4302953c0c5254b04ec0cf52a3857a0baa950c167028d4a7e3ca8778a53b08343258598a5370f8c93f5299830e431a94bc3030e194a56238817507a2138a949c26321814a4615e86b8a51f19440628402885320a4214528d915a1dcc3a1528b8c721b0c3a1528984c6449a943c26704d212d2942c13b08d54a0e1f191aa8bab17548cf52818df219943b1527f8ca203141ff44eda17e13b430086070e8645243a9527d909e21343b990b10e8617f43a9527b8b721c7a93cc5b9072a16ba93bc3e30c920e4c916856707f149d625c8708a4e7112c234527189ae1c7a937d1490e8949b60f6820ea4d7061c1a1526986f20e9a933c44b245a467c1c983d909c605c4238518f82760afc8c78470a4cb1d148d08330a4c718b41fd52618cca1be41e583d90b5d))) (q (q (ReplayFast.packedGroup 6 0x14ec27d50d5a6164354a61c7a51165530631a93caa6eb1af4a0a537382a24dca418c4a70295130e8c588310985047608e9374a97b0244a5e54bf8be246463249190a97b035c0594287850e18baa5dc0390776462aa5cc3cb011952de3c480b2a94f323ca5353a3a746529aa5ac2d1062d52ce07880cea9631e6c14dc7e7062d0a46148861b05354cfe011801f003200a499f547382ea51caa57c59108e14f8e01491368b1f4d84109858f27c54d4e2609353105952b62c885f6a6c305dc9b054ab87920e9aa54c3cd074d27fe4ff81d4a94f038c05954a5812602caa51c3b50739528612a808ca93f112c280549d81da033aa4dc5e30c7e19faa46d48d292952660bb9114a92f0f2c1d354958f520752a49c10d02955246127910aa91b36ec401948ca91f0f542b684e2a91b0e0c00780b2a917012c9c354898032007c046548783da0b1aa42c017003a0232172c2e505be1ae29b4cdbb26d14ebe9d7812aa907012c1ba9250a6b701ac13a935b03fe1ecc3da87890f3202c40058124a90309542fb40a182b24d5a04fc09f014218baa3fc49928ed51f601a81d50f521eac3ca80078efa001c092543b848650eaa3dc08702991dfe01a877ea8f30244058547782d64c7aa3ac449096d51ce01d80f3011951c61c18803101951be35e8744a8db04149d6535f816a4d7c99b536d87a64db2a35c16b0932052a3bdc77b0fce0c4210fc049077216743bd87bf043d51a60828cd582ba049466a84bea8cf045489f546584aa09342ca5463887651863218400a4d30f1c93450f181fa43c2a2fc22728bb0094067545b80720ef48c5545981464552a29c62728a5515e6598d1b1aba0b4c658545581b23252a29c299171a0a5aa28c69f0e9d513e07180b69acf0b340ad8126970715ec2be8b7f170617045c04d2ba89e359c6954011802207f29a4c2d3266d34768c587070fca0c5a5c6c57b0b024d225c4cb8d171132ce68e8cb3059632a268ec2cd05a23472a27c23b046a345aa25d44b0ef131ce06f80e718e551363be87790f124da63ca9368a8971e540954bd185c62f42a24c09b019d350ea238d530462350aa23c23f046a34c2920c3cb2481511630887ef06694ef631993bc971b16ec5c6543f970216f45c34bd18af616045e84c3da87e30f42e28c44a87f16f42e08c3e9a071614681543d8096011c6694d9d8d4e1acc2be857f075212ca6c9cd930aba156c6ce4d939b2615646c853ab8c1e13ca9b3c57b0b02093c10952d78a1a10fc277429580f2020c07b80fd052949062be857f092a0eaa8c1cda51b3215746884961807a2582404c3d5273610ea1c3c06d10120e1a899c57b0afa01dc03a85f49b3f17b433e47718f721dc25f7c53317dd2f4612682129793056411a93a893c31d445f689e0942736246cf847f19b92586087809d22a9255e1eb867b10ab03f421d4811830a0604017471b8cae1b7c8a545cf8db24b5a2d6c5230a222f2a2d5cbc90a2e2f4202bc04700ae386a255d133097d128e18a918309810bc6408883080af328464f804b0092397c71f84a30b5616b425580570e3e1c8424e871a80af327c65080491c7e012c72f84a30b5a12ac9db80571426398a02bc2f10b06015c0248e3f2756393464f8ca10096397c25185ad09564edc2d58e6d0b36016c02c87070b9e21544189445287a052a178c057009238fc9d58e4d0096397c25185ab1cda0bc471d89571cc61c1c4b0910f859639524fcc1f1058d255e0248e3f193e32840258e5f094616b425593b7142512ae0258e5f009238fc25185ab1cda16b402b8ca1193e1a8c36686d727560bc47268e3b13f2398c23084651cb6255c70344a3809238fc0258e5f1942327c2558227005207c492084a3221e052a920c04b1cbe012471f84ab044e00a45098e6321f638ec02b86cd0dae4eac72689f91cda0f342fb49f98dae1b344fc87071cb6258423382d11c0d284e0b593668957012471f90fb1c76012c72f808b010e12ac731849d075626c6015814a8957012471f82471c9a0924736808700ae12e4383872712c20b449208e0680af012c72f8c9f1942015c36d84ab276e051c0248e3f193e32840258e5f0db6015c25181f1093a021c4d8822680af012471f804b1cbe015c509816902d6443c7268e630b561c1c73640578592001c02b8a13027250f4703882d0f2a049a509d43f0db6012471f804b1cbe328464f8a12a87b015c02d816702d638cc731943d098951160258e5f00ae016c23a849d0982398aa1fc13b0096397c1e583c701121b6c2378449089e052a4fcc7070b0a27e24abc2d10b0a255a509c14b00564edc2d683aa8947128c25586b89363012c72f84a71cd6327c65084ab276e398c0248e3f0b5650fc9408e6d13621c1c8838e4c9363284c29989b0a8874edc0a7510f8112021c8875441848e089aa1fc5ab0b5a1c7aa1ec0491c7e012c72f855d0aa6398473583c926aa129c015802d0296021c89b543b83d2083aa1cc24504a616d2a1bc6c50d862ac2954c2c3255150d62db92570b5d50ce2cc824f21c550c6324838b0b3150be3288298a7bb1afc9ee54118de650427e4c0fb01fa0dba6f8cdf11f9209d4806542d81ea03f41fe542b81da4892a14c6790cea18baa13c5330a3e2baa425c84b0f3550961f184fea58f4b1c457542386ba45b2a10d0f5011a17bc393541f8dd6) (ReplayFast.packedGroup 6 0x1d9aadac2ab06dd56ce3118296a1c718fc871533da67a1d0aad8c65f0a661d4a437c57910dd56be2de930ca5870adc96193caab5b18cc30855ab8332067c04e818aab5303ac0ca55a7a0a641643839026ab4b14ec9f755a38df61ae2ad0c03f007a0bba85ac65b21691a5639990cd0d292fbe2988beeab3f195c31a926ea7b74f6c44d559d886a44525fbd59d0a6614ac5fb559d985e14a4603559b8cbe2baaaccce5503623e02acbca930a562a02229c4b1095e114c1d45595818a066aa62c3e32989564e37d853b0ecd56467d2958f9cc606a4792558d8a76429234ac69511054cce03f8041007601e4a319332ab1754f4a1a4a95952a16f454c5589839e065aac3d55f08011e063728780ab0b19942d744ad8df612b2ac1ca770b6a2a3222cc459218d56061f183fea5ff15e497f47d58faa229a261c3c5098555fe8d886b88d2b183434a832e87fb19241fe557d87861df298cc6f1263155ee3f3878caaf31bd42d755778d461aac3925575836a3992ab9c05100a616da8ded1bd084d169632a85c10dc21692894c187225155c60828126aadf1704370870aaadb196433751df805600b48ef556ba346225aab4c0c5274e4312ab3c4510d7121be32e886eaacb00b41c59534aac718cc2e2866ca7bf4f7c33644f38fda13cc30591c2aac3199437c85b09f571ccc41d8841238646943068336882f0e6c20b88969c633eac71881c31dd5557e30c862d05315576075819aaab700fc01d8290aab3062c087819eaaaf14dca1255558056062aaa9c11d031544463219110a6131b9498455518dfa2592aa7c201053155367148edb03863dfa707d54d1c1e3c42aa6c1ad0352394aaa5c0c5033d38360d88e0c98b7171462d554987de0fdc317554783ee0b62aa2c6132a8718841fc554187020fe2a9fc5b903ee1652a9ec053074a00baa9dc85f10ed313e2e08c4e986f304461b8521184d54e6a1985f921c554de1fd83ff00820f82a9ac5992866083aa99c86f10ed4c3e2e286bf0c664f3c38d829d11624c3c149553185561914341552f9f9a09ec6fa550ba79e542ca8c552d92b221b42c482730cdd54ae0d18e54aa53503c0a6816505d5549e15c817d087e43bc95d55258c721b0c2c444ffaa4a204427e84ff08b20fa4017552588ae0f9c27d552387c603143288400aa4300bc02994d6aa3f00b41be94d6a1ef10cc87b551d87ce0fa4408802f025e06629c1c2e727060a440c88500aa371d148d087e8aa331714a8bd3410e3551163999444aa2b09542fd53cf8cae18cc38d85c5279d544e3798764a9ff226c30494fe8fe714ac0be87590eae1824303868f0fe554463a291492615543e36385c529e14fee22893faa69719449a553f5a7ea19ba937d26f2295347e21b8d1eaa1b18d436286df0e36171445888af115a256442d87730b121c2c1658744a7d70adc1a393eaaa170a74181836aa9e30c24372870a8b1f09542c7547d82b251f2251c16309454eee2f693baa7af1b2c9eb537b8afa4dea915c6d72455255635b8954a16b1cbc85a528d8c6a4a328dac63523694d4e0ae9352a9070ecca41535f845e4d7a10fc235043d4ece0ad93b2a4a71aac929519f8dae467a9b8c3d126e1105e2948416a7fb1bac9fe537582c653c22d6c6df26e916ae2d685aaa753054c9d4539f87b24e7a20ac51d0829499e36b9266aa070ae4a8154d78cca535aa0fc657283d124e0b58492a9d7094ca7554e1878a5382a6fc15b29bd476602791d8a9970944a655349845e4d22a84c15902494e2612a9388aa0f147c98552378dc248daa56c24f2959539e12794e6a9b30f5ca6c548f82ea523a99fc133267d524e0b29492a6db093c9b6536184aa4d8299bc22f266d0a5630a8294a7bb18cc9ee54538c2a514a44bc65d112d4fc631f93f0a6ab0f249aa533584964cd2444c6e71111175636585d4a5c314cc970522d8dae48b2440c6e711015416122822680af011402b529d8db24a72315c6170c5548460f49210a2630f1c8985121807e44829fec35727fa4502a81c25b06ae0cbaa6bc6f9286942d62bc90b522d14a36946941ea3630b04a6b515b87c246c48ad51b5a4de507a455c0c50af60f8c45584010c5e06040c2838b236954063799178a9ff43b419754fd8bca4922a18c6d9041a4574a18826504c200bc160812f05dd53ee131833d86ba0cf29a7c5fd0c064d3a8e0c251238153e6125820ea9ef0f5c33d94f584a617ea249c4930295165e36b8596a9e70f241d654ad87a652b2178c47b0aa253cc17884bea9e711ec202839ca9e31c1c18a45b58dfa16d2a77c04702ae1df2977c20f25de0842a76c6cb0b2953ae33b828b056101960358065016e4e841c254e981e24892a73c59104255396082815d0249538e0b1877ca9c3058c38384c4801300e4402877d00120e0aa6fc2d102551e1e3c381d4a4bf497c2f8535b80d2019c9ad47c98f921eb2a6ec17501f6429a878c25321e102ae05580a90c5d383e0d88e0ea9b703f4129867b0561536633d90dca9af0afc01754d59a5e067aa69c39327d906260c4802ea3b3059c8ec54d18df63502948c73b2521533e0c1817f22a9029607780a4a99b0f241d454cb849a0a42320c6410e994e6e042939aa9931a8c3a754c7916a1d62a61c4ff0a0211442a250d58a6243520e5d4c303954f4631993d0a1af435c2b254c588a2)) (q (ReplayFast.packedGroup 6 0x23a44fe83570e3622b486690b905720cdc12c8a6711aa122a533c3570e3622bc42d950f1645122e2458b8493fb077c33490b906ae27f436b8a6702f6066409d92771869299e36b83570e3622b486682b9066e096c93b8a8693fb0d5c38d88b112b222bc32b89fd04b656f4a96888b2c762e124fec85b0dca0ae43998a972a1e58fc36d8a4293cf173c9f493e091d305ecaca48478d7a576c38d88af10b622c44ac86e5279e54649de93dd280a03a4186830b28b6211c28248e786ae1c6c457885b1162256437282b90e6615dc35f93cf2a324ef49ee9405238603a4186830b077a10fc25548d98db611a4236838f2c61122e328930e8417082c58a820b2c0658841a481df09164a9c55a48d583be4a9a245d6030416077cb1083492c8a1af41ab86e505721ccc520962b027629ec0cc817b0916279c542448b83be04ec0cc817b2c5629ec47388e90dca4f5453689fd097214b445788b3028643548e9882710b61e9417f81cd09161c24186830b01b21ebe1dc8c8484171ebc15596030416299c0be90c52b36575a3d7d6030416299c15c86e506ae1af42729621069259143a8873311aa236451d86db027605f4acb91ad259e22c445788ad0e82256442d90cd1122183412f825d238610f4223844508da11c43b584b907020e4c3d7870d15160c2c0fe858a9f57190c217838f0d020f642354a678d7a58841a4964503be299cb1695b494cf077c1ab86e505721ccc50c962b027606640bd8a2113cf10fc29195d51f5613fe98384f48417580caff8b032c0657fc10582ab2c0658841a4844b0d7a0d5c3a886e506520d7c55786db02764f5423884b907020f44acd914b116222bc4ac885b0e1a1c2418185b927060da42e781f7040e076c0eb89e70c72162a105d6032c420d24b2286bd0dca1c0454088db11ae28ec22586db02764f5423884b907a2299c45888af12b2216c384870d0b720c0c17382eb03ee0afc27f951d03b6075c9c7808d08ea125410582432b0616f4545551d88961b6c09d84710702235c46d81992a3a2044ae8838d0c06162c54555ffac8a0ca40ef95ff2c3256d2a73c1e929cd58663a8835eabff1c040ef87510652288c1af95ff06de0ab4b0c813b27aa0c6c0cf84d5007622fc8dd5603a1722cc485c8b192c0658caa32d465064d580eb2481df21721d441949603145d58361ab960cac6742e4b258b1921720d5c372960d115e474c58681df21720d5c3a886e505720ca4aff830305fe593cb019632ac9f14d48be5277a4ee4a0ab06d60d2295592e12d90b90dca592c616964d88960f8cae8564b84b609b485c83570572077cb2588ad219a0cdc0bd819902764384b1b564b83be46b4285917d23ed59261ab82b904b6592498288acac9314ac8d65647878a12fab22c34b2c4158fe42d963eaba70ae4ae9552d8d7e0d5c38d88ad219a22c432b86372a591b5636a874aabeb1afc15c830903f64fac1a395f50fd958fe2bb86bf1b0258fab21c6c129e15906399825b0c6e1842a96d52d2a0558fe9ee9405070212e423454058d7e5012b1ec6bf2a590fbe2258a9104b64fac19b8b7b02f61b6c09d8501033a0fbc238554387a211c24c6c64308620f641e89543131958ee0bd90deac7313542ba5637950e4fac5b8563585720cdc12d8a2eac67050c53e563182720232b17c38108e158b63a8832906bd1ede0f387b68fe70ccc86787f2ac57112426392aeac53469445a87f1107e10fc291875b0c0f181c27a56278962589637e9130abab469445a87ed087e148caea91c2ac4744c423756218dca1af4ae549fd8e36452c32f8a6c8f6f1efc3db821d246e07fa4b1c03712c6162c2e789fcac3f197c5ae4c3596e22a1cade8c34ac3b197c293875aac37197c296875aab970ae41ab934f0e8a572cafc5619864e05dcb0bc4310ae9585630c86210cfd584e0418081064d58460ef836eac1f0a0c145862eac1b197c57a560b86be0daab04c1df06e5581e8978372ac0b10c434245b38cc216cab01c35f2b6916be2ed86fd0cc20e8c2d75601886215c2affc35f06d957f638d88b110da195ca8b866f06060a741b955fb81760f941ff531d86124c72afcd34f24dd572e44d860921da4502addc1431e49299e9708a66a7b70ae419b53ab830e44f61f194c28c0b198c30244f385721cc40be95c909e64eaa869c2ab218a188c302474d8c860aac30295f88c8b1984add46058c8a0aac33f953107ae031421a95e710fe434c1b945ffab9617fc30293db0e85193e327874c915744f445551b58cae46d222cc14f22d61162a96c5c52a5957e633f82ab018a4314a91887f2bef0984a7355f58fa20b52999c643266557c630995f0abe718d43a155f1a7261004af7c3cf087557b60c3853eabd7094489155e981020ac2af3c31b063246ec04684350d0557960c3833f0d6e4a62aded5bd0e3557461ab82b909f61404285817b2ba21d5aaf1c52d1779578644d90b122a62e6aaefc35b172957761a6926eab7718fcadd55db8cae4a32aecc17b277d575e12c888aabab18143ad53aba7560cdaae9c25b112157468678336ab9f092411455cd8c1e182c8778890ab971cb444191c3115a228499e55c986aa0ae40be8faaab8f17042d155c58dbe21caae1c57d0be236e2ae0c35927d556fe8768856ab7b22b486693eaab77174c33f55b995260d345be55b78a7e) (q (ReplayFast.packedGroup 6 0x43448c88393236e10f43548449040610041fd85b907ae4b4c88d862129e250d45c5420ba17200540858479115a082c58644799dce46b2105d0cd06ae0ae410582ab218a0964448420b821642e41ab86e50ea20ca41af8b312a162c8a085c10b002a15243808329041611e4245857b0e72438494186d7232248b49338181290e449223cc6bd2c8a11e41f186e505721ccc225813b27aa438494186db2ba211c425c81850302142c3018041235a22bc1f7885b11c61c348c7931088f358841a496451431082e08580150a921c0423c820b09171b6409d8393233e11c423581770d6e0baa105d6210692591435e83570dca28e4288850309da082c21e835088f3042cb2284790c0617f431c888b02fa2a0a23cc6e506ae005435e96452c420d24085847905721ccc12f8a8307de0d5c8a5865f14c90fbe36d813b0aee22c4457895910b6470c21e92af08e212e41c083ee88f328f451c863904bd082e447888d0ee642c499e410b8216082c223c3932a45042e10596210d7a0d5c37282b9021617f43a0914b0bfe22bc21e844190b60d4636b91b7072616e493a84688217082c085962106921af400a83570dca097c868864b16de0aac062839304bb4784862420b86a21b941ab80150d7a082c31c825f021609721f7c58b0e1a07dc8f4425d827603140cf81cf03b6075c12e93d525064a6c25c850b0832435c8d6425d818a2474584891f055621fcab48207085e0232105c3510d7a00541ab86e5041604ec36d83570dca2c1422593d508e212e402083d107c6574412c8609229622bc42d825c86a3042cb1083490d7a00543728357156218e412f8ab5155a0aac22583e3218a0964ae8425f8a22140c979420b82fa4d0a085c6e506ae005435e95db021618d4105813b04be05ec196c0c50339097e09d86db06ae1c6c45690cd115e216c458886d0cae1b9415c8733066e096430689e7238610f49578471097201041e8825d8e1a0c0c1738207018a431449494d484171b941ab80150d7a576c08585032c420d2455883932a462ab2085c71b115e216c9de85572809005685c835704161c6c45788ad10b61dcc00a810b0d82543ca7885b9298246dc620410b802a0d5c105871b115a433485c82b90216097412f83ef1859097e85c801504ba0d5c105871b115a433408595d315210976085820b002a0d5c38d88af1162256437282b90e661af4b22863514761b6c09d963f15161c048db919f0b72075cafe410ba172005458c835704161af48da82b90dca1c6c45791d308f2005412e8847021605ec19683570dca097c09d83510b9e08342dc82e70606545a1a8d64d1851097e8708b6c84bb05f4085c2b90dca0d5c1058635002a1c6c45690cd116221b44ac88af0cae1ccc19b8259155e279c58886db2c7d0056085817d02160d5c105871b115a43348b088b110da195c85c82b9066e0964301860f0882005412e868b0d7e1b0427a85271812279c8eb425d802a110415c835704161c6c45690cd066e096c12e825f0c1a180c198810b0dca22bc8e9847910b642e439991c3088e111421f8351061253c4ab782ff05fa1c342e585c902ae087425f88350f810d4638d88b112b20d443fb8a5b0ede122c01c85b912c50056085873305720d5c105871b115e22b486683370c1a1b9435e91c3087e111422395db09ce180c3b993cb0882097412f860f04b2077c458886d12b2195c00a803927ba1db44f388f88edb254cb1589c0802b0ae437283570e3622bc8e984791162206432b88e7002a1db43df880d105a122c2dc85cb0b92170410e839f05fa0c343bc88c5236e4a9c5ad444185720d5c105871b115a433419b825b0c1a180c0858773115e1b9439984410d7a4f2c8e1843f11aa2304b1588ce91ab1ccc15c83570e3622bc30686e5238610fc222844704b6097412f860323a611e4473876d105a122c2dc91b7147a58ac53c48c588421042245c71b115e216c458886d0cae1b9433687092a2e0f0418684be88830ae41ab871b115a433419b825b0c1e458485c84410d161b0427a8a430a4658ac53e444185720d5c38d88ad219a0cdc12d90b911e2097412f860d06621b9445791d308f2216c39991c3088e11142208015061253c43df956f05fa172c10e444191e2110223cc049008e0c02220c8f32601042e0ef820b0216110447484790dae082c0ef810b088218d41ab871b115a1dcc9e590cd116221b432b82b9066e09644f39277155911e610581df02161104474820b03be042c220863506ae1c6c45687732796433415c833704b24a9c328930f1561110631a83570e3622b43b993cb2c8a1af422086d7091605ec0cc813b08f1122e36b83570e3622b486688af0dca0ae439983370c1a470c21e848b02764f0a245c6d708f349dc51c44418c6a0d5c38d88ad0ee64f2cb2286bd115e474c45889590dca0ae439984790db658ac09d963f14f2066446e88e1232a05ec1ab871b115a4334457885b0dca0ae439983370c1a097c12e91c3087a4abc25c844308821c343848015061617043df821c88f328f446288468217082c4fe810b02f645da085c20b13fa122c32586d721720d5c38d88ad219a22bc42d91d30fa222c443686570dca0ae4399833704b2180c30688d506121b04a78930905fe1c342dc85c908f2042c2ca8cd52a8d23564f386d724ee2dc2245c9fd03be) (ReplayFast.packedGroup 6 0x59e645090caacef08e411e8d18aceb15f42c082ad044d56b61ee95acace719ec1b942a5847a039415256719b0e156c6c143ab8afa15fc24e83aaacdf1acc34f8468acdb1c1c89a566b869a366ab34d4cf22c9340e6818cfaaccf064c0c691fc98af315c0fd8aa2accb0b449d951678c4a18548b34c558b0215fc62a566381ca4622a28c2b706920b528cbc61528a1355e6968d5704ea31f2112c2490449317604280830be9313e2be8c4e98ab20448cb4c4f989e17142dd8c5c989f15ec2be8c4f18a959863358d56acbf092c108565d801654224f3c5bd13cd596e39183d923b9516608a9458acb30b341688fc6acaf0f5421d565587ae1d52b29c61b0c4619fa901c6db2b42480ab28c5390ecd47161ea91c4ac9f3ea48478555213d59367d490990aba423ab25c55b0ab24222b24c4cb0e3d17be2f685ef0119591644b8adc9ccb422c732840720f558fe730840d20ed58ee848907f080e39aab10c6fb08a25882b1bc07300ee540427186fb089258828cac65f232958d61cd8adcac67199437c9572ac631704904d2091f5d58b62038e14aaf31764abc5491807e5242b14c247226d58860278053096d586e298853317e158662998bc087bf0f7c27a560d88f611fc79652db821a4b6aa5cc0532971580e07a80fd274d57fe54b813b25a20d8c0cc55fd82be3212afcca5b09894e2610093889a7f16041158d3eabbb094415855db8c7a5772965c0cf244a4b2aaebd32f06e11d6e291843f2c52042c19b8609915a18243ad55d58dd214c43ad468d8d1a1d12abfc6db0e7218941f4957eaba31b9c3ad55cb8176066a9f4c63d27d1570e86788dcab5b14a4278534d8aee56b28b3c0bb0801452e2bb863922ce47c23aac57d0af617da05fc0bf05211a263aa86890d1a4d32344d14b0d121d52adac6350e890dee2db85b106f652a2ad7c255064d566e1278210868b0b0c1338344ab2f3c4c0d48e54ab0f39240d48f00a3c70e2c200438d871a11c2303d0b1106e10fc291860723c50cf6331833caacf027401754ff8e72559a9a7d34f2bf253fc3a2486597da21929c4c205224216dc9c485b0ab0b14dc3b355839c9a3c240d48f7aa2f7198c8bd556b82fa4bec34b84eeaacb1944ac35563887e05f427a487d869621f48d091f0a7f31b8c1cd865d27f1556e0c39326a1d71b8c875555385ce55460f5826aaa8f190c21883e307f154b631683f8aa3b0f8c2a284fa9803147460048818b7a22029fcc5bd27f10a0614080e104fd546e11c9524aa330d8434255178ea6197c5695405883215d28c4c15f03aa462418847718dbe571499c940484431dc4110550b86b21a42a78d1490eb153561a595ca8d231d643ab86090d2152861ae8d40a657040c0a8932aa86b1cbc15c90ef2281505e0ef8570a7e7195c3ac53e984b60d2ca8d44178dda105a9f0d56b10794f3e37595caa7130f3412785faa70719dc31753758cc61d8a2d2c6350b4a50343a153418dbe4d04ae2533d8cb22bda8a7d14f22954cce3da87f8a623572427a4c538b8216ec629530f89ae4c363668722a61306bc733530787960eaa980c3892a454b7e15590c4a4ab1b1420a51578156554a3bbd32326e517f63bb915726861d6441f86890bfa4952969c13708d54a8e299916ea4ef0e3c2355275880e3c8a938c3f308d5499e0758e54a3d31b5c1c983fb286643da8f0c3d72941475e73581a91e5946d60ef9600a35b1ba443951958dbe1d4a8c7c6d70b2945de281928aa2b707cc16351118892132c258468b8d161d0a86bc24503de44da86ac14d028e1bdc9db4ee787a2010402680ef2381048e0ae8105024531461f188d485e30edc1784c358ca2098c8ae80c50726080c8ad8400985304ec5adc6db05dd2a5e09d8a8b8db64a8a541c43f0a42472a358d5250d624a2a53cc381024211c241dc6431075299e081877e947b16e4b2147f386b21fca4fec63b2b5d279e2bd95c292c71924ab2491d8e724442479c24126e923a6288941691cf499c470c6d724ed2376374961a91ab47ac99944938c764c3208cc1190925233e1ec9388918b1b3493848c18d46463a423c319108d1f4e31d930d03f61f4a455c6430cfd22462e991b690eb16f462848418df2561241dc4310d05183641d8841238646943068334908f093c173482d868e2a8a406c5b909e51f0629b921e8f7f092c1b9476f8862492a3b6d16110e91d361aa83368e830aac86286230e991b66aad8739115517fe31985c5280a4fcc27944ff909e157a279c659083a19b2245c35509e511e629c93ee87df196420e9562841704ec96f410ba19a458427f4015a172005408585ff08f20ae41ab88ad219a1b6412d85ff0416042c00a854921721b9444888ad219a1c043999637091618ec35f83ee891758dc2458c328db322b486685ff0416042c85c8357150e05f4b1a45ff821642e4372960d06ae22b486690b90216082cb1a817b002a15241f187512985139e32b866c8417042c85c820b0d7e17fc591420b841617fc27386e52172042cb0682b90e66112c1f195d10c062c8c1f78ab889cf42e408586e5002a5834457885b29e216e48e9835705720c2417e82190e1a12ec1848b2315fe543c91b84e68bff111c105c10b2172082c35f86c11646434455c44e796625544595420ba17200540858479115e0314105885b0ca21b9415c873306a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1042bd858108c604ec68483b70852331423f94ef02ae08b426082130e0233ec3aa823b1a1d10a60988137018e013c8dc91fc819735fc2be8507019644c468240cb9afe10a41f994cf019631c2214cd7f0afa44c46bf84290c4a15ec31386b50b021a7c674927f14ca32d4acd818f232e34848808d6f22ca2d5a214cce919da189435986270d6a15ec2be94cf1b1632d4532818f018a465c2808cef1ade45942df8429181a2b741a58a6a8b7f3024534834b177d10a601a83c301ba01142dd85bf085205440ae8cd31b0a06f46c485691085342e3c580b099db15f45fcd1311b05141e6bf850717f133a60c98a6497f336640658bf8994b059c8dc4a6782a2299a5fcc3f318f92eee353857b0afa1a7c218856d0be248e439147918af615f45dd4785876e538a065c09101ae02cc3c2879101952eee33d91dc8a0f141c685850717751d261a587489777106453286250c4e1ad42bd85810d3e063c8cb819322ca35c465c927f268a15ec2c0821516ae349a283c625083235fc31386b50af616042838d1114ca063c8cb819322ca33b4652927f268e08546748b5785a62d1e5a38b5f069628d24c1c13113052996312861507fd141e31284190d6605ec28085071af2140c93f8a650af62fe431386b50b0245949a38bbb16ae08541a58d9a9af31acc312817b0a02185434f8d790e9e2ffa6bcc17b02fa189c35a919722ca2f12421c4990a7d141e359862502f6140420c83b501ba010431386b50c2a16042bf869f084e20744218d7922ca1d3c2839567130a2ef4afd81df005e04c40cc556782fa0d2c93f8a648a0f141c0be8bc4a99f15f4898546b9b7259846cc4d9585f225aa4f0c65b28290a4e14986a70d6615f489884b717da1cae39589e0942736542038d8888f7284ca35847b08fa334aa35cd850906336298fc167263d44ce027811522655106204840d1b054eee027805309654bae4f38b16a573064c200529f809a4baa8cdc171187b0f5427149e78af615f461e47bd82aa0be44f383150f7a1f928c1c10d28d5313e0268c4ea26716042bf803b2acd42b604980e1016136863d4879529bd35d611f948a9abb1acc34f84709a8b095438e96549967012411a8778977300340584bb78d6a1a7c1758b8c975b06340868bac9767189430a83f8975b013c8fe4a5184f64cda4f3c23305f2086a4c1c03d2ccd260630e86152cea089433f48758b7a16ec5974295996606840d18c82852721d44c089e70d4e1a7c14a87210e460f644c1857b175a189c35a86150afa1d3c1b98bb902ea294414985f494a3187430a868301f64eea4f3c9810af621d45d682950c3a189c35a86150d3e1d3c5dc89e70cfe1a0cb2a8293849e0a4c1748a512cd62d124c0c8751302260c14a86a70d6a15ec2c0869f17661c843918d4504a617b415582af011a08440b882e928ae2d125d9c69f0c2a1d3c5dc857b052a1ad42c08d7913ce0aac1568a5104220d341748b4493cf15f45d9857b175a279c5db4d458d4e15ec2be869f2cb61c82699c57d0b025412696c12b00960ee494f4cb3998a06d46444c4f807a16042bf80a3021e00ba531c17d0a26140c95c487590ea298c14a86b50d3e32cc6688c4f25b60baa627cc4f157533f6080814699670a546ae857d0b020be46594c4f8afa16046278cb3845634ca627c2951aba0b242bd858105f233446278147010e05941098cb2989f0b2414a8d5d0af615f42c0857f021a32cc9b382131aea022c2ce83a91add298e62791970c4e1ad459c8abb06922b94a679164905b298c5f5882d1725313e34f82950d6a42b243ac57d16590a5614a8db919fa313c0bb82950c3a1ad430a869f1a5a09446a2831d2b4221d433e82af07aa251c0464d4584a2313c0bb832716661a7c30a874f189e0a5430e867d055e01bc1ea894721e934b667e8615052a187433f8b3299fb19a42bd857d165a2ccc2dd8b24989f0a54353869f0e3e313c35a82950c2a187433f82ab055a1a7c353871f0d6615ec2c08cfd08de05bc9a3832699fb0a5430a861d0cfa19fc07e82ad0d661a7c1e7846d128e448a627c8751b71310e6218d0490eb313c2bd857d165e21d462c4c5787720edc6d04c4399fa167468749cf939e36e2505c57d0b0251024e7cd450b3a36324a2cdb91afe161469644399a06343a14ac2952cde0c749b3857b0afa10e491c91330c4e185434f874f052625146bc857b18ad251603f86270d6a59a214ac4392cde15ec2be923907ae0a5438e83670ae91f4e5dc8b4506922e6221cd66f0e3a185434f84390fa60c9415789448fa71a9c359857d009e014c50584b3136e466c4e74439928e59bc19282950c3a185434184390d3e251214ad66f0e3a15f42bd87d3063a0c949b38b1b052a5a024a2c74f27751f4eb3785b90606189c2bd86150d3e0c741b093670e9e0a4c4a28c4317562df46258a93056a1b1c1a687d2928b59bc18e936706c60c9438e857d0af6460c14acd2d07ae48e4592894505295a06b37831d26ce1c7431386b50af6185434f918306ce1d3c86082931af2315e62b8d2c852b2aec4a381fb28420a54518566f8afa09542bd85f72cf60f64b3755bf892656fc9f5567f84aa5952b3ec57b0b02597a62bca6318ae2e4a531ca63069a0d2c5aa567b8af615f412a83d30bed533e4a28947299d330e14b8210990f330c64381a919cd) (ReplayFast.packedGroup 6 0x185431282ef07fe1e446dc8c7d19ee363406f87ca94cb29a45328b82989f037c5dfc0a1175b4c8ca524b839afe089423182ef2b12031a534c0c70a9e36d2532c8431afe08941e886150c4a0bbc1ff879101fa031c020924128fe299462f8c9d1926320c1dc93a9048208d464894991919299642180c701b2056401a8d7f044a0f4430a862505de0ffc3c8857d0b0206a463184c119c252f4a828dbb19663322421cd7f044a118c65f47cb87722342177c0f50b0215ec99a8d7f07e608941e88463018e010435a869f05de29943e58ee72382210c027805317062eb45348cd31906331c668840705a62532534c0c702b229a49b94bad975a031a5c1c05300a2010c02780c7108659c45c18bad992a06a466b4b83818e156c1da8d2719b634f41178a668f97031c53281591afe089423185810af64cd43e5945702561e645c18bad177e156c2aa8d271aca36a411c92411b0e012c606c3b523152efe6bf83f31b312eee1dc918a975b35fc5c4c3f3018e03ac4214b839afe031c07a83f3170651244214b839afe089453280c702b216042bd933508c6515c535c12b14d31e54a4a4a659afe089423185810af64cd43e580f507e60f440638041197232dc2ad80e714ca013c0b583ab2382023465a8cb1045a012c1da95fc94cb031c6bf822508c60fcc65b80e71972156c2c0857b266a32a46518a6528ae32c46998239195a0be48c44a65818e35fc11284631dce06a46404a138af616046a193351a552606313857b0c2a16046618d18929f282c4c148d1820a1dfa44cc47f097d1f161e08427239212fa112c0c71afe0104359857b0afa1a7c4c083d308da4abc09b9367044a0fcc0c880c1129e1f143aa85f52216013c026804300a21c043348a69108622646c88d251b0a325c69d83b5006e101c99d4899913233c40d08cd6844b26043598d7f255e4d9c34f846d026204dc1e980c70c4a18541ff88d10f222d5c5098d4f1aa234640b08559044a29941178d3094cb0f4c3c88d4f0afa08940a38d311b3a333402490a914ca352a509c6b30d3e11b40988137028e35fc020898107a61acc34f846d026e4abc9b386150c4a0ffc5c18a13018e1e445ab88d10afa367453490a914d636925c1c7910af615f41169677046e08c42fa8d1b2b3a345a535d43d14d609d46938cc71a4215645324a6ba87a245c05b83b71b76361c3d4855903a9284e06389810c2a18941ff86b3255e31d463b8559142529961db89c4942735fc1e9879118da4d9c634823711a2031c0b08d7f07a61e445ab857d226231c402589e7876e32124c0c6b30d3e11b409b8131028e35fc4c086b3255e15ec1f986270b02279c509934b0429284e06380d90afa35fc1e78d9d215229ac534943d07e623445098c7b18ea31dc6318c7118d2156423f823b0955284e6bf83f311a2031c06c857d0b0252f43c4877d045a089c69549e78afa35fc4c083cf1b3a42a4359869f08da04c409b92af07e6031c2bd85811426313c4f394530429284e0638d7f07e60f3c359869f08da15f46ce90a914d6284c020857b14ca279c46191fc94cb031c06f80330afa35fc1e78d9d215250f42bf83f30082160402680f1005e0234047822d14c9284e62f8c63189e284a5abc0e501be31b2532ca6914c929ae62b8d85078a362a534c16102a63362532c7791b7602cc6318a13834231924f3c8d1287a327464b8c991916317c6418c93078a05842ac823b01be271623f84aa9303031c0e78575018e364c30e86151301260e02580491a6926068fd8b170cfa279c6dc494f80ea1f12468c037006631a2421c0e728a91f2e01a803719511f1602086b30c2a1a7c23695fb02624552280c09b019d130667083b919a5026e04d80a303390a8e2be8b83054621d42e28b86819728e42818a3a818f031c0658d1088f709548914429acc236e2151c57d17122e0a08fc0eb193d032e9968c9e818f35fc06584291afe031c67486b30d3e047c2364293846209dc3e2411f8afa44c4a208a130082189430a83ff031e1acc35a85690c4a1404421811f0c2a15ec2c0857f2bf649fc01793470b0201d42bd82130ad205d429f84cb064e11ea063cd7f00821acc34f83cf01f6031c236856d08760a4c3e58c5485271acc34f846d09820f3c07d856d087605d42be91310d4e0a8c2858293096e540427142a38d661a7c23684c1079e03ec2b6843b07e60a8c07d86b30d3e11b42b6843b0f971f2c03a86b50af6160434f82eb042611ea3e5c61d0c2a35141b3867e88f7515c47f42a38cd21acc34f846d02ea15ec2be91310082189c35a8581011a08b48dd92df268e085423d83631302515c1518c6318c231bc635850782060be49d942a381ae52f43c4878d0f2e1f2c28382a3195d141e9b9812b02b6333a23dc6a70afa35042a18d3f08f632ec6b98d29012209ec169935e898305d41f991b9033911ee638840d18f1031e6bf83f3018e01045d68d7f08c615f489886b30d4e12cc1e783f3018e130423d85071776260c02889cf1389141e23d86250d6613ec35384b3018e15ec2c08983027601d44df89bb1386514c109894f0a1e23440fd8d288983118c2be91310d661a9c25986250ad60634280853e885315f48988d05080e10346838d0d07e6319ca5e87890f2e1acc34f8429194e11b40cb937328fe3312214ca5b07e6319c06b8033079e)) (q (ReplayFast.packedGroup 6 0x11ba4e8d19d0c1e55aa4e6c1bd036a3ba24dece2f0372382a4dccf6705a63dd24d0c6b708e1267634d86a908e1266679993291db9260e1f1946307f5260621d83fa8f6f08bc3db48df8c7218f446f48438d7a48fa3e5c1df033d1ebe8ee87208f231e444e8851b13391e46288852713411e1e4e680410f0e26644dc851b2a8e26f23c3c52b0a4a27323a7c5310a66266a313c52b0a66267a260d4bd080e46f2251c45d08ca1ae221cc5c50cae18e436f8873116216b49a0895928050eae38384a2844b001c1c086250c2a0fe408f83ab0d02064c3c38191098216042bd9335000e0e040c980c708721ad40c8862722ca340430a869f0e9e15f46998429044a310c0978add16fe0d24626478787561a0408f819319fe036c644813108511a0600383811ab9130614a8ce6885300ec2c0857f253d0eae0038381073b189430a8400823f047c06f80d918be486c63942a3800e0e045d9411f81b2047a112c57d0afe5332063c3d70f2102861ba839c800f35fc06382a3000e2e245ab40079b5a031c1128429000e210c151854f0756028463e8c4f098208b411f823b13010eae2148843044a031c1d58c4f18f2490463843ab818e10a430a862507fe2f240d48d7f044a0f443408d8907563372340d24119a651fc67740a1818e001c2a78225085202844218159006a012c3bc83b918fa313c260c4c10f121e5c9b98db519c651fc67b44c1818e210c30a862507fe31f462782a30af61604a5e92fd04da2e34acd8d56885336b46bf83f3000e031c2ad8d98814335fc42180c70f2a0284003822726e610a41f984c12266335c2ad8cda8983001c0638cf10ab633ca214c007044a031c63b8c6518c6153ca3f8c78800f031c4218159006a0a8c6bf800707e62d5c2148a6509821ea43d5822718da35d463844c1818e35fc00383f305462d5c3c34429818e35fc00383f305462d5c4218159098210a4a4a80c705462d5c42181590f2a089c0958c6f05920b449b38c688853031c6bf800707e60a8c5ab884302b210a2260c0c71afe089400383f305462d5c42181591a8a10a663d9495044f36ec3ca965d0165001e15186250c2a0ffc26087af000e089c6cb8d53085208f46b44227800e0a8c3408227048208fc6a446819afe15f41e183b917f1089e260884328fa031a003c6150f5e130431283ff0f96089c00384299306012c1da8428844f0a8c2be8581045a089c6a14429818e210c0ac88d114ce33d48998ce0800f1f2c21483b5009608940bb861505461ebc2608d7f0c4a0ffc063884302b20f4402080c1222a284c4688a67000e33ac8998ccc88531f2c214822502ee187430a82a30f5e1a042608d7f0c4a0ffc063884302b20f44020857d1306030488a92eb288e001c26390a91a95260e6bf822507a2031c6c5924107562e0a003c035078619ac215881f0f2e001a3e5c429044a05dc30e861505461ebc3408d7f0c4a0ffc1e880410afa35346cb823f0182445469c80490f960ee46c190a9098e4baa3e5c0c70982185431283ff108605644688a6719e244cc66b44299b3215f46bf8225099642a430a84d702ee187415187af0d0218941ff83d1008210a462280c1222a273a3d7c2251afe1ebc38e967a8f5f13046bf822507a215ec2be89830be217d4265822d049e42a43d780c7108605640ea947d0f520ed43ca87ca8f5f210c6b18d231b421eba4c1c2a30c3a185434147cb90863484a6f8d5e8f5f13040638787908605640ea44c18546031c07380e51a990bbe07281d4854735fc112846307a20104312861505de0ffc07e8791054632f45328cb50982090411a8cb1293232b2260c0c7054635fc1128463098232c40af82ef18c2037c01983d10c2a18941ff8791197a1f2c02587ae8983031c1778d7f044a118c1518c6101be00cc1e886150c4a0ffc3c88cbd01fa010477391c11902013c0218053297a328c65a878902a64e1a151c7cb1afe08941e8861508c6189417783ff0f22031c35a857d0d3e130406f80d918f6317c8988d331dce31c46358bb705da31bc2ce8c6905a22ddc21884d7054513062608787018d13066bf82ef0afa2efc53484c1226231c2260cbbf14d2260c06381591afe08941e886150c4a0bbc1ff87910082313ca5e80b3011e0014005877f179206b4260804f0756455408a8cee898315f489884c0979308946bf857d179244c4a748cee9793324c9208c9a977f35fc11283d10c2a189417783ff0f22031c63d8c4f297a2e3667a94e919392e0e6d881ad19c129a602580c702b200d430a8d7f044a189417783ff01fa0f4402083b91306299c3bc877f0f2a002c09580b30592318c5c6804f18d24704a6f8c6e930718546bf82250c4a0bbc1ff80fd07a201041208235130631bca4c8c6a930735fc11283d10c2a189417783ff0f22031c97e826d2cfa34cc695478782b21e1c3e5c2ef018e210c3e58c7701be29946c38983177e33ca532d4cf1afd260e0638d7f044a0bbc3e58c7701be0f4430a862507fe1e446d5884302b200d41dc8983193252f43c48dbb291632cc1208d3d141635924c1cd7f044a0f4430a862505de0ffc3c887cb1b5631dc42180c70082013469994591a7a2f2466d47cb8c2a189417783ff14ca53a46bf822507a21854231862505de0ffc3c88a651a663b9c5db8d2b0afa44c44c18843018e05646bf822507a2) (q (ReplayFast.packedGroup 6 0x299e00b91ba92ab005c4aa4343802e0d0a1f0c01707c112d600b84b494cb005c8aa4a17802e445250ac017221500be00b802e811b005c04649c582ae2712507c03304ee464a506c27704e636fa502cdf304ea3f2a446c6b32c5e001a3c0d6430f0222324fbc7372b45220e2bb86c7056a220a357c6b30d521abc350944293e753c4ada49ef802e0f548d349eda42a07040d78eec8f8b055c23f84070f892796286913a93c718ecb1e48e580962392150c0db0541089e06f82268f0b012c3c247bd84661ef24dbc2bd240526d6396914a8eb71ba43ad48658a9221924cac6bf27f1062605481888e9318f43a4437b8c420dea20bc65d082d264e29292bc8b4b1af42d2498f8db6440a4c5c15125cd26260828d6681430ecc05044458df659421efc44507bd260e32b933c93031b6c948497b8db64f62484c449121125e629d962092cf1ccca9346d98c921b624afc6212be1249e36d9528922311d49c247818d821e02475c039290513b636d93f680771444276400f802e0f641298d2e801300243c480b3000a003c01d48e581ce3032471c773219a0adc9e58603065d02f600b8393089e12d41f080bd080123367948e6703523ea243ec1a31c29189e37e95728447571411193dc8837112426583768397251c49188cd0a362444313805310fa10741f190b9298623ac20d81cb080e3e520e5c17b030e24341ac81cb22dd106e49188cd10fa189c488841d21720f8ca6188eb11c6106c20f851b0ab607440d481ab22de22b43b988e50c865604028804d1c7a010c01080752536084471c8037045e462c3cc819126e63812472ca0d251627ca471c8e30ab62392475c17b031e4a6c0c395810c8628344f9898f124e23aa472c053009a013c70584071dc1238e029804d009e58b478d487d922223344af89670c4e0f8ca618187253605ec85c80c91246146c027897912f6190cac083f9031e0e04472887d1402238c7ce898a90fb21f44ca8a11002a25fa472c1af03823b8a43ec6390d86014c028916f116225642c385b90b66239443e890c91cb23bc2de88e492f7014c0288043009e01d403b85fb212641dc7918ff5077208d453349678c4e0f8ca61804f12cd25e6225921f121215124b3cf231d7a06a40c68f9e92bf0134730494b820624fe0a893ac926708c491a82a092071a6c35084b2919b244431389a71206112c870817b25324a6c4c288cd124f0d6443e49118c4e0f8c8ba490980a6013c26586f7096523ee0d781ab1c2d23de2ab8f9a8c4f150c31389ef13ca26dc28788f70a0642e450b46278a86014c026862711f658ec84f899f0a06240e85c89b491f7189c2a18053009a58ec4d148f780a601347324189802e099c0c442ed8db60bb2254c499256d05a60b48147029a12a49db48ed8bba44e246fc2772159235e00b90f491a3005c8f048c987a24d921c2c37507660e1245ec3bb0072039c0af877890c71df43e5c78929791e1e39d82bd28311a962d1886308210dde366846c85d709ec9af42e9879e11aa13fc6f70d9a59220fcc34704b60adc0fd86c70c76228c450889b12b21f0c3e890ed219209fc140945105b60cd41df823d02b6234203fc6db05d101f61de838280f70a4414b81eb042501e600b808d2382094c390406f8c7e178ca764041802e013c352403f802e04ec36d82eb27b21adc460403d8bb619f201dc0390776494200bc0170db600f402089a12b4100c6309894a802f005c03c807f0f96260200dc6c52be500669f581fb21da358200bd0b900de00ec01f887f217201ec00c801b00fa005c4af88ed141e0d3489b832712f62ddc4fb81fb028e3ec200bc8fb007600fc43f90b900f6006400d807d0d8200c489b832716ee1f2c53294a1002e051c4c489931192259c1a681fb1f6100c601d803f10fe1e1c47b8787217228541a68b77140a07ec85c8787142a00fc8f58c5113da3f1c28189e2802f006c01d803f10fe350403d8019028e01f489b8903002e01e406783090dca22f415b873306a600f401d8031007e01041a393eb1f6237b48108ea51ab63f8c7248f010fda07e413a91c300920244081900106ee1dac1b287932a123dd246ac6c725f1234e29c83a68f233ee43c88dea91973ed413d8de68f2309ec80747878f0e42e449f47878f961e1c3348b7e8f0f1e1c49988d311962ddc8f58c5111be1e42469c03b007e557c46a485d8cc255e23c8c8d319be235a3c3c78712662ddc42e89271212240c3618bf88d130d2c34447878f0e24cc39e806f007e0104633879111f6432c15a8309069a22843e8885b05aa590c0fd85b90b2e249a3c8d1eb13051e1e632897911f647ac865889b21621d444c1891122a646543c3850b24521e42633c6bd0d8a257a632c9790e7a01ba42ec6db10b9318e15a8b5698c321cc8a495f298bf195c1ad928c98af43b4858851f2a1531562b383fa80df190c0374c4f916221b42734bf98dd653525e4c04714cd2efe37a85d90e3d2ede32b863528292e3637594348f9700f401d87ca97130c2415a82d48f3f011c3cf4b838dbe56c24eec5112b8926be28d9194930742e4507803f232227dc31c8b1700f200ec020807f135e337c4c189dc96ff01fc03c8981807601044c04b77807e010436b863f0b312d5e2bb91d094d309dc7db4a6580f600f4020807f0d3629923a3c6350e8d299635486fb09c6) (ReplayFast.packedGroup 6 0xcac3cd87fb069d341637e84b29a030c3417f81570e191e062bc85c10f0133fe7668f330352387a67dccfb037606940db8e0a99f726640d181a11c2127364de89cd0342069c70b49bd99f627344de4cfb9c3a3b240e18f3684eb09d47208dc104f638d23bbc777016133d60ad877e881358ec20484051cbd33ce70384071d7133c611c823d1f7100261dd80088f231e44502d20f140933be7038e7f036a39ea676c389005d205620e865907ba140c20888152be533ae43d84f299d317c41e691312a71339e18e836c890f10fc2438a828d1b03d4aee432f8696096c31e868d065d338e0b980fb11a113be21f852509dd1a2612d868883f3228c4ac81f90925337612d834b27f9005e026801699b707ac1074cd98d461adc2344cd7878a05842a984aa99a700d4a264cd183d216a4028859122420f84b074ccf874e49a4226846e999b4edca094cc98e5a4b0a663cacb06122cba4e6c1a31399331604395e8996300946584cc3827a22a40d081a91c412db679682fb1ff929fe3a88a7516da2a0253aca7f0a22145c53a4a7f9512143453f4ba18dd61b9c3748ba0997b15747ad4caf856e32ba65dc0ef011932e665c8dcb01c23a6a65cc0e301d2372265bcf7b206615748184cb58cae587a0f9c1f304d632c601182c6995f0ad45ca4cad80a209240464cab842e4fb41918726993f07b410a4019856e0d1c00c4c9b84b64f6a649c6590caa2bba5b6c52314ed2d8e5b685110a2e2d8a5b6cb6d0a462d925b5cb7d16e614345b54a699be229a4139827b1bd129a65348de098a309ec2c28a26981f021404582b097eb1bdc8884a0d9e823d6c3358f6484eb283471b82751b892fbe5cd8357180d2fb61ad8aa496af00e401b80331bbd280e58d95df06ae2b124facae506b62af24edc6eb05f9271e2dd95be9383147428c8bf4935b147c5f7472b97da1caa432c027005a09aa395c72b10ca30ba4d5c6c506924f3a2fec51f27e50fa61ac851f02fa17f21f3c3e707d200ba4d2c2bf042107fe0f3822f03fe4d449b94997847a32124bbc3e71925137e1c784de92e71ae42348381000d2576371914710b64bfc2d184770e11254e18486e50e19250e89b824704921c8249ec8952c8524e646b91c685db093c12a82ec924b1adc86d491b94720d2c5a54915856e2d5a487d54308d9240626584c7162d238e0829664917701fc15f91369167040c6b34885806603848c5485f8692238a42bc57b0d961ae23acc2412a351d5e32594ec8e6b0dac364c24b00fd193628888b30eae144445987590dd21444459932127e6217c42b8b2f0f822c9c32f86f50afa303c5f887350d92193422494c90d71217e45988a50a22140c98d4857916614443ac86411166144432f885317391f3637a85df11091f0632d95d08b1f0314aaf927e8b170d747dd457383b6075c2f744e18c72162a26fc0c10119114e10180bd08d10bc636684d703c71bcc391405f8de64dd2001d0b9000624f202ec0f50561000e0f1800300ba017c46291b71405017e02f892480c718848d5405f928617a4365892b0072001c02f8063121e14dc2dc8915082e246a031c6cb09ae4bb437991850e45017e3798737099e14e4229892121a901760f1800305e2269402e88bb0d9624ac02f8531132e1bdc8fa871f135616e426f405f899e14c44cb405d9256000c0f182f1134a1b9c2a4805d00be018c01c88bb09c226ac31a8873116221b48db85b909ce109c40f8a5b098a135c1c9907089c31b2c2f1960529fa299c2708c9e85e3078c001892b05e215cc4b9865b0dce4b8445888af2346168c2dc84d70b1e1c9c362831d12a5163e32d86e7006e00d43e891470b4616e43938303063a32b44a945738072001c1ca839b1382133c37b92e30d9a471c224827f064a12cc0a390d525b600a42c78caa85e324ac0f182f10736196c37391531162468c9f285a285e30bc448a44df8d96196c391871f06460c942f484de85e3242426786f725c647d4365872306061c7c2dc82f10bd20c94191865b09bf023462884df22d246641a9850b1f9215ca26fc635116221b4a02866c85e300dc01a897712ba1b1415a82d90f9a42c497041e3800627d40f19227138d078e00189f5125626b447091b713b616e420b4003a17224e4001893c83c3112c3e0400389ae137c00184310aea078c0f088b718d5000e31c8c9b10ae212426f84d710f6217c85885831256000c02f8037116e24c44808ca90caa16ec37791c7261e1c9c2d189150de617d44a1824f05e132b615a82d899530c941918c5118fa15d2178d1ad0cda0bc47e84ca78e3a0dca651c31d2c11327e1928726993700dc01c858b8d86162a647c0e10462323c8564c99a6920b4c3da87991315325e11882f9192b0b349d948178dda0e6c32e852107ba10fc40b8410802f005c8e245ef802e17ba649c0172afd324600b94b8991b005c8f44687802e1a1a61ac0171869236600b88d88e83005c3a04c8b802e434a644c0172b15181600b86049907005caf34c81802e54f263ec01721ed31ee00b952098f3005c68f4c77802e476263ac017286131ce00b91b098e3005c8e04c6f802e49aa408c017102131b600b90f098d7005ca1045f3802e17ca634c017250d319e00b93d698cb005c90048c1802e2302628c0172475303600b91be96ff005c716492d802e24b25bbc0171a5d)))) (q (q (ReplayFast.packedGroup 6 0x2ac63d417382b64ebc18b40b9810a01c405c9515040a12d2094c13b255e11ac35b8123a6da2d6a05dc2c10d6e02ec46041198bf258cc0464005853a04ec16487e70b8e283400281190cd63af408281290f321e2c14d4119859237f4763810502521e643c588df20b100163f385c7053a283400285c902e604ec16480f3113219ac11f8ebd20a200d408281290f321ed408c8f2302a2048c464824d192241dc14f879a9193414475e86db16b635347e74123913219ac09d87e71d7a04647918151008e00d42e49051047e171c14e8a0d000a0b2484483c502460a7e14f8d0706c6418a08cc2c9113219ac09d87e71d7a171c14e8a0d020a04a43cc87b50b9200140278d3f1192093408c8d389193414475e8b5b1a963f3a44cc5c901e61f9c2e3829d141a00140b9813b05923b1c08281290f321ed440388991192424c0748f2f1a9e09346489081076a4e945e4907504620f4467e4d4fa0b23b1c36d8b5b1fae353635b82732692243c67eca172415232644c82c902761f9c76385c7053a283408281290f32201c3da85c901e600140278cfd1192353412694731a320f4484093a520e9353682c8ec716b63f5c6a5c2bf04e64d24b14920a91930ed41dd9081119241d267ec7e721252266164813b0fce3b1c2e3829d141a0414094879d106a1724079800502e64abc23586b716b6093467e8d4b2126428484e90811e5e155c0ae83c11131352e2e48d3fa55e1124227941299fb014c1e3808c8b8f00142e481730fce04ec0c78cfd0cd608fc75e8df720a2038413b91b91e462f243bb83b10772171c048907726b639840298fcf01da09340464cfd859237f476380e120b209dc05b87890f2e262c0948cfd1e5d34b60d08f228b931f9c8848d3f02761b6c16485c91a9619ac75e908f1a5a153c83b9091079612541be4d4ba126156c85045c9a212352c33585c91d79352e88485c91d8d352613b80b69a7f1f9c09d82c9255e11ac22492691a7e19ac8848ebd20ee34b601a823f01ca05646964d3f8fce04ec1648ec72212172469f855b0aba425a69fd08d0ab2421a022c0451c2534ee081814486fb49a41d3837d08e1271602389c4996703946594d259e5e06a47364d1d878a41e2666c1b103523caa659c0db1c652dae73d81a91c0d1f9e33487e701f62dacb2b8bbb827603ecaf7846a96d7077c3f34a6b82761b6c53583d507e646dc06284710d6e2d6c9a3824d004251ca535c13b24e11f9e002813b033e03dc3f383d502ee352c35b91b7018a2d6c9a3824d004202323f3c13b039b49c40cf400596d619ac00281cd20611e6e0258bba88fb036c0708dc2839b073407d866908fa595c2b592ae8b930564095912d05dd11f60028b6b0cd611f4818456b8d6e4bda23ed62b0a921b6c09d888d000a2dac0e6856d0ad635b47569395206640ec66683c51e12040c23e8cd486030564535429b8cd60a746fb905111be28320e6d2f70d6e352a002cb6b059208fc1808d3125ee1adc335829d02761b6c334890f1a3a001406a843b06e634d46928f2305f23fd2002cb6b039a0c0497b86b702761b6c23882c9047e056c095879b0fce0c5c2e487990f161e5401a866b0536462c659804b000a34ec6a583f31a6a34946e98ef504ee02c269dd2f71a7634d46928ef69a7734ec7c94d1d853a58223edc3c51a390c065b5866b039a4bdc35b813b0db611c469f83010fb604ec5b5866b039a4bdc35b86db08e234fc180819f1a4a34d411f82c91cf605547598dcd1d2e09dc17c83112af602da69fc13b25ee1adc36d8471033a0fcc75e47db81b603846de804d014600fa180c18f07e63a1a0e6c15f01ca2dac11f82c9039a0c0414dc12b17921e6c2e4829a860319ac97b86b7039e352c0e7813b033e06a40758e02839b073c09d819925ee1adc159897b02be03940e78b6b047e0a74164817b1a7e00d40958d310f321e6c3ca87e70f520c5c0ea86e50b9232cc8c5804b008a35241b4835306021f6c3d281cd0a9e34ec78d4d3fa5ee1adc09d81cf16d619ac69f8d4b1ced34fe97b86b7027625ec69f4d4b82761b6c0cf83f308e135162928a2096d72dac09d82c925ee25ec35b8d451ef23aac072815902561e543d481d51a923c1c0d081a91e8e392ca74902f0ab640da6a4c13b1a7f1b6c69f4d45a5ee2dac6928d4502aa08f435b813b0db60b240cf84711a760fcc6a480351a624dcc17c87991eda3fbc4728ff29a933a2475d8ec10ab608f474a8e8905f2598a6a2cb6b21be2dac95282c9047a2dac6a2815b02561e6401a92f70d6e04ec36d92af08e234eca338eeb1e3a23941f98f209a77014c69d4d45a5ee1adc4bd813b0db639e469fd13f08d934ee09d819f1a76066269ec4a7029d34ee35b813b0db60274238837918e52dae6928b6a9a7304ec36d890f28e64aba692c13b24220b9a5b5d03d16d60a7469282c91a7234c417c8ffe9a7304ec7634d3582ce34ce4bd81469a63056c9d8812a96d7075c4bd81471e5d2d8e5b18b6a9a5f0f2c24e816b09c534ae0ed808c8e6b0c6439a4c018a263002694c3bb06ea4e8a693c6db05c21ae2692cd251a4e08fc1188fe49a4f34947ec8235200d34961198241047a3f7a691cfe70462402268fc1e9225d346e166834e89f318bc27c9156870b4e441c24d1982d6324268bc2412af9343611c94b49a130a24a7c4d07aae2) (ReplayFast.packedGroup 6 0x3962683c24f24d9330e6838cc31c4a06a47694cc38346068470d48a981de01e23bbcf231d7a1ddc6fb487d9b86330c43e88a890af0234a4485f500420b1c42b45e18bc202326bcd1091ee533363408da0992f040c64b43e5999a35e2056c3e50159372e8c88dcb22e9374e074815b11d5372ea1d837a9b9316dca6b81f1220926964d2911c9b8b0f846768d92911b22346d049a5934a0b9a022c0470089370e6618ece9b7f05dc1934dbd81164e726dcc15f11d536c6a7a9560955710fc5554dab84a602e2146c285051a18ba6d4c619257d23d630995b28a0323d42804da587960eb26d0c46107f5367632883fe947f096ca224a3583d6085240bca37147e28e440b8a34871b1b5c1c64201a91208026cdd42b01d60672147d48f07f50a1e14782869ae311740988d709b33314c2e0834915b9297e550834914bd365e74d900b20060b346984d93805e12d41bf4d879b26361c75782d11f89364e6c382cd05963a3a529c349069a294a62dc63528163622629cc5318b631326c8cab10b8a2ada6c4c6c52b69361e7de8ea705a6408a2fdc3d9230d011602580448a03140473781551d05021e1ec85fb24be021c6b74d858a76062a6c1d65707f535fe01395549af339a40d68e189aeb067c6b9c46307f535c6ab089f9220935be1e592169adb12542db4d699f263a1c7c6893f1dc52666075809b813626624d0c6a31341333e667826a9acb113c22595aa9ac735741d44d618c3654b26aec57f23bd353e1ea939890d706444354cfb836e3cc2095d373025526e601c80e71ab907ce0f995489333266467d8e1d03823b22435c9b910d504ae6a7812a91eb056447a4d5f815600ba6aec3bb1909356e11e8d57859a05ca2c2ccb103150e1e01b8585077e0e1a6a9c59d1681354602882450119353e6a78eef05a63c024dcc9b9059a0b447b4486b90d63a0c1658e809a9f0b341688ef09a97352c7a04d4d9c8e3d040da8efe9a973dcc0d08efe9a7f15741804d3993da39647c581a91e2d34b607180d71cc134ae01a944a8fb709043ed461f8db6184c30f82e50b3133fe0128ccf8052062a65dcf631cd606ec835498381ce260a280c15b02b2054476c4201a90a062a05dcdf728f2398205cc04d1975026e67d8cff035e06ac7044005800a04ec05d80b9255e031435b8449033e06745ad92f7263e08041b3809b1a5502e633480b907aa14040ef8bbb83b610ea3e2c35515a102e605d80b90a0255a40ed81df03ae04ec09186db06ce0d940628a9725ee25ec0ce86ab0d6e1c8448784e3290a2ddc0c595930395140609d954b0175048e103831905cd026e026809b096902ee09180bb01da04ec280431385f20c4a1e3c3c721260ee483b43c787860ed484040bb824619a40ef80bb1776082e0ed81df2cad02ee091813b0176001436d8669078e34b495784490d5e333c3e2820a9a5b04ec0ce800528ce333c3e28ea2999f00146f543c783b604ec46482b0841711ac10583c7199d34ae75187c51bd529ae06b80e31c851f163e287890f2e4dcc77f420b9d3a3a6c74f855704152326125825105cd1f16a5e8e468177048c05c818f01761f144648a6b1a5523261b381df000a04ec9ea92af272a11244644d2b824602e405d87c506ce077c09d818f000a1b6c695890f09921aa422588c98d5e23242a0829e9a57048c0eb80f30176063c05c87c506ce28341b192d1000a02344868367201e0cac87f41238276048c0cf450589d21412091c0bb0245341e79c8e33036a3bb205dc0750176181a091c13b0246067a63dc1a9035a39125d0ce6103523c8a47ac15f02a639ca091c0eb0246001447a845b01721f145b5c6690d19260e06c8e6092cf41a42ad9062924b2dac74548f58276519c0cc47c582760b9c97b82bf236e0842091d2af0d6e048c303c31925ed048e05c812289bf389c76b81c31ee1082e74e8e9b197239c46ff87c51d31048e95786b7027611ac0cf812309be00848db934682474abc35b831b25ed02e609d86690172106c09180c5033e0674303871d07b2135c26e8a9704160b9c97b897b049e1adc2fa81db290a02340c596332a39181e09d8925255d077637889668247048c05c412983b20774046412382761b6c18e90db05ce1adc15f84710b22566a05cc669017204a409190d126f9171e1ec84e28173171c09d80050cd20c6c09483d90c0e1adc227844916b6052c27181df21be067c34680b9244a116a303c12926fa04ec36d93c28b8f19a4091456b8ab6405a22dce471ee606a477f429f9e823bfc0dc901c824704ec36d92f705ce1adc2e34005853e0c7400241198cae139c5d0914e800b001414f8123089215ac1ec817709c6077c091856b08b619a4002829f26fa4a740bb83d90892233c22586a90d6e095485c85b902762d6c0cf8199017205ec08c8a17011a260c1bd9175083223d430388770cd923d631a863711e9181e48c891f0c0e251a464c3632b6d15ae00286690251048e002829f0cd24abc9be812305be4642091c6690276001436d812308e10a7e2b58005053e19a409d82e7049e0f6454b829d0db6232463d447d82e611f267ec1551cf531eea5785f491931724b19960a91333c247a481b51c991f9e7ad8d2d1f3d17261b981751a55171e9b68470853f1b6c14f87230d564bda14fc56b0cd2001409d92cd26da0b9a14dc7370cca)) (q (ReplayFast.packedGroup 6 0x1da440f8b5706c20d740cd8201045a01141f28c7b10d6385440e481f8496230c4f747e780060a7c643428f853e000c231828e8e2f01e40018717292603ac3f38817832214023f3c7170f5f064c00147178006118c14f8079250205c425c8669292638d485c8031250646dc1fd8c870ed210641ea948f243610cc1ae813b0a02080467f8373299608543c883e5024e205c6cc8a5e85c3100431681f507c10a7e03c800329261c5c170819103260a7a38bc07900060b840c99493250219a41b988cf0322135c26d93990fcd15b60c88cc289bf0c741b942e180f2488c00184630061000e95b8002853f436428041f387b24372001c07925020b84001829f1b4a436426f829f0cd207cc03c800305c203d42b88dbd018a0ac20f9c2e1053e01e494080eb1b4a07cc26fc3f318f615b4211c1b1035a386a0f9c079244655141e8862125021bcc97680030cd20d8436691750f5d000e211807905c2000c14f881f250219a46d280eb2cae011426f8e3507e615241f28c7b03e621ac11f8039111a31ea211c07905c2000c14f92810cd215c49cf80eb0e2d000e14f82e100f24a04334870101d63694022842307aa03dc21d83f30a92000c26f8373119e0f9463d886b047e2236072888d190915b663d81f320fe3cb44a58ec488470b8407589cd053f01e414f83650ece4bb434d86a903be4a5214fc07925020a7ca4782e101d619a40c781df273e37f214fc2e100f203ac94086690de64bb4911835306ba0d8c6d2856d0c2618840c781df018a0fe41e886cd000a45d439085f5045a37b414f80e914d6108c4e34a6b808a33bc62a8bc9020a3b4a204c4092c7e58ea4dec2030b3115b61ea856d2731207e9cd80f70ae10b8695b82e0903b1c4464242e1833e01e433482e1250238d4a47939307f63694996876907a20d949c78de71b86152453583c7137a1024213881f103a1e5c6dd9373297a386a1f2c3e51c6131ee7768fad038638ca62ec0e101c6405a62acbc919ea3c22535c0e114d526f67919091038639823bbc7771fe1137e4de84de94530aa41538200939b0dcc38e8716937b31ec7068efc911b05640a98e7a90d70efc1dc906e901305640af8eac8a0326f44e6847d9da606b47b142e180f2488c33484d7033e4e4c07d895e80f338b403c819100f20b842318c55190d10861ea83fa85c301e42318e2d09ae0fec0c684db0cd2215465386691c5a01e423183fb09ae136c42a94e90de600c43b28e2708021cdc232839d08ba1ae419c813b0ca24e2c9368649031a51fc6b88791144e28a42dd8856824f565c7c0408785c2093c9b74079901203ac3348e2d00f2049c1ec8ddf10121a0471a91af0df210840628005010e14dc1ae95aa810f38d433287371b7a021c71386492322336c317442187b21cdc015811d0dae0e9c2104127a36e42e4340886b09aa136444685670ad214dc2a48e2d101251fc39b866900ae1c5c07a8d51000a55849098da51a721d7c158822d04a214041ae95ab08fa04042308126911b0314404486b901219a46a780791b7a4e6c4048e2d28fe19a4062818f05621c5a404c0790cd221ac2b3880890d701e40cf8ddf07a20fea42bcd251f5d10861ec925e80f3135c03c41279d1a049c1e389831909049e7468501008a3e3c745886b1ad2049c3cc918b084203745a38e288e2f35e4692845b0cd62e82124d2331a7101e6334807907aa4e64124471181b2037c6e3424980f20f543798e2d0e6e19a436682490e2e1d8429f84f708e24e2c1be868107261c4492985f48eef0be478f4717a35e1d9421d803107263172124c6cd0de61c841248363033d0926716807929d20f54a3f8669087603ec69c41f39cb606a478c40799c5a092426e818f03e61c5c38e83d90de61cdc334877706ba0dcc07a825300f200146b2963310ad1dde0c7871d06d909260f987170e3a0f6437987370cd238e43b082491c4e33341be917524a647741b9447d823638f2124ce390ec20d4c0f987170e3a0f6437987011c5a51fc39b83651c4e22341ff91751b3a0ce4a15837d24a6447c11688470492093c3bb8cb91b82361c23e8d969b83038c07480dd1b811dde1278e410eed365e77d8fdb20060be46cb4e41849e271c3c8841d143d38f600285849c7307cc38e836d03e61c7426e86f32b6e38b439b84f7235e0f6433495ed000a076c1b5825310ad07ce7168e3d013a38e437987370d9a1c8418e8e410ec20d741b0946b023a062c6b28887253607cc2384e418cd20dbc062868c9c7b38e40cf4ba197423e7a3bbc7911cc237dc04887769c731bcc716818f1c724e4c3b24e398de61b341b187209c5b38742b48e2d2aba524c6614e379ef63bb417c8f6e9c6b0f642fc824f297d38b670e85690331389e1f1853e9c4305440ad8f089c3b438429f4c87a33635ca4e3ca2516262b6455789c71621032e64383490195321e52c850314ad0a5614a8c869c33194414b4e1582a6057c7844e139e5e3bfc3358f229c0b19ac8364e0385f60be48144dff9e2e3be417a8f089bfb28346f68d4d0cd63cbc0da8e6c9be303ac6614ded9cc23d6c0da8f229bd305c42e3407981ea01e23f3cd79141a06843f38d4b0cd63cba6f0cde11e723bb40db8f8a9bcf37ac6fe866b1bed37866f08f5703563b4a6f0c1a524b5370e6e18ea29bbf15a49c74dc39d8e19ac75e4da18346) (q (ReplayFast.packedGroup 6 0xf3c5dd407b8ca201ea300d1470c0233aa437c25b0e6621ba781c2b905f9365e3638d9690871704af9915114fd1db68758843111e18043b64efb8d9a49ea77bc5b9072a210456e4ee39b4a3b8a4a9c6c112a53bd68db8a269de3299c1b54eef8d9617a492445898c661622773cee70a4e148c5f84ee797f614b460c4ee58de2318a392c6cd0e493b8e8d983ae9dc318fc3414ed9ac064e9c76bc43105613b4ea6d872688a71b3426b91910726114a767c5b92c8934962bc8d249d93493cab7446f8d5211ba384c6bd0e113b068c88351040602f25c8cb43002a2e4275dc08d14ce23b24aec6cb0e3d02f632880bc85e755bc179895c9d5719247554c69a24e31a44c04eb1aa7619b2757c6ab0e45183630684f49d570e4c36b95349993171424946a587361a92306c7330c192dd63628cc88c331b143618b7487f318641fc4c678726319a754c5211805250e0f889429d4f099c16181f48c331864310867c9d4b1aac390488d911a404274fd245195a029a74ed6292c0d0a4e04882929d3708cc11e8fe09d331c4406b8e329d2b08f406d8cf49d2309341074e8381123a0a667c0a9199d3a3e2bd86d702393a267448e57036e385a65eccbd1e71179e12780448bcb179c2f2808c9d1b07acb2f4099812602646e34e898376395e72b8f55036a3c52737d0630aae41a2734c3d31959301e1db83c520b5009ea59802729551c6600e8021018a09ac1fa47138e321c4c35c4b639e7238cc0dd8f8a8d6b045c0a746ada0d606ac79645ab8d6a1a7c35986ad0d4e25ca069d0b901a50cd625a92ab005d034e2a280d30332066ca4980eb0a01034e19a85ab292615140c180d3180128a61a68a928f5f395c78a81a91f1116ae0cf854501d645ac60043359cd226b42a285ab1efe0cd47a887af033116ae19a85ab1cd2437c66547afa926068478845abab2a0cd619a92af02761adc235819f25ee181c1c780c11cdd0cd65148e3502f639a46658c070b562d8c3d782b704b60cd48d288a71d12432c6254e89a19644aa603ce69145215146658c06945338d467f80c50ca2067c087813707c233b4a9b8e4b1451301e501835f208526b64d68c230a5e301a4dec64b13793a1e16d87d58faa1d12665ce891d0e0d346654e8996f62d341a58a3a9d0f2a441a38bda846f08c411b8fb29d07020421d4e81851211f273bc1571ced39e6120948a9cef058c76c4e7382be054c7814e71a1323ca423f907c9cd339a42a74e6f86360232734ce350a793996354846899db19446d490c5080209941308cec9c970f3c2004e4588960dda627cc4f27e538e652e834d16a1370e6e18b329c1b38e470685570ab23e0a3e2c7c513e91f6e0b187da9c8705547724e4187e638f60c8846a86ff0f3c1e4837e9a1b18f4686409f8c5e027caa84e399c1a417c2ad8f849c6b15149414e319c0a0d645538e2f869a2872706d06520c215747c34e0586b22b8a6f3c6df279a1c2a2a8c6bf0e1515362a68550922b1ccc48a45559bce59322a7c54f1c090cbe3669272864343343b9832e863f0c8418f45538d421aa438f45518aa238342a98555210515467d08fa70aa23e6247bc5ef0e3d15362a688f69c5b10d4217808c9c5307ac12592ee9c1f09840174e0da116157484a4e059f5242642a9909e9bfb112c27ec54509f937b683385591f15379eb258fa50aae3e7a47bcdfd11ee3e8a2a7cde71bd915362a5854f0a9a3e5a6fec5590ab6421241cc3dd107258726f6cfad0ab2426a6f3c54b0a9e3e922d5c5ab17b935966b28bda9bbf38bc0e08ee89a4318643108682870f001c1c388eb1a4135966b28c4a974f31245ec8015174d370e1ac8ade9b831924a9a4d99800e0e04062839c9b2f22bc3e888b112b207ec53cd0c914f20b6a6c5cf272aea3d7a6c3cf1f1e5e167477c4d5f99fe35fc08a8d5e9af30f641ea868488430f442104d71800e0efc1d98d8a9ad31b7c360950706124b1a6b2c0151751353e8d294c69a7708042804d258e5e1b9c9239198863f0c7c0464d0d8c72289a00cc63b003133be4e789f0915301344544cdb85ee3ab2666d64f199a3e7c2a79090999b15342ad8fac99731bec3b34ca78cd22152644c35513e9320e6418c89036e06ec70d4c899c4a07047694c839cb23c5c0da8f5698f73204a3a4c558cd24e2a600cc7b0847108c8eb400981c600224f9c65713e513061da84c097ef383caa64bc982b634324e0c51f13810fa628183e8975b0d54ae94a7f8c6a13ca2f5c3b327490a8611882a0889b054469d438d889a0e32104c5eb041124ce024893294eb190c64148c18d6e2302352c65d0d49274628989d08983038c26044398d8210e2535c6fd191127367338fa903463d824e3cf6f1df206a471f48cf86b227d2446ce0520c521ae5fb851f180118a62ad8f228c2f185c314481f9d8a40ec1688fd4903b038c5d647e7a1224e3480e4589a7be16223d7ca7f14ea2a4a3b4c053005e12d41bc84708eaf1b5c9e1471786720d7a23ec24b00890f9e7588ea905963a421f2c3e7293d08261048756853f00d4872428fa79219c203cc6330c6e289a022c9a5042d00c60188f391dda06e47d6403188fa06840d38f2c800701e40019493006201140758816808b1ebc018c00308c619a403c9281053e1c5c0f98da5292605c414787e70276152426a8571250646dc01880fd21b2) (ReplayFast.packedGroup 6 0x23fc45f8bd1000a24da52bc04f06ca01340934a0ba3b6491453349219242282a2e1c4b90e110e661cc85c322b1246e6d6891b069a0d2452b4dad97aa2a1c1a38b709b33441cabb4477890211dc7924d8d919e053a6b8c005155d35ae00192dc8f0724043a4c39324b913ae32e857907ba1ccc31e825b147e21bc3c1889b09d61d226afc88f2c85315e28f83590692315c42f889b115a430a4e8c50313a121f60cd819901d64b6c43e4d438dee1b3422486b89a4f31e45338682907f170420b482b907e1dd441592d70ac206848c04d1189a2134c778491182863c94488916b02923e947ae81a31cc522ee90888ba9a1f0d9c69c4d038c7a1d1258ec00508722a9a43acb1d10ea2c9c2e28b2896430d2c6818b30963b2c8458e8b1e9a070d1c0028ab89a0343840c0930119ed33f636d86f7063a1b3c39084d30bdd33de1328e0e87d70fc41f5862e99df068c7354ce1a31a0dca618cc31006133461ae92ec997f41ac7c581ad1e2d07461cd81d0993f10dc3aa8a8b2c1204d45334bf38a4a14a45f94c9d8dca4c72647c52915ed3236769837298e3050c6c34c69889212b2621d65322c930c69128c008d4b1bb43524bd185560dca5b1c3612181001e0038b629767001c7b34491800e1242541c00718d11c6600387188e27001c3894a65800e349a146c0070519027e003809e9427001c6af4a0b800e4ee230fc0070c3d0a6e003829a89f3001c27c49f7800e33420b4c00702d1273e0039548938b001cb074981800e27da251c0070945258600394fe929f001c8ab40ab800e02aa48ec0071239029600380a4928b001c4c0411d800e0472172c00705c9249e003942891c7001c98a48cf800e4eda276c00709d91186003846087eb001c1fa4887800e221a089c0070225230600391248c5f001c31746b9800e1ae2273c63509cd1d5618c831b18f11d368b582488cfb186c311867c8d6b0d7c1b746b386b6507a344d3e1150510ce21996468d0345ac69c4179827205e22d2cec90d010bce35e95f31142216c39686550b820bcc2d246818dc21954ae346258ea2233a30ed0d91985185636f870a8b571a8c75741a586a606922c2c3c31e35114e32884528b03476c74f457f82f63a222bec6b5124d07be86b81ee8af71a8c64f4521860633f227dc0af1d3113a615c874c818f0554063448785063a32219c6e51a010e760198c8e870f0edc4e243138c9232320eec35503b90a8e16088c0844b046c2c241d18a42121a08fc63d0d11031e1198312807308e447140078072001c1c086250c2a4ae434040398072001c1c0857b0afa160408f807500a2014c3aa80c71886343c4f88d031b320842063c11f009e089401c875500a601440218075018e001c1c0857b0c2a15f42c082a313d20e746cc8a1325de07441c342a38072047c3aa804f009a33840d48c9c823f001c1c0916714ca04c434040c78072001c1c080c700a2014c3aa8681073a3444509811f17a21872063cd11018e0a8c2d58dad0c4a18542be857f1e8e10cc0038381073a159c31286b309f60f542bd857d0d0213644b08c7d045a047c5e88a171b6a273c67b894509d1031e06382a2823f047c0038d8d1b7235aa274c4e918611a9e03880770875031e01c857b0afa031c2f8469f81fa0f54638442982ee005a063d67f2ce500e6312800707021854200803903261a0201cc0390d4e1a7c2148721018e0a8a30ec007070215ec2be894519dd10a630a85ab007209440bb800707021894a168bb307aa005c020c04106c234e214ac567180100e61b985ab02ee001c1c0839d00720644265813108520a5201cc5ab0e3a185430e867f000e0e045d9839d07aa4e642d5871d1416350c2be857f0a92133c983894f1ae2344401c8cbe852b052c14a49e18dda278201cc00700723dd27bbd2b718013dd608f815919093dc618e8cca9edb129c0a64287849e01fa04fc287013d27ae1e294ee93d32c5c4f485bd13d51d5603b80750ea93da622592951e0d210e35e88429ecf19cc9c14f61855a38b26ffcdff05ee1eea7afc15502be3bb2770c6631dc13a6e95a8aca91db0abc311861b14ce179433e83cf21c507be30d81ef11d9348e25a846c96c71ce488941af9d36348a0d2cb63035e06947124ecb81f20ac273bc8f5052236a488b821295832b3456084bb158933ee73b8ecb19f63b6a65eccbd1eb9380e7f68e031e2d3d6eac38f749e974154829855720a13c2e044808b064d3b2e0d581a51d9539de7be8f0b03423d2a737ce6f20cd39ce26681789c8739dc7398e431eed3d566de8dbe88df1a6c2374f51852257dc14b4f47a2320ea279cc44928ea32442584f37846a1e6a67ece2119f91f1e01a80391d6d1eee17d8fe685431c4474c8dda843b08c4150821d0f761f1a476c8ed226d358e30d916291db23b411544a5876e0ef483744a1894a12846b147258dee132c3924973889225cc2349625095d3cce22484709e630dd41d99471073d1b9e36f86eb0dcd3cae22484b2975f056c5d74f2182de56ba5d7c1551ce91a8634d86a109611b9e3738bae8923126c2484f1b8cd610aa73bc1611ced31ee37e8c7a8bc3134c268808c8bbf177c2f04dc1962e2df459f80151699327e64f81ed1b813c56127820e902b143c40a4b1d8b82171458e4f118892588c2564d63879a358a499c0db12653c1e225846c99d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f439e828505721b4c1b0835d06ca1cdc1a981dd0cc611e458b86bd09ee3d4c67083a289ef0aac4698cca88f30aac14d817d050a0d9423c90d909160d2c0be8a1f1a8a288451683dd0de210fc35e931089173d4c8b5812688070d241a58a18874749947a981270c62284a0eec28d053605f414282b906c20d741b2835308062cbc58a86bd091635dc7a981dd19c22bec29c83a289170d244328ab4880705f431a8403162e1af493283491ae1100e31a817d053a436420185290cb200141d18539000615d420c867110f2217c555810a880718d457986bd24ca0d240028aa8874715bc8be8f76851b0a6c14282b90da60d841b283530a06144c531889f06920a3417986e50d7a122c21f83a3156a105455443a3800a04ec97b8a2b15f60b9c15f8c7503ee0e8c58f88750d610bce59782a7800a2ada146c2ab05360a1415c835314c60d242898503113e0d744698a18850b0a6c1a986ef09ee0a3414282a705562b0c2818513113e286a153cacb15862b3435e8415157d0a163698365050a198c1568ac50c86585c4c684d91a4d0a165628acb050a131c0014299919e44fa142c36521b20a3427b86ef05360d841ae856f0ec21d7c29c857501fa2b3415386db050a303c66294db029a3544ab094f305310a9e56680fd21b21cdc6c682a7181e3314a6d8d512b4e55841a58a4d29e613e2153cd8d0c3a19444a7428586ca1b4c2b7876105090a6627c95a706922d02142c575054e1cdc63e828507d64b4a142c6510c5a0a1420084672a950a36369836106ca1cdc37989cd05e62b2c56286550ade1c8c39385750cde1d843658253085a19442fa828d0806484486b83f50531273637984f706c20d942a489cd14ca2b2c29f917894cb15240018a64939b0d848e348d99caa3e040d18f5289ef4a0c377829b06c20d9429b853b139a2b2c0018a65158a13dc55283491582414a27bd0d90a761b4c1b2857d0a76000c29b8cc309ee155407e938b11b1299639389570aaa2b124e6c75f0da60d8450582ab21b214ec29b86ef05360d9450d8ac10696414c95b812691a70d841b2886592f604ecad5474ba1722ea2377d0b9159d0a6e1ae829b1579166685c8b9686f7000c2b7429b86c20d7414d837b0b3119be64685748b332b7c8e386f30b31195626780028b33000c98643afa50219946b6437b8da60a6c1b082f38de6282a14dc36106ba0d9414d82ab05e62b741d7837b0df2198c2db928121b25694253874a875f4a0486c960721ae009401483af0b32361466185c3a5b606622ccd2810cc6247429f43afa502436429b85990e950dee37c86630e6e55842db837b0bb60e9c4328bb285e70a6c157835d06ca0bcc23c8ad502860ebc61892b70add0ebe1ae8ad50b360d9429b859915a618741cd8d7f075e3c7a179c35d15c20bcc14d82ab17a20d7450e863d15a62b6456a84bb0d7a27944ca8ad709db239c56d42f385360aac5e8835d06ca569486c8ad915c21af450e8ad315ae18f42818743113620dcad6817b13990a6e5e8836106ba0d9414e829b15ba0bcc27686ef15c22b7c2e086350caa19bc43d856f10b6170a325cf6f1ffa069c0d88f3f19c238fa276cad921b2300496d8ad30a3a415c762903b059a2b7c0028aa685e70d7414d8add21f20d941b0876109da303c66290dd05e6563486c83ad0952129c8dc864a875b187442b9583138e35fc2ce82f907523c7a179c35d17a20d941b0829b21f213b460783ad198a2b740a690d910aa0bca1d6d0dd15ba14e42cc90d9075a2b8456f800309f113b61ae829b21f20d941b084ed11a614e42ba800315bd234e1b2835d06c22f4414d90f90ec213b446990d915ba0bcc254814d22d6053c044802b21ba0e9c325c64b1fed0bce71b8ba115c22b6456f8ad50ab60bca469d58d15c22b6456f8ad315ae1af420a464ba41a48242ce902d0e0e2b82276c2a929b2486c27692db0b323a0c8dc80c50329166696d853914ad13b656e84ed0a72159ca798ae109f3560c42b87071fed13b68869583138e215c2ce877685370d941ae83612502436414d88412ac2581c90890d722ba00a469e8025005a303c27c83a685370d941ae836117a20a6c332928121b213b46078cc529b61664325960721ae00a40a38cc3000e33fa325c6f90cca4a0439e85b71eda330c2c68d6f024e560c4e38e371742332c17c855d1e49166632494f48b1b14dc6bf88d289db194427644f99b0a330a276c4ed09f20f34a7a80c507f60ffc2c8955e89f313b437c86650b6e48442c744ed87ae53dc14694d7040609848a1428d855219949408737221a14e488d9269051a2714ab2429b8df2199486c87370db622ecab085b7079a53d427c82e709da01fc96d82bf0b1a192c14d458d89f20b9c96d88bb2ac2094c16490d900ba049cac189c705f2386c7798dd704f602449af429b8b320de414d44f99176558437c86650b6e0f34a7a825321b208349c4858d00ba1be433292810e6e13e436d86f90e6e299408992db2a3e0a6e14d8cc289f31b6c0ca80ab2aa613e245dc24511752f4685c835d15c5295e8b5819891ff42e45f343a3a9ae3a741d18db0917f0c24ac1474b998619de15682af05561cdc67f8d7f199e535c74e95610cee2ecc2ed8a150536446c0988e728da70d74486836106ca295c45f807100ea2504369874b26260ac245fc3490696) (ReplayFast.packedGroup 6 0x15c45c81591cc20ed411387e50f32031c38084e30ad2262c7198e071306118c3bc88030e09089e0298e5f1cc20ed4028804f029e22e470d84831cd611fc7318e3f0466055402b88e5231638cc2b48971083e25a20acc051009e053c4a48e1b00a6397c2418e6b08fe398c23a8e3f00e6159c61e8701018e1f843ca898b0276381a04bd32b0899010611680970462393403083d701fa010204bc3b70466015c27d8e3302b200cc1138778812b08cc17c879e81030b4c4c5406181023dcc2068eff008e025c7a08d4d036e06e4808901d06c640240aa8061032637ac019921b202e317404a889f0f121df468b81af19e2407c0f49256812b025c7a080811ee601840c98deb01260252030c0811ee6103404b8d4d00c203ac6f540619d4602047b9840d012e3bfc7a081b720220d8c8048109201e0b344598799084e075c03093b2884f02047b9840d012e353477f8f41036e40441b190090372407417c8fe12436484480b8c5d1f72227c9bf40619d4602047b9840d012e353477f8f41036e40441b19009201e22cc3cc878b01da013411681af19e20904030808d203e09b4a2f85d70bcd025e0408f73084e02047b9809701023dcca158e47031a3a8c0408f73081a3bfc0a880a28f270b34a5888b28ad7169c9cb4427881a3bfc0848103084e3d02206c167237210348048f4106c615aa206d2db1d463d04082879b202e0c0c20683b107aa0f5c80c920526a611d4997440d9e8220843c9880b0f36405c07d8167009e0234432901310d251ec23a849d0932405480e80a1081a486c723486990ca4b6c23548658f36405c96d83f30339208696d8ea31312403a3cdc79b25b63a8c0e788692012403c6528f4113124cbc410849920321e7441a84a7202a0edc23a815b097e155c80d482182ce32947a08147004640740de949d1c8d1e6e6528f410ad7059c0a380232022076c0dd80cf1c8d0c3e3d5830f2bf1116e120879a884f063475140a3a6b252f204bc18f1bd5025662e80b28103073c0408d4b08b6234c77f81ad203a53a480b889f014622fc02388651ab2355480d856b190a253c0ea89571bd61ea43d68dbb10424bf40598427085618dc04b80952ada1964a994957847608d47dc92111fc1253e04081cf01d6116a469c03500663a8c0c88dea913f0f041da83bb20324054809849524d103c608a910719c1020604081cf220e0dca040c1151e82068c723810d1d460404011889f2032033c04080f1202e15741e0814d08ea335244fc4a9113d22fe06a80ce913f05ac80e81a723723d02432c15302b23bfc96d8ea28ebb077cb1c8c0c8e0b396c73083bb274902ee696944f017519be16682331a5507b6131873b018a31bc8b8915d049619bc0f692a903b20aa41ae83650a86067c09b92db011a108406986a112e51ac62ab909a8cef073c5d0855d2b1d0766131915d22e2092c062867703b204a463e838f07f519de131915d22e2092c062954b026e31f41fd838f181919be13180c5186a4d2a30ecc0d19d917d633d85748b571b34267925c8a9b135c3b744f98de6198c6a0809f107513de0278cc288f31bdc2a343e5830e0f921fbc6a30b561c7c5d99238875f0f64423808c875b14e42b7428d828e3ce20f9c1371ce5053e71f82f91c35027e14d86d306c20d9404f86f305e2471c36691db248a282c0a681e31152303400190b7029e14fc5fb8b211455053e5988a2b06960a3204fd0b9013e053c142829b06c20d741b28b0d02fa2cd40f99607117633fc55c83091e9107ce0a7836506ba0d8414d8285013e11e459a84f716322c3457a852902fa43641d78b2b075a1d843318c0107ee2cc4a3381f32c610eb60a7835306ca0d741b086d305360a1404f8479161a05f459a84f7075e2cac58c844921b21bec852854d075a13e407e85f5055628bc5d688d30fda2ae48e98c9d06120d1c09e8f5a8beb3a0c8868b31096617048dc8f64875b2cac86c84c909520eb22a6cb19166a255c27c84cd0992299c0f944f986c20d9465b830911a62ae21d7cb19166a1bec940866525aa0ebc2db8957094e32dc65e83090cee2ae40028b3089ef14e48be4479a17213dc1b28361029e027c23c8b1889ef13dc001814f0da6077459844f7829e42e459a809f09ee42e4285814f05360a1415c83530dca2c3457a8aff02fa0f740a1843f021613d43eb88252b92122617f8705091113de1b28361029e027c23c856f091742e458c44798a9214fc86c90b9161a2cd47bb8bf307ef15242a689572165027e85c809e8747050c64e409f86ca0a140a792830ebe1d8486c86d306c20d7439b8b3507ee027c45f8ab883bb136426a8a66829f0e8c0ee94c500064f540a7428dab320a3429d9056829f0e8c0ee829b06c20d94334814f07ee436423c8537180111e6201929b10aa0f3ca91414fa98a053c30e817b19c2122a0a7d4c5029e05340118081019e0a321d1c1dd06ca0e8c1fbd2db298a295a1d1c3a305360d9486c83f7024e0d2455a43f78556100c09343a386ca436436d873707461d84332875d18024b6c2be82991e210e8e1b283610da6077486c835d0e6e56342be8c010ebe027e22592f7027625dc4d082e7033e0fdc04f41dd853607741d1834906962ab4511800505562c221d1c35d06ca43647c08e55024e068c96d8f53022a56aa146cf812a56122a0eec28d0536)) (q (ReplayFast.packedGroup 6 0x418c203905c819303242d9850b282d16ce029804d0a1610244d1851913364fbc0e54551813e1a0a064c0c9128e198c36983c78c861a0a1ccc04d0082014c0288ff1080e3fd2110c04d00a64964020804f174206a42038f1e819319043ae804d00820d4c028804f122645bc45888af10b603241cc877904420f1c2038f231fea0be44bf43c780a60144027877712fd088636f8959009a01040298051009e01d403b8551078e16e42fb87090cc2189c2d9840707823fc43bb8233117208822d9c05300a2013c83b8f231fea11fc6ca43c780a6014402783c70b6624ac4f8875904423c8c7fa82f912e90886026804100a60144021804f01ba101c78f8ff10eee05541104551a3460134020807500ee166c2fb89290b7a2204203909287330d4c8b788ad0ee622bc42d88b112b2197c026804100a601443b58399142227ec8f88551140e16cc33085b92a620d84a9288ef04e601822a8c07500ee166c2fb951887331b7c2a886bd0732379a2a8c05300a228042a892370b7216cc50440c992824fc4497875d019224ea3bcc75d127503261a9916f1162468c35e80c90cbe013402080531bce1dac1ccc5b92a3103261a983990ea2013402080510086013c1818889116e072c482854903be032471b830d19091dae818840720591d763a8854d03951c4e029928b20fa270c4eb89f08e230d2455b47058a864f042a246a18c9256022f3c7132b5d15a628791ca89f71b7c9ff871a88e71be46e4444d9516554a223c82b1149109e36086bf000a2e12206c6db18e61ae21ceceb10b450e1e331891c870b034c1c1c18d1c890bae96d819c85bf36949cb871e853328cc1a58b42851b4a6ca9183cf018a4e2c42a86d900f508d60ef80c52a9604dc0988ced0c3a10b43ae422f87364172113c4af0d421124b13925c81cb057c072899683f33dec7a481a7207506de042808901160a320acc6250f8904267c58da11ead02ee950932f0df6233a05bc299093e4ada05ac4cb000502660fc93ca812f22849e540818d363992020ce55008238cc040818f012e39340278363190502060208e3300a6397c0288e3f009e386c010807500ae371c0198081031a389404c8109016e396c1d9837501760e0c40088050ed61e240f380b526ee38ea05dcdc7008238cc040818d1c4a026404b8e4d00a238fc16482e305d638ea05bc04f1c3601047198081031a38946e380971c9a014c72f80511c7e015c1c384631cc6055c1b3806104ee0e72040cdc7008238cc04b8e4d00a238fc0278e1b004201d47038151010238ec05d80b7041e230c1368159036d02de0278e1b00a238fc70380811c76010471980971c9a008403a82c913161e643c58227042209b405b815981c20562113ce07009e386c164898b0f32014471f80811c76025c7268151008238cc0298e5f00ae16447368235077222140acc36700c102ee05d8e5a810309ec64c40658b060e14092404180a6397c0278e1b004201d40a98041010238ec10788c304da160c0ac8dc70e2206dc72d837500ca014c72f8e5b076609b40278e1b02a6015c48b41b780a6397c0288e3f00ae164473682350772245a0acc041010238ec03a8021018a083a040c04f1c36054c0298e5f00a238fc01b822f036e396c11381591c0e02043cc83f311ca39820acc04f1c3606440ac4227836e396c0288e3f045e00dc0278e1b02a6014c72f80571b8e1c4413d8c991c0e0e1c2318e671cc611fc2ac84aa836f014471f822f009e386c0a980531cbe015c1d981b71b8e1c4413d8916836f02ec1138e068177013c70d80531296397a020c0531cbe013c70d81b71c0e0104388898307e6252c72d40418592013c70d81b71c0e262c3cc88070f161e5401a8153039e025c72680531cbe014471f802100ae3cdc736840d1c760b7c2138779046201842238e5b06ea4bd40288e3f0462018404b8e4d00a6397c010807504224cd41368dc701760104a7b871d1cc5111e2c89335033d109e0298e5f00e601d465083b3076a0edc72d8e611cc616449b88460881b0b240278e1b036e381c4c587990f6a00d40a980531cbe014471f8057045e2944472918b1b8e39841d983f31cb506de16480971c9a014471f82e31c7606dc1138dc704f64d8c5284227809e073c2b641b7839e1c440c884f6818f262c9a88472812f01440278e1b029e031c0db8227012e381a1c3c3b3076e396c2318e62844f04ec0db8051009e053c4a441b78606008403a82c9221e38ec10781b7051239541668e0703260dca0dbc1b7044e381a0dbcdc7018e0144027814f1c3605541c38e33031a39547128109028a1e846dd88df036e01841b28e58870f399c03a82c90042443c71d820f003e193c46186d71b8e00cc027801d039e1c440cd8d3918020e1c223818a870f031c028804f029e38fc11980531cbe386c6508339030e25ac4bf896d1182140c1c38e6282b3068471240c7809e386c0298e5f08fe398c06382c902b210347038463084e443c71d442780e611d40278e1b00a6397c23f8e63090639ac2b38c3d00ee01c44618593087510360638227859a39520acc2270f32013c70d815926e6381a0acce61009e386c0298e5f08fe398c0288e3f0466055402b84631cb61c144018009117a371c0c98e32818f013c70d80531cbe120c735847f1cc611d4028814f1c7e08cc0aa807300ee) (ReplayFast.packedGroup 6 0xa5600e8b76851f00745334285803a2552110c01d0685080600e83e08193007425a408d803a448a017c01d005d01de00e808c80eb007446b407390b628f2038c01d136d017e8cd899c80a73c94776855d1e4501464b38f8a809f502ca37404d86ba1d9a021c1c11da101060d68e2a8043195c147401da172250401080c9086224dc02f801d0dd2014401081df01921064026804f0cae18d443988b110da19c4336823f0082036c48988b7052a007401081df0a92014c021804f249a01c464283971a3901c60a981611e49007600e891880a300742c54021803a017c142892309ee0a1400e8021044226ea010c04d009e0074142805f0ea215041fb835900ea0ca4039807700e2080472b850106c6248c01090b70e0201441f4817d13961d6c79e8ed11e8a0aec3de422180be0a1401080c9044200743a880530a7a0e6483f43f787ee108c486805f12460a1401090b712da25fc47486c5215e2522211c01d12d50fde00e828500be1d442a08923004242dc026804f0dd60d6c1fb89cb13764d0c281817b1b150fde02f835b0dd6007414287510a82248c01090b70192088420c804d009e050c70b83f713b2282432693430a061dd490c43f7850a247c02f835b0f8222bc413899309720074142805f0ea215044918021216e250428183f68043007402f87511c6a017c00e802113921b7c85c89cb0d7a26fc3a880c9083226ec288850324fa42fc2b1817b039e14f4369402180be008414289d30a461d4400e8073019230f429e86a680430a1401090b91422017c374801d00e6120c4ef803b0d861b144fd8ab70276467a142c01d00be1d4471a402180be00743a88e350976017c28b801d00e6032461e87510a7a426a00ec285009e1204026801d003f077c600401d89024a0c02f84850846017c00e930b12e100762118053009e120425784b900be007c00e8021115e216c4848449120231ec36f86bd0e120d444f44423819201c403b843b00be147c211884f109a458485891990aca1984313456593b226a428188928847032402f851f00a6013c24084af0972106402684230ac9120602f87510902077c2a18667097212040ef81cf0a16017c0648419277e05ec0c3890d12461594427884d219a42c498146678902014c02789030cce4efc0c68f068ccf017c3a884810a6b077c2a14481819201c403b8535087619044a089090a1614d4240805f0ea2150c0c3866702f61c4c4c883591f3a315c47792a7156d1c4e240853500be1d442a181870a16199c0bd890d06b23e7462b801512924a9c463466782f6142c02f898706b23e743f5834911b64a9c4a845358902032400f801d0ace14d40c5873b00a6013c48180c900be1d4403980752c562424224925d1a0a0c9c1b6833b0862199c1f546d3809a013c28046a780a6013c2d9d09b2c1a41fa2c5c74f00bd157e874875289ef145c28889ba844301c4029807704411216295851f13a50fde029804f0a623c9c83d847f2129088642e843a80bf08844a381df090a0fdc02f858b00ea01cc03b80710402120602684f687ef1214b1986f303be1cdc06480770902157ca08835d19a2188c310856706de430435b922b07ed157e039807100ea01dc10085370ade195449b4481809e077c02695570a02026c3698480890b0324218807100ea1214158809f03be01cc03a80c5033e0db409d8326890b121494181df00e201d48a28073009a013c03b8d3a890b077c29b84808907277c21f89c889031cdc064807300e201d403b836f0ec20d7410087190335103e3169460844308844a3440b813e5342110c221050b42e44a04221924658cc0268041019210640298051009e08844bc86fb12121124a3a93bb0a1612e41428ffb1e5241f42af8851109e216c8b087732516103c20589a9136616842ce87088817102c0da84f0881f01cc038807500ee27644ef89d50b421af41a842858a06247a110c91901920a140278f2900a641f4241841908fe157c427877308ea01cc1108c3d2c661a9c9f38712850b11d4064807300e201dc1428c3d087658dc285853f1f760d4c33186f30972032420c93c7123a4384443890d04b205ec15983370fe21dd42b281cf1f76007c01086d309be0b1a142c50300a6013c1428f1f1e4a15647769633019201c400e802100ee10ec1cc8663278e48b49ea891d21c2230c0c7887f04d50a162819633009a0104064807100ee0a14240848508fe368c21d866307324f1c91693d5123a09642d9839b0816103c4ad89b513e116ce4c289a7129a18e45ba439993b20e6c4cf428580a6013c83c854b0ab241fc92680c900e201dc21d86630c8611d439b804d0082014c00e802100ea07040da81431c4e14fc82e8f59050a18bc9e3922d27aa063c03d826a8443014c0278e70812b055404a41cb800a0e4c9478eaa819303240e581df0442244a064c91301921ddc029804d00820e64110875d0b660d8c60e876a8eef1ddc49d8779121224623bcc3530ef21ddc49d86f3126e244cb19892f009a013c23a80030f36105c48f818719051e6e2dc85bb0e3e1b2c494477786a624dc4899633125e014c026804f00ea01dc38085c10bf21ddc491844512320e6c72e81c11e391de6486835512091dde20e909281930324489475d809a0104029804f0eb903260648053009a013c02085b303821d7693a8f1e8b67))) (q (q (ReplayFast.packedGroup 6 0x1b8c85c8ae3081a16e41a891b715b50d46281850d088e45da05dc01b154e1b0401d8ad5045e2b6425d851701762b5c4748ae30c822b7c3b8864715b502ee1a880bb15bd0eb61178ad900762b5400d8701109e16f42764351845e2b6401d8ad50a2e006c25d87010ee213b205dc64115c602ec4568773094108be11781df000a04ec86f819f15be027406082a3007e585c303831b09aa01da14dc0c100ed08be117801b05362a9c1a8853715ca2b4c2859195115a1dcc86583ac86a32b4c56b803b06a2151a1d6c23514390d460ef850b007642e45718235143a0eb456f80030aea486c1ee803b15aa10fc00d86c10dc6432c45188a11136256442d883709ea05ec6648adb06a21abc66143ad83be10c432186632c2e0774341429b85360c3601d8ad50a5e2b4a14dcaa721722b8c14d928315ad0a6e8da803b15aa10fc396801b15be0a6c5729281157a1e0456e429b95be18d400d86c100762b5437195c50872195c4578adb0b5a216c4158e2e807700ec117d0b915c502ee5698b83003500ee05d8ad900762b7c31a801b0d7a08bc56b85030e86228c44d886d216227745728ad30a061af440a88431dee29fa117c44901762b6400d803b15be1af494194c50a162b9456986df2b8a22c4457886d10b60fbc1a88ada8177006c05d803b15be4fec56b852b244e2c7456d40bb95ca131c29c8449095a0e5437d91730e6e006c01d8adf0d7a213456e8abd075a169405d83090db62a9a01dc03b15b2077c26396168077103c56b822f22ee22943ba889b106e228442d88a31032140c01d8ae500361af4209829b15a615a4287868f0ac61c2c20c85b922f50a6e00d86bd00762b942078ad70a0608bc8bb88a31032228442d889b106e104c452877512b21bec334890b120e1d648bc8d4115a6142c55e829b0ac2158c1868061097a107c91744138df6073c20983031a820a6c1b94413803648dc56e8ad307ba15a4287868f09e21c34385855d0b7221041ca81a30825103e01d95a515c908be56d822f1142216c00d86bd0892224456e86e106a108be281801b0d7a4ba450e839325be0314207403b80361af436f84d115ae00ec21e84f915b608bc22088ae89f3134456b863919be2b4a268c739045e22b43b9928321c2061425086db27aa0a8c46044a1954e432c3338a1c845f006c4d78ad280372b8400d8ad3016a2b9455e92e1115a1dcc85b8ae30a9a2b7c0028235154e432c50e401b95c242dc57180b515ca2b641178adf094217f44568773000a2a9c865801b143a140c1468ad6894302d44fa422f95c202d45728625016a0d7c85b8ae3016a2b9456c8ad30a3e45bc456877320d615142a186f709a247d456d928b1bda106c0c693be816b2b4c05a8ad909f202d456c8adf0caa08bc22485390b5612b49409130845f02d456c88c50b7208bc56b8ad5082e1db456e40b58a9208bc3798737016a5404366853f0892132c13f91c7177e05a425986cf094102d611780b515ad08be1178adf15a6531456a86f30e6e2af40a186cd110e24844a191e715ba0b7ca00422f845e531437980030d0e0d8c9864687a98a000c941853715b22b5437987370d9e2af40a189110d9a221c4908cb11dda014ca59839d8ab22332117d2830a6e2b6456994c50d0e3eec56f800315aa0e748d78e0d15ba53cc1174687a5062b4c29b8ad91f762b7c20e94c500060e7437986cd20c64c3438f8e8301f61b621cec811298a0d4c7dd8adf00062b54408868715b21bcc569841d0cb246bc3b28add0c260e6c37690ab0d9a2b8c38f86350b720e72408c3531f762b7c3798ad710222b6432a8445235e2b4c56a8add082e16e42dd871f0d962b6a408cad715a60d4c7dd80b595be107432c86f3016a1b3485b86cf0e3e2b8c55385b90c6a140ca05801a8d0f1bccac244d190221344269871d00ea3f243434523887e148c692480184c2553a3bbd559033510de334828c823f0d6408f403d807a19843bb8083100100f633084370079213e28b90eb26724662026c5390df60132426c53925011f3636086df2bb51db626b86f50f9a1c4c98741298252585a206c5030d7a1db200ec01d08190e1600e8384851b00741464235803a08d21d7c01d075d076600e81d883bb00740ee482b803a3b020f6c01d03d9187600e861c87cb00741f24821803a3402408c01d1a21201600e8cfc9007007467b4755803a1d52400c01d1a4d1fae00e8c9e8fcb007449c469f803a1a7a3dec01d11d91e8600e8f608f3f0074671479b803a348a2efc01d0bbd178600e85e088a700742294779803a2a0a3bbc01d1d751dae00e8c668bcb00742f24767803a57aa19ac01d06691d7600e88f6863f007418f40d3803a034a3adc01d1c591d4e00e8cec8e9f0074a9b42e1803a0b823a0c01d1b251c6600e8dc48253007409445c9803a17222b9c01d0ae51c4e00e8ca8817b007405e4189803a0622384c01d13dd00fe00e803e801f007400746d9803a234223dc01d08f517be00e85ee8da700744bb4313803a0c4a343c01d0d0d1a9e00e8c348ccf00743a0464d803a1b62313c01d1915181600e86048be7007453a458b803a31f22b2c01d18f113de00e94dc896b00746394485803a2042241c01d18d9120600e8c6a884700742f943f7803a429a1f0c01d18c90a8e00e82a2873300746064343803a2dfa15dc01d1259) (ReplayFast.packedGroup 6 0x6a050c0a101460d9c17a8eac81433a5c1b28eb5001202846528e7f06560d9486b834100764cba051c3651d6902861b28eb51cf60d9c66d406d80da3c5a049c33f058a4a82036c2f91fd901961c991750c9250cc2c54059828e053422a81171301015606282910b1e55941e783988097031430e402787b232b2004c0271e260024759810302a20154025942b031e39540518df280970154013804a80ab009c7898f5300aa06847c040559ea6009c78981b5265a3952025d233024d00260048055009641440138f13036a486c72a404b8012009c78980591ea6012c07681b51ca9012e02584190012064c6b9404ba0a60f040138f1302ae01647a98419001205b40238f4b009637cc01980e3294a1e243c78a5b0efa208c116842b00ee12fc262847f0b9641341e6905880b306340044055831a3d4a025c1930013012c6f990550012414c0cd8f810ab204dc098813b01be00cc0138f1302a6011c0d58127208e53a48c6905100c20f04072902700aa412422f805920b208fc414858480b33e0406f8033004e3c4c0a980471af6179c790833913f21c047f582312399015606f948c801341547c080270012156c828921b024d00266f98463209204ec0cd8033004e3c4c7c08153008e049ca74918d20a201841dd800901ca08fc813936120b1012e0138f131f0206440d08f5280573c4c7c081ad20ad009e0158f81004e415cacc81a701e23d4a015d2db004e32940158eb31ea6414c82b90550a9653943ce87fd0a0900ae0b38d7b00aa127424f904d00560f5407d8c77045a4a840808117021a118475990490f8e0194813815b00b20d9409280610766012c3cc918b08b6036c9334059a08e01641b54065994a3d4c013905706c6019202cd04d04a2003c4648d51052a50e481390591fd647b417a8d528057009c82b8055093a41348288405076a3294025849f08ea35ec89f92db022e3acc01a805906ca01840748461209202844098363204e00ac0ad806c80b3016482b4065837e411a02cd047037e3d4a02ac16702964c7c7a9802720ae008ca4e81bd1ca9009e25480268057409c119823d04723fac80784f91f95009e03280271be6035c0708e5521b2403a013c065004e01548264027804e059c07588311caa00ac06e84f680ab0154824802700b2409c05981931ea63acc829816328d901560138059204e02cc03281931ea63acc082905300aa403ca72879d106a059c1f990511e960374a708e5520b20f4c6d540559d6601540338e951b363952032d053004e024c6f9819301663d4c759810500b2409c0b180f3209a012c1db877f047a08e42b0900f1f9641240328e8081e702cc7a98105004e03cc02c902702c6059c075851700ae1dfc1168241142a4162049c059204e414c0b180b31ea6009c0b38093209a129c418949300563acc9aa84f120a1024e0598f53012600cc02c902720a606ec3c294b6837702cc7a9809300b2409c0138167047a09042b0900f20b20c3c241905080b3009c1b1904700b2395405981bb1ea502ce652802680b3009c02c94130046527202cc02706ce018424c9053094e41341db847528563d4c6bd816900b251a4759819308ce37cc82480e101260dd4059807da74201f2187cd292091016690d8f4a804f3e0401380590ac6414a02cd47f00b2460cad44059a8fe2362013c5a5281e16ac82685a51f021624813815f0b5a414c28b85bd24d2009c0759493209241446f9830f00b200222dec5ab209a16b482985171f0216942c4805729260c3a2d6c5ab209a16940b589b1292d16ae25485a52926414c1db8f81009616942c4940f061f3acc18790528ac3409c11c8560861f3e0401a8161190a409c7c0816103aa0c3c18045618ac23f2a2d2c49920a6129c8268f810b12158c82983b71f02058423a882e8b13037c06c92671be5158e2ac90548a2f0f0428b84f7a6aa414222dd0270f6a37cc01980fb00c2038411e845b231641641d983b72092414c0ba84f71cd2093c7f58fcb0f224cdc23191ec87fb08041fe4561a04e35ec119823d04823fac807905929ce25ec4fb4517876e0ef48268379209113e612593e289e320749ab44ed86321efc03f431f82ee0c7c27144d1893e238a25bc16d00ed0a56125829481374b6c0c9809a895b395c250c4a1037a06e470844a19c3e070c766444d8d9a05a48e34447958a0d6c58d4441889212c425b84c9075110f61ae877885df5034681427f8bb209fa152c2a50f920bba168d25d22623caa006c04704720b44669898b26d61e640068d0a8863375c6e381a91bb5107e2e281fb0b11104e2929562881f0d446c643ad870243221a8d2b725b64e52186c44f058a1ae2179c26903060d02117d5c106b2353a08ed5ab023a0662054c6c50d7a0bca00dc30d0176001456f86630276006c85c8ae30d7a08bc56c803b15aa181450e863d01522b5c4f28ad281531b6c225891d21c2243c05485f308990c36572801b00762b54371830d2a2e0d4456f801b01761b5457186bd045e2b6401d8ad511d22b5c1d68add0cc212ec37188af10b61c34181803f123a103605490e086a3001405dc40d15b6006c1178ad906a22b5c05d8ae5154e00ec56a84bb0dc6438456985ff15be198c48e8667157a45ac51a8a1d028607ec779440d86a22b5c01d801b0e02239a1a8c03b15aa006c1178ad90976)) (q (ReplayFast.packedGroup 6 0x3ec00783632ca62a2c03f83d7049e12da133c2bd0792099c1bfc31b0eb5099e3f582110312130c545818d01a5062610882bd06ba528419e942325a200e439a8fc90d5218b418d875500ee0dfc0c4853e8423084437d94a0842310d415e821122ca099c1e4c4d109d9099e26282bd042245948dc84c30aca01dc1e480a3095d084626282bd0db618b4134826304ce0f8427180fd094a1ef403b821106fe01fc5ad802f06c2043c96844e3857a188c30d84c509c613c427b80fb06c601dc143965289ef13143ad82bd09d913c61eb867e89c713143ad92d1057a4e04268c18d131e093488e44c9857a459491e81651515131618d81351515130e15e813b21b60f5415e813b223a05dc5ad824d00ee03ec00b85650db61cec27188c109a23002258c62d04d2099c3a044a584a21b220d2c5ef0d0904260d28108894311244c0449fa5b64ab2242c1850de6221c331864305460ce223ec6691d0506fe25081c5038e06fc7044473a55239da233d5131e150b4eb2c8fbf05a6409222fcf271ff20be481a445b830e227222ac23d04663f72215cec51e5a40ec64b8ffc884b098c70c4405994a4b6c0cf43f9a31a23321dac64307a20f641fc43ab9db6373c76f8eeb18a23b521d0c171051e00ec1d0836b0756151404f813b1e1600e21d5c2af06d6524c0078c30874305c44c6828e86d71334264828e86cf0d9c5fd850d17e10d9e28a850f18310d96962834e867306040c3915b000d0cb68db83930c9245d420083d727310cae37f8944861f50ec14c430d88921b5c1c991910af62602185c6d1113620dc4e842f79e5a51dc84d42f587c61dac26e922c85771bcc4ae42998b6e52a42d84295879e020211dc5310a662b9a118c4a520e20ecc83c41f5869200220ddc51f21e506b601d84de835706ac2b98663007622aa0d5c03b0cc6190c3418435115617b403a8372807700ec04f8fba834f040c64a41738d463a920aec18702b9059e1a9803882bb151444e40e3818a038a0a9c6a3128505463328472829f1b5c3c1414d82ba12fa0a5c3611a1d049e062875281f31b045c440ed83be339a05dc73b061900e601c836a8143053c726403b801e0abc15680bb01da00ec07c80a1033215148b58c30822f05fc1af40a182e2190c156828f01420f44aa28d9e821b136c26e807681f3003c05d82af055a03b401d80d281db0aec2fa872681770ab4157800f01760d0c07640f3830600ba076c2af00ea136c01d800f01a502ee19287a080770ab48e383250eb61bdc15782ad0bc2471c192875d0d4601d42d790f90bda154c1b091f505562014655854d08ea42dc007867d218207d405d80ed197a38348ff832b007503b63808a031ee240fc7be90411f863fa4822816101ce00dc11d8049098502ee91e84b309620e8424285428147061c2a14039801e0db2008c0f30175003e1b3803900221b6c00780a303ae077c09d82e7233e11f206bc18d1ed1024e5ca834b149500460518039001200440ef836706ca035c07880f325524c94aad94f9031a063c0768503012503ce39e80f3069a0d2452340f194960d3459f40ed967a0d3452440d780720d9406b92a9264a4ac40bf8183031a1da438c40d78146002400890b90177293c5cb83471685028e00480110c9e035c05180bb159d028e0eb83990072077c1b292a9264a556c051817f03064a4ca7d802f0d561adc3108d372b6e0e8425940bb81760d2455240d780220aac0864039a17200e2049c0d71bf23f4c13d8a328073024c07881ed012603c41b292a9001200441b380f929f2045c0768a332a5e064c0c78038822f03c40048011022e049a078c36701e205b4545412780222fb45a24117869a286a07cc011159d03b681482cb1f99024e076801106ce0d9407c8092821b001456540f98592002445d815901f240a478b8fed02aa08cc18887e10f2a22cc75a818d01a2320a049c0ed06ca024c0c690d91905024e008800906ce0d9404940f385322cea049c7d3012640a475a82cd154903c636d836706ca4aa49449127057a1cd403f8ecb0f7a597a076c3671a6a03c40768ca5001242e4051801106ce0d94416851f01e60d647028a47069a2cea079c167205241ac01c810d2926460c418847520ce03cc2418e6e81e741b46038241075500e67ab90291d6a00e408282cd276650ec1198fec81e3329496d832c81db0d9c0ef8011001242e40518ba9172a34d41a48b3e81c719441008e4b24fd035e76182cd2071028e1b2806c81270d6405d40399d6a40a47e680391ead004600892db031a03e41b383650126320ca2e912e8143120c3848726812737fc701401186ce0d940518011255201b48978e0280db32940494011814602841b3836501ae42e40048011117634d40364011859a056c00d81df06ca2ae455788fd0806075c1558399156a0ec4008830b002a2aec69591af084a2acc83185c1090641b2008c34b059a038c7e6823917921f843ca87b10022359a071d2111fda08cc0b940d781460d9c1b2902881470d9c1b280a30012035c65292a1022e0cfc7a4832b0035035e1b283670146035c07140e595762ce41a68a30801f1bcc00781e281c71eec78440d7a25e43e495491af1911003e007872081673bcc13d8dd68147028405182cd0011028e17a82f706ce0d940518a8b25522fb48978abb264a329477c40a386aa) (q (ReplayFast.packedGroup 6 0x326062880102761eec06445698a0645843b9868b0ad11ef600281ec881714fc20585428abb398c2ae8e608ed308cc8c4474f8e820054008474d8ed60022348c3572b864502042c4d7261e021438940c3818601da346c6d7072626f405e84688d03217c45683490d224684861462383f621243e884932192235416d8241077e33d230dcb0b24aa2bca2fac29d22e2154a0e4c1430a3207222a9ca2d088b00242228606896b0d341a388fe888b0d3415340ff81fe006a21ec26708790f9613394a086f301840f8c09f0291044e0f8844b08da4f5408983e513f10b0616082bf096a0de438c42a3a1c206141514149888a154c0a49233265a37822efc00f00c115ce0c788f48aa711140ef826888e74a24a6584728a233ea49849068809b01341ae932703be1d32133c35d04cd09a6340810884cf09a40ef86ab21821aac28882690de600e41b782510aa6099c3468ed88aa709446df96131dae15d219ac109265e320a134c35d0de61be437d86ab0d364304954833f04d205fc38c833521521da48cd8d608a230d7494944f98d8a1b0c5a744bd8e8a47c43628b4e88cb0804200445f8076526a22ec5110a063182212c6cd09ae077c38f94070ae90fde9c7800f1af10d9e5f48be50bea2e621a2d60122be585a1a1c13b03ae076c1d7813b03ae4a140ed884707ed0d061a28341067e188c13482c514d504660ed81df0231095e7b18f2d036a39aa0b9c4f90c8d04661a18193023200e4210807482db0d9c6158ea9183d04661a9846302da003c1b194930326063425e8221264e4ed43958541068610942b9842100ee119422e813b026205cc2dc8027049e177c5348a1b08be095c31883fb083210ec08c8c4f0aa617b208cc1191525154e2818c4f151110ee5428a8f0a06154a12bc43b0e9d05ce9da873b02e64dec8b2822b0c36095ca1982148ae7003c2b98173188512f61af8193190e064c23181ab1b050d0e0c98c86810b022c042834307ae219a035c06b059a355c25e83008083070c02047bb815606722fac00516aa17d45e347b583be06622fac6e50bea16e42e291b717c517d632c85f50c6a0c2416486bd27ea590c14e8895111e21b43b9866d1b121064ab487408aa3198c2a8470982e21c223d0c3d902ee01da3cec5f316121b0c31c89e482d31ce40b440e5a1720392008d0b90021109e85c84268f1f42e448d4783a17247da3c0d0b91c091dfe85c8b908eeb42e46b24771a17238c23b5d0b919951d6685c8c528eab42e452f45bfa17216fa3a9d0b9168d1d0685c882c8e7b42e48fc4729a1721ca239ad0b923dd1cc685c91d48e0f42e462046ffa17225f236cd0b917611b5685c8ba48da342e458646cfa1722caa364d0b915711ade85c8afe8d6342e45e246afa1722d7a356d0b915411aa685c8c128d4742e4623468fa17230b2343d0b9179d19f685c8b528cf342e461c4667a1722f5232ad0b91835193e85c8b7a8c8f42e46254641a1722e72316d0b917b5187e85c8c208c3b42e45da4607a1722cd2302d0b915e917fe85c8b388beb42e45f545f3a1722cc22f7d0b9182917b685c8aa28bcf42e447845cba1722ffa2ded0b9187516de85c8b428b6342e45c945afa1722da22d6d0b916e116ae85c8a428b4b42e45c5458fa17228ba2c4d0b9150d161685c8a7c8aff42e4538457ba1722a422b1d0b914c1158685c8a9a8aa742e454e454da17230ca2a5d0b9164514c685c8c088a2f42e45f04515a172313222bc2c5005d0f9e39c84571ab90b4e16983e68a1b486c99685748a0b490c3f245018db604ec0648470861f1b5c18744f9a172301227bd09f0d624242278c113290e1ae2276c9c113590a7e14f95be864b0c8c192858a89c734e49198de089a31074627429f83f618ec363825b068e0adc3f787ed12b21f0c3e890c923e60a0446a82db077e08f414f44c986ae540c8678852861f46444b1830e898b07ec42487d114f1130e2bb88af1b02365a25bc73106fd12be09b858a895b216c3e896432a7e03e20e8c6ed03a112961f188e10659121e87792fa88df0a2402e44138826439caea4405818a066c0ce800f0262049a175c40505d50f861f086ad1f590f860e281b31dd90f261eb80fb00ed0dfe15c835506fd0f1e42f87d719390dfe21f95cd082610fcae4404f8c6a013a021c57f095a010c711433d82e20e62195c7e1062d0c6e144824b07da0174493867907e638a2005c00b26b90bb61aa83a2850f2a4c0c4cb171496005452c41799f823f443838fd681ff0d2c0044083a196289a01ec15d007a020c0c48d6309920c6c0bc408382ba099c15e81890d0a020c07f82870cc20f1a143c15d007a15d40d681890d0a1b6c2fb83d3042103fe01e82bd02ba06246b191650d0a18fc2f28683246603fc04e813b223a2d6c1028591019211bc30f426782ba06246b1835d224d020e045808304ce0bb201ec13b0079099e03b847b050d00f60c48d79035a0af40ae8d6322ca1a1436d873b223a2d6c1768177247a01dc01e939b11821244a3a9419295a267201ec15d0312358c19e84c7057a44740bb81ad0ae200f42258546807b0cac321803c831304ec0c44211a4ba034a0c4c2bd0db644745ad8b6306361ef4243415d8fd6099c108818902b90c6618d831900ed099e15e826700721cd41bf4267a43608440c485470afa0af413391650a02) (ReplayFast.packedGroup 6 0x12d455b43cb8eaa2ada17bc0d905ee03ac71d4335866a05321cdc2cd1d264b6c1c1c1a91de50cd6131915c85f700247b582cb069e1fdc3d981f9266e0794b038f6e85ef3dac06f8de283fb0b2c1a787f70ff21ecc3c59337016237920fcc2cb047207f20a6c09f06bd02be1b080af1bde003c7bd833503f203ac72681a31e9251fc1b09033001e3dec17d81f9066a463472680d9207215640ea87ab14b604548b592db1a7a11d4756902d076e0532057c361001e3dec057833503f212a41c141f99ef640ec0fc81b105ed0e0e819855920710cd67848f7b2b0606848c68f48815f0d840078f7b01be0bec0ea87a91b760d8400780af03364634a5e8e4c85f7202496d8e1485ef46347264269849611ba0e8cfbb05f60744134800315f509a6379826905f60524adb82f709c64cb41c1833485bf187c5b2834d14ed09a600782fb21b209a215dc55d1c65074617d81d100061bcc0a482df0eca184c310848b235e2c4c57582bb112e218442c86530c6a451c43d866d08320e6c5888fbb06590e6e361954127a10aee2dc85bb05762c4216fc2fb03a2000c37987650ca64bb428591af05be006c1cd83d107aa3bec1e543d5883a1b3c55983491df6316a1e8c2fb1ad607421e5c41d0d4a180444b439b8de60b7c00d82fb03a21d9432991af15de0e6c6b58aa88737000c1cd86ed0af2181431a86f30e6e53045ba88a32346168c366892108ed0b7e17d86f302920b7cadb439b8b7216ec15d8aec85bf4bb4211929883a31bcc7dd91af02922c545938af103a20b7caf2801a83a317cc584879d0a062c7c0e886890d964c5a16fc3290de63eec57891af164e0e6c17d86cd05be3a6c82e42fb85f6138c9968c830657063420d42fb8e6e113497642f7a81e575a126c8031c31091e1ad8a30847b4b6c745422d899226ac52041099a7251fc084421d988a300c3518a8f18562de437086bd056e13aa0bacf7b1f4a1f6c7d7415d81c23522013c0270233016401c40278232009c0ef8e1c823308b40ba821d0356000c99786f30232076c00780592502082c6d2932d0b0205742158246845b05d410e81ab0006009c0ef850b284a05b210ec1750e02009c0ef800f00c2002410e81190a8a356ca12872b1d89087601381df00b20bda0bac22d001e077c0138175187a171c10e938f07960f441fb8dbd023201644d092f7047a4984126932f1596331c5b38c71170d08f611681df271e0f2c1e88175187a009c08c800f0a8a0184a12823d0e563b1484890731ba641fa17bc545284a1cac81d424da4c208a2116c1df271e0f2c1e8811900b24cbc784902b205a252c756421d800637f4074402783be063c10e8701004e4c7c0c781db0232003c02c81af00c2002411680e104ee093473d8f091c420b349b4832a849b0184004822d035e09347f38293244a3932126c5210f263a5c14992251c0d08b66f28dcd1bae325c6f7422b9cf6355c78440cd8b0a29541a48a36818f1a1c2c283470b5d029e56e85a5068e1582013c1db02ea009c0ef80c700b20d7c053802d292e210411480cd1b79031e0ed811903be003c02c817506ba4cbc12182fb004e029c9da818f049a031c02c81df05f6076c0ba8027014e4ed40c7821d88424e3a063c0a703ca12e4380810d045a031c8028ea11aae4032063d21114d2087417b8ec5018e3f52053d137045636f437a80a685f7077c1ae8243265e04640078059049a0bec12340f181e21d2a17dc42b001109361ae81df0a89091e8028ea11dfa40347ee8455059a141a121c50b08b61caa10ec00900c2207c121842a80b3077c02c40fbac361eea02cc05901f60f541b18075271e0874a68820a843b05d402c800907aa03ec03a938f00ee112418c8a170d3e1e7c20c83630972087424a8d2f0936595c4b2921f048e21ac1268b6d20d508763cf85b500c203ec20c821d02b201b49e392cb048e361c12682fb038238fa126cad1158a1bbc561851f0dce196c281855e848f2b245598b29165a35a4589421d849a1e7c836905d21fa3f342ce827303ce08749968e5881d3150439587e680b30164123938f07a200242048119080e003c34283631eaa1b6c00280e91b8626743bc42478646091a204c05900060d8c8d78407001e1a146d2932f25662b2c5938c7115f5091e0ed810c80b3091c18e800f080e0d8c02c40e9801e01843428d7d20c641b444680b701d20f0c11f8acb1e2e011c0078061027e0b945078df485cb063c0758c8280b3018436d868500b20b946be906320da223405b80e9078608fc5658931126a3c5c09f922e85cb1b6c0ac873b25a20af446084912856102455f835b15ed016636d81750e6e46bc65c86fb0eca0164247932d0c260b942ca851a848f101c007868506c612e40ed84fd049a091c191845d235e32e437d876509324cb4309918f0a3721d48368f2f038239b222ec0610d0a146c446920b02b24f1c03685f51c260bec5688aa515862b1437786df0d82117228dcb2f15962ccc55a8d69162913f62f08dbe880f09540ed87a082bb394c827904b080e2bc201ec15d007a003c6b192d9224e06341b18a8a888715942ba428188860a043114385870a13f2268c51b09a11f2637b930e8d23096c348429b85360c4a3e3c31d00711efe89793b506bd0f861f08cbe8f77309c2978c108d1747c451345398a7245fa24fc49f17e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c004809f21b2015c70d809101621e243c68dbb0ff61ea40ea8549000e07a477c823300b5001e057800f0002009414582a91862436466182891bae09b477680df1c3602440588f5f1b761ea40ea85490506027c02480070a85012600780af1ebe3bb400080250512375c06f826d21b2386c04880b11b761ea40ea85490f1a1fec3c4805700660aac004809f0092016e3be83b107320d7c1948d1b1cf605c442a8676809309041198f2f0b523be2012d0d9015e016c02e8ef9046601240078eed004a375c06f80331ebe386c431809f06be003c661805b1dda00946eb80df015e3d7c000833b00ce36ec3d481d500fe01a45d0407f99ca092c07e94db05623cbc33a83eb077e3c62033c05b1c360094a5e8dd680bb4844000405b80024844057805b0466003c4e380af00b608cc1208fff1a8e000412580ef056253ac33980a480b7016c00780af0002019c890805d05f206844e3918d1e7d0176057800100ce484c164805b049606a403f805d056101fe00780d501de03f48c4808f1741019e02d8047004a003c0578f5f0002092c0338cc5181e0ac405c80d501fa06a42188ba1006601fc0ea808f8ab6399a03fcf5f0f561eb468b94bb10ae164472d4067801e02bc00082af00ba0be490880d1138d017602d8047004a003c0578f5f0012069c02e82a100ce46240d48431124a00cc1d0877b1cc60aec1e294db10ad019e0048a1b069a1bba02ec2af01a1016e012800f015e3d7c0008361006e43640078001015e016c11992111edd016e0078ddb00660a8402d8f9f1c66024402380af0012069c745805d07820eec7d284631f21017601994a680b7011c000824b015e00241b0800f01fa536c1588faf0482069c74583a11f4a48c41e29134804b016c00080af06c209a4075802500ba48440508067182e00fa033c0d90352015c0078f5f1df23c8c119806700d3156c79440679e464fc42c1866903aa26e43d58f19101e164479783c30b9a44c46c3405d81d60004134805b015e0024012805d0322019ca6d803f07e61a748714067801e260c9f890fb07f224945d089c70ab60b343b4405d801e330a01fd4db063500961b092132cbe009401f405b801e00041b08eed006e03ac2b6800104d202bc0048361001e3a2c7408103192a09041198faf1ede174c87d40379a3e38da000c0af0012027c1b0800f066a023c68a8f6b059608e403f806700d200046ed80371d1602cc02d8eed02064ecc71b824521ae08a41ea805d0cc23e7c4e783bb1f2102ce007808f06c2027c057833500fe019c03480011bb63e941e083bd1f3e0fcc7c8405b806e519c17b4037806e003c0478361013e02bc19a807f00ce01a40008ddb032237c201bc00f011e0d8404f80af066a01fc03380690002376c07a805b076200247b582cb006e524c0b2807704a63ebc0ba83b9093a3e52000cf6b04720024165827b00021f8418b82fb06524f4c3a7407f801e023c1b080b300fe0b9c15f9607019e4b6c71b40cf8166023c007800906c201fc1738f6b057e581c7b780af04720b2c067831125b63d7a067c1e70fbe1ee410d40b3815e003c047836101660bec194814c816702bc007808f1ed6002416586c901660024007808f1ed609ec6ed80af0596345419a809f06c203ac71980dd1f3e0d7c1c183d51c6e2a92059c09f06be003c0478f6b001209ec6ed80af066a027c1a980eb00ae4f1c07280091ed60b2c13882391f5202cc01b8aad019e1dec698823d1ebd033e2958d1310a622c45579191068a2aa45588ab5196a0f749a640b38a92140c5b9851f0a863eb2047c0af001205e41658335073602cc047814d0652057c1a9809f02f6061c06785ab148a28cc1a78a390dd61fd49a19494819f05e4059814d015e002416586c902f2002413e808f019e02bc16580b3073608e419a809f06a6061c08b81e503f107760ee876e83f31af45a28b3d23121b7c12f4117813e045c8c680af02be00241b0800f156e0c5c01d87e1198a1e540a38925116608aa0f2c0090166027c19a80e5011e061c0fc81e4811f027c3df808e83f31af4372873b02f2002413e827b019e02bc165839b02be0cd404f8353001e14ac12f8853060207544568dcd1d8a1e9c0cc916101d6202c0bd811707be24941c1916b1a7a3af423a8cf329463ae20f2c00902f202bc16580b31559033e057800902f20b2c059833506c2003c96d80cf011e46340c889c7086209ec5288a330f661f2c05040cfa5b602bc00482cb013e003c89787bf06be07948c68191065210c413d834f266607e2059c36100fe0af40a6408f811e003c661800f0b85023e04f835f06520e6c057800902f2003c07780eb019e023c0fe827b1bb206540d092db01650e6e86c839a87ab0fb412290d7124e01721cdc00f05420cd44c183ed01b2328406a80af02f208e400482cb013e0d841af838319860cec4938191181e33144928d51014234c21c1c3ed25b60bdc19d91b9124e331217bc00f033100063d88dbb059609ec00080b082f3436471d8383001e0bdc0bc8fb3009202bc0af800925b63a4c1cd94671fa201ac337439b9c76068c79d4179866a44bc014814d276a463471d8179198a051c1c14179a25e05349da918d1c76003c17b802906c222ec0578009007605e41cd8ab682f306a477992db227e3a4c7e88179059a19ec69f8fce87a3) (ReplayFast.packedGroup 6 0x19e1c9899d061d01468db806700a20f643464051a322019c10191b7049e0e4c36b8051017a11a40b880c30625014602880678092019c473805d232246dc12783930dae258ca54806b02da01fc2fc859b011214f483f90731e62524c6f485b281131be4332830e80ff01ac8c891b7049e0174107804900ce239c59783930be60f641eb85d707f6064c0c893b500ca47fc10e8bd880d746dc02e8067009201ac04484d507ae0c4c0c9857480d746448db824f072617e4035808102e20a6a035d191236e093c2578dca80cf012477782f500ce3b9c0b6806b05e230da033c06708a60146098919104060142034c35d03a1019e17a85d500ba01248db85b90be6019c03f834d00d1019e8db82f50baa01242dc806700ff2a1454c8a6d082e29ea033c05d236e0bd42ea80490b72019c034cb6716de2e1c20b8b5c80cf17cc31e8067232246dc02e943b1a0e0bd42ea8121009207dc36b86c500d201fc18187d505b901fe9cb85b9011a14f459385f30d8a18f48658ffd20fe228c44d85a10b3e468c858941500fe309a046c73b04ce128c0f140698be61b1477785d5009246dc2dc806910c222b403582f100fe309c8cc8c2480ff17cc03f8c1113c2302a03fc89722a63162035d1b708f605bc060831280d31b14a0440678baa017402491b70b7217cc032806715ba2d445e68a5d1782225c36282ee80cf0bd42ea812100ba01248db85b9232207dc2f9872d00ce18f412d806916ce2dbc5c38b5d0af2197444b83dd1d0901a631e8121232207dc36282b71d0d019e2f98a41153229b453d86c5056e0b6c8e7889680cb38e41a4834b148101768c88205236e093c1c9864900ba1d5c235844f07b208048ba840101ee01dc26c8e8280bb464410286d7026604e41008065065901268c891b7049e0e4c32486d700921cec02e82bd040a1e1c6a185f90bf633a41eb933f09621c641fe809d22c90176024805b8e7611248db91910dae1d2435384cb0bf6341c978405184020cb2024c4490dae46448db83930e92093c1ec8f33099613342fd813b00ee1bf4060861709e1011e399843f090d0116651800101d900ee0bd8dfc806f0e9c1be813b07cd00ce02890690d3e37b2012c025006e003c147803302ca0662019c28f055a0abc019808d006e00040078999032900ce019800f03e50096000800f004a00ec785836c806f0abc91280010066534401282ab03ba00dc02287050e990116019836b007e48f41134037801e00cc1b581dd000253442a78705000200cca68836b004a0aac0078036807f000401c403780121d043b88ded0a2100d62d8877f0cf900ce00082ad007600940198dbf007100ce01282ad0002003c0198137051e00d422180d2806b198c2338038806711ac9ca838f1a8204a40694025855e000401c8319004a1a7c1e79284804b0abc000803906320ed400082af00720c6409d927680272a2c1af400b866e096c2c7400787a20f2a000d0d90002001c68f80af0012027c1b0800f00ae004c019800b06be00d405b946705064cc2005c00f000e000404f836100164b6c1af8a8b004a4ed46848194804b00dc007809f06be061c2b7886b1f59002e0078009015e000468f805700260d840af80d9034606c4005803f004a08cc906864b006f001c01b8000807f00040038f5d213600de175809f06be061c00782692c2e102a005c007006e002c96d8ebe806f003c05780070002347c0098361048208cc9068e970c963ffca498165094e120c0c88ff11fea37942aa84c08017004c0d881a301b202bc0af80070002015c1b0800b1cfe3b1408a814d151645ac69e84751d720edc01f81d5190a27fc01b830911f100fe2ac8ec2806f1eac3d687e328b60c544798eb70e023b1ca6982ab26d900ce39d87391a2a351c0af80d9034606c41198cf91b6e04540c5947f013a369c63f802500663304a4984a71b5e363c2ac89e6806b05ac89f8d3300690096166806b1a55004e0578001000e347c71f8233001e38cc0af80131942092c004809f06c200dc96d835f008a381c54582cd29f20094014913f1cc500de150803f130500d601494f8804b00d402b87db1cda164472d83bd1a55004e057800f1c66057c02b80070002092c004826d05520a241508dc70066484471f82330026397c68c8e63004a381c166806b19a5009602b949302ca11d425394911cd6335c7364013815e00049088e3f04660a246e3800f05420aac1368e3302be00240058e07059a4da43f0805719a60c5c1dc83b30e0239b49b68e5a80174b6c003c001049602bc0048361001e009413682a90512001c00981a921b2002c150843110ae48441208033008e3d7c4e380a1034e249401b8e5f0092398c1e2966c809305c46484037806639e410f87891771002e00380130352003c01282a900020a2413680af1ebe00241b090d9054210c490889c7014208cc0d3892500b6019c7318e5f046600cc02383b708fe02543be800a8027003c01282a9000e0004144826d015e3d7c125800906c200dc6ed90d900660a84719809101621e243ff87970f4622cc74580491f5e016c7d2805d028a004c0338f95076e1e141cf82330b3643ec7b74067826e524202ecd1508ea49341e6856b2236271202dc3d90679012602382411a2e27ac7cf87091f49001e0078eed000200941448dd701be00cc155826d015e)) (q (ReplayFast.packedGroup 6 0x140c3a187731abe2afa027c6bd009e1054583404f883a210c2e08503009e07b4511834d155902f6034835d009a122c58b8ac50d7a10f49e38aaf0a7e0c240318b132ade223c3b990cb03da289205acab70c36181a059ce3d07f502c61618456815f0d8c0138722814b0ca43a740a18a4e20e204fc3590825024e049874a813b027494140958dae1d22020c1c50081024635e8426810b00948f24083804a5812032c0251dc1012617a88e6808b09543d0403782be0a92006c1550019007e00480370be601941a5834900922b2c39b8539156a077c194801f09ca17cc39686db0276011411a811d015229ec36e837e809317cc0328349156a2b2c01b87370be601941a5801f09ca01240418a8f0876289c8bb889b106e43b4964408382761b6c0918651080a03140cf81db03ae003c2b980770192243a032c037003610f42f98ab5069a07b45154063a552535c1a083a500c500de01b8b3280a305ec202403780a200dc04180650f922cba032c051010600dc26381df00ca390c00f852b159617cc98588ad0ee622bc42d91d30fa2152423a835b0e021af404282b52196254cb218c9d198e276c1e284bf028220cc66a87b705b10216b158ab480cb00dc00f852b1596020c98588af23a658ac1ad813d25b6106c5978c9d1569014601b81df00a24b6c91e819880a3007c2958acb0be6020c01b930b115e216c375808501520c0c597870b2c5622b43b984c70892014468285f3009208d4a1f90cb1529014604180372c56007c04281df0a562b2c2f9930b115e216c37580a906062cbc38596131e16131c024823528360144032924b039a04c409b8767142e3a9c2868cc30306064464087911529018e0bf80f2806f020c2248acb0dd60d6c00f852b0ea217cc98588af115a216c3b98037009230fc8f8806317b22e9c3408901255e2de2031c5f3009230fc361844900c64abc54b84b9252e2402031c5f316f207b40484037959617cc00f852b261622b43b991770dd60d6c9a1817b07d200dc02485f3080a57fc0318a268107020c00f84e50ea2150429585f3243a007c2958acb261622bc4138083009213943a885410dd617cc3968c1f187e10fc0a189931dca123425c8b79072a15f42d94091869a2a3a041cacb003e1394024808303be08d402880650276437cad58cff02364d1a032c01f0a564c2c45687730be6019411684bc810b135c0ef80850e260e3c040408383b2012456586eb003e14ac2f9930b115e22b43b98091014210fc041809f0129020e3b9872d1106020a050c5f316ce432c53d409f8be6007c396843f1dca2ad2048c01f0a562b2c98588af10b622c44ac86eb06b617cc09d82bd2bfe2a5c0bd8c2906064b3c0fb80090e7e2c7c270838108d612e426b870d165d01ae26b856e80c7432c04a40518be60124686403780922f7a00fc09f16124f1c01b801f00c500de58483e3003e17cc01b8b2f0d7a01ac565809101422f349f48a7b018a0a3409d8051033d02865658143006e2cbc25d8b0900d643848b5801f1e523c949cd80272cae18a4776409f80d62c24941801f0a89018e5ec801f00d6307c5658037165e17cc1aa8b090286300c22586bd27d20f1c5478b7921a21b6c09d92af187e243c25c899506fa0544622401f96124f1c94180371596007c031814300d603ec6e185490be62cbc0508be5013e0f1c95b80270ace2e3c7768f2301ce0c0409d8e7a814300dc56580630286370c39c8b2f00d6005498588af23a632745a886db081e0d7c78b409f9596018c0a185f3006e2cbc5f283c727aa2e3a031c037165e01ac5658bcd002a309a00fc06b0a6e555c03183512466007a01bc03701234f1c5844037812217cc01b831d016a07d455a403781222b2c58481d100021bcc39c806b00c22bec578893512621b340318887261a49140a18d8d162a054c0138f09035e38dc0af81d3006e48bc1cb8f1e8123024426b8acb013e050c37880911b862c2439c806b0be61b34722832f081e048493480a117ca304415c80a505fe1f5c3e78045171e1b141a482d6814b050c181930f0dea500462c40a180d603ec565809f02861bc40488dc301422f0497088b1115e468c8e98827014a0bfc181930f24421bd476740a58de21a5c960848d25ca58d2050caf115960ae404f81430de202446e192e1115e474c17f8303011d027e0488b0900d62b2c2f98bcd184e135c72282b917e2048497088af0fa2077c0228b67007e1b141a4830305ad0246035854525062c22035cb09278e2b2c03586f7099611441bb92db09661b3438f928305a2169c197804921c2221c15994c527f617cc396809d031a0ce414683f100ca47fc6248c0316f22a3c61f86190dd6130c970406ba98a4a0c9fd85f3165e1af40358be527d22a7c04e828c80d74fec9418049165e17cc285806b002a22b45ef877323e2024404ec4510e721b6c95782a3118102560248b8080c714dc031876280d72cbc990835900d502461468064811f077c01f408d86b21a02044c4cf249601fe192803f807e0dca035cbc12c324652033cbbb04160ba2028c6511b3a33ac200404980a2012402ed191040602f43ab404980a201740249191236e093c1c98067133a11ac26b84d90bf6162c6e54067a36e464412780510726019c23583d90bf6043406083fb1776067a033c04900ba014403386210659) (q (ReplayFast.packedGroup 6 0xb942ef800905e611cca4e806304ee065a05cc18306d1007e1a9801f0476077c1a99611007e060c128817916d602e417589ec83931ca411341c194360d6c2f641bf82da17fa050c3592c3a02844568697260906de06187448367067c01f813b1e41065e6e381c11bad05b61ad86ee82c316bc25d864e822b001435741018cca14a40be865907ba0144026873d00f2045412d810109ea20f49a681610e0d045603c86650af616ac51381610b8a24f450d41018d2e1a4c0be9641147e1fbc1a38bad0b6d037606e8605000a05f432c83dd0d9e1b242bc82b7080a163c31b8347147d03760b6804d0c0a05f4002852900a235fc67f819701ba06cc24a9131005e04c423540dd809a33fc6bf80510c0a05f4294800502da065c37d8737036600bc08081311d1e045408d875901ba3cac23090811d8e3cbc49f9074836714e40d9804d0e6e008c0558761058e128436786ef0dae17041aa80dd20d906ce32c83dd0c62122c367841d0b8219b443b865110de163a0cbc6fb009a3d8c6bf8441022a065ca338c68832f1bec0db83a882db05b429f92810c0a065c028416d80060134302805102da35fc67f81df0aea52aca6b81978d6e20fc367416d800614340ef85751986524c9388196821714940be843f0dc60ae425b814306aa042c3eb88250911058620e8659103221b4208927909e5057e600923300610146028815f0a722c5a0afc607009a057c5e98bc3015210520afc6071616140c0be821d06920a9a028c6070aa6057c58b8b0b0a062bf431a80050366226c41b805109dd057e11a855281f718d428185690a1e107427f40f781f603dc03b415782ae2d5c2558c8502860eaa0abc16102ae0eaa06bc1f101e605b2020c041042100b601680d70ebe4a0a0a6c90f27360c7c97b40d7829200b437d86f30d36050406b90e0828300941b7402d805a5314024402d81e605340f381a7047a05040cc81e5030a061c29d802502be05bc0ee826b005a0a64a40803e8283050487081a7037e03cc3b183530a7608f4013846b24d2073c0bd8187030206140c781e7029a1c6412c81eb001e00243b58011048e1e940e487910199091e3f884e90035091600d84030d9108f611e81bf048303cc01281ab007e3c840b7423d831a43820dfc13b037e112c36d8470837f1cdc22586db037e1ae20f7cdbd0bed06fe160840d03cd06ce06187428363486c0f740418366010470881b11db9010e0df8042842308443d741b98fce28340dc8e12847707b41319127000245c211ccbed1575049e2768545024e084647d8dde824f151427687ae80b7031402d819f042204c40e88001024d016e062800f1c321014130826500b5084611a86cd018a067c09b81310096136c1c78210840708d422590c7030207f202ec0c50ca201748c883930262080c2324233802a006a116cbdd17564fa4549422b8d7a1b0433e41c384e609dc534827503863742114c65526321b520e3d2db102d06ce02081b3038e382a113c6470a2616f210fcf011e8606d4724421d8a260c2c3a3421b888a1ab2105c651018a3d4412e420188964f54a12949f1bfa125c36941ad863a1b6c00292f7035a1aac01c91c7015d07f694d9523079e049c6538024829b20840a640bb88960e1200fc0bb003d013e334804e809b19a402640678cd2019a01ec03d003d07e6a68801e804b009400f41f38cd20d9a042c085003d07be2a8801e83d319a425241e7870e007a0f2c485003d06960d2801e83c709fc00f41ab8356007a041c083003d02a633480a8835b06b400f406580ca007a0eec1ef003d07663348bba83ab45b400f41d388be007a0e6c5e5003d0716690801e835f1d7400f41a98eb6007a0d3d179003d068e6bc801e834319a4105418b8cd2595a0c1c669198905e63348c0e82eb585400f406f80de007a0b8d653003d05be455801e82db20ec00f416ba5be007a0b2d617003d057e7d5801e82ab189c00f41538cd2257a0a8c645003d053648e801e828b159400f41419a82007a09ec66926d904e6240801e82674fbc00f4129a3ea007a090c593003d045e8f3801e821b18ac00f41038cd2443207ec5e3003d03ee2ee801e81ef176c00f40f58bb2007a079c663003d03be330801e81db190c00f40e78c7e007a06fc435003d037633485f081b310bc00f40d58d06007a067c67f003d0326342801e81871af43628ab6817b1b3424f40bb804a584205ac3e5009901c636086bd0d9101a61c4846a80c7091c50d405b8d9a063420d80270f35013e026801f009e016c2458063115a1dcc0028aaf21961ef45124063888e4fca02dd3c700c6013c00f8071000a01a402d943680e3007c39d800500b607b45568071160a288c6a18439088901c631a82bd286e01a45618aad2a220d340f68a2280d318d42818cdf18be2afa031c449009a007c39d93c700c616e48db854b0b8a181c37b86cd1a86132c05d8d992175018e00286ef2a0e22bc42d88b112b21cec36496430c0e350c16187bd0d92163c75584930a95013e0278063284e14ac894853315d1018e026804f00c62c3c8948b1b0a3a2bda031c04d191d013e026823b160214bc57b404d86ba01341339145278e14fc038801f228a02f4034835d009a14fc05a8063009e181436786c90dde1704b21889510da0fbc02d854a809f324c31a86bd009e2aa45778ae90b82) (ReplayFast.packedGroup 6 0x9402b804301ae042c02f85770af22f5c0a88adc80bf011c02f80b50086000c06b805702162d3415a8309087e019435e802d0e7a1b8c23a86990fba4c6429f835303a9011e03286bd000602d402f80570dc6010c06b802d172a2e8c59f817d06920adc21f85250c1a183c305804680cb000c06b8043005a1a3c02b80b50c5a042c3a5405f815e015e001805f00ae010c06b8aaf02761b6c00180b508921bec0168737255e047426681db075e01fa02fc0570e02010c00180d701562d9202bc05f0086000c06b8057016a2f2a02bc1f500ad017e02f80b50035017e00181f906a6035c0218057005a0d245818ac502fa4aec03f80730fd9015e00180d70086122a029c6390c7a2b1c02e8a1a809b46441c982050a01010e001805f008603b40d8404380860134001803f016a00940d580d701e600b439b95ab033e066408d816f00a605dc2e393610df6238a029d2710aa90136001813b0481010e03f805f0006014c02b81d703b607341b180b127da0194ae7802501e603b406a8043009a11ac66c813103260b82026c6fb22620fcc1758f2a8087000c01280f301da035403f805f00a6015c0eb81db039a0d8c05893ed010201942dc8133016a00b425c8499092a031c045818f07e63ccc35d80430f1e0044372824506120b4c3878503112a029c2c78959068e27f456d4043843e01340218baf02561e6440385eb1e1e39440da8f4e8117002403f805f0006015c0eb81db039a0d8c05893ed018e020405a802501ae00b400880b906120b4c04580cb0b1d031e02980030266126403f805f00ae075c0ed81cd06c602c49f68081016a00940c681930012004444c830901731e4450c40578006009402b820a8103075c00181db00fe073402f8363010202c609d88471349020600180b50356001c0044065800603dc03f4053800603b400181ab00a6075c05a802501e6033c06a83c9049e002405580550159017e00180d7005a07e429f81d480a711d4040800300ca06ac06b802d0726017c029408188ea000c0d58519004a035c079802d01da01fc06a853f01b2069c94081ef0d360d4477185b280bf000c06b805f010102be3808475015704ec00180d7005a02ac9ca80528157000c01280d7273636f40d1831f0b9101fe00180f3004a05ba02bc00302a9014e29f81a68007000c004404d9e9a3c340da8e4e80070014001804d03c210da026c003009a1cdc11a80c50ca2014c00782a902a61014055877680a7031402e807b18aa55a2001c04d0006014c29c876a80a7000c026805700061394029804d0e6e350c28282252351014e0298003009a001c27285490df6181432c841d00fe0374186810080ff013411585630cfa107c186851680a7000c026805300af53143c740538c6a000c37d804d00a6001c028841501f615a435d84b910f2203438f4053809a1af420a805194a61d4a001c0b9009a02b40288003000e12ec06384590161000e02680ad0022050c0e886f300a2000c39b86cd124202bc06380531dda486c1ce4051809a000c3b581e103be15d402b807f00a1031e02680ad000656ec00840b9809a077c3b580ad00064cbc0088143240e001c37981d10d9a02ba056c0ad018d02c602b8003007e503c0588cc324361552058c03f281e0924380803f2c26503c026801100ae1524001873706a630c466792251c4e1d84ac8862f0976192405680cd02c2152cafa868680af000c380804d0e6e1dac0ef814906f60de42ba803f0ec210b490d8011281e330c02b8cb32b2233fc667858d1d3a3a441fa83eb046208dc0d9859702ad02b6066834d06962d22018d2b701a2026c0bb80ad004e300401883e1000202e405840d1813605dc05680a3004e000c26b86cd09b61c5438e8323256e300421488a901d102e6a7485708163028c00185c7187a03a2056c0a30006151a051d283278e009c00186b500024364084409b804e00fa035c06b08f21092035c1df00d5022e465827704e63772036c0ed07fd01a662a83c8808303ac0e34013801a00fc009923d02bd004e7d681951ec603ac677400d805e00041b18041002601840048069194a50ac0c7818d038601b4735903b1bf63cb47628fd501b60032036c1df00d2061c05a886a80d300bc004800100c2004c0208069033a03ac03682731faa3cec0de8e3a80db01a4020802f0012004c1b1832900da3d8c81d8ec5103e056c082836480db010405a889d03be21aa034c04103b6077c44e80b525b6034443582568027077c0178363152e00bc009818d276a4b6c020823b00023c54107808b00d207640dc4069805e004c0c693b50476083c0458f15042a076c0c98001019205d40b880d128c64594056838b0161004e020845b005e0024000806106c602d40099211008201a4652886b085501a611d93b51d560852020c0b50082061c29a404184420102021ce7d1cea06d47004041816a14d2017c041005e00e491e918d029500be1b7811900820dbc95482f302fe0634034802e808301040218c8303be5572021c04125b61ed2020c04100da0bcca4e804300c702d4382404183360664075809a803f059c1a9814106a6059c00f90bd25a20cfc16280b506a606fc0318239069a33ec0a391070171007e919816706a6007c8dc923d06d208ec0c18024803f02d41a98167003e028c020416782ce003c1a980b500da)))) (q (q (ReplayFast.packedGroup 6 0x37dc14982771fea289c73490930b8a154a03bc0370032155424c8ba101d635d202ec087015e4242014c06b018a07b401494cb00ab026401c4029818a0174014805500ee067c087819a80ef194406281db001e01dc6d48391080101560eb80d08053017401480c500d601ec109800f00aa0346096819e80bb08d403581ed018a0344007819f033601740fe813700aa33fc10940d18ca203140358da9049a478c03d406b818a1944400806b026a04bc02a80e305c6081c03b81db007d01ae32880c50246067c0eb81db001e01dcab48da91c95000e001806a819f000c59b40cd80060702065c0030391031e0018126817f000c0f94035800600d2052c003014902ee00189c08173000c07240b580060562058c003227902be001886a8157000c38b40a380061d0204dc00315a10266001835e812f000c5e340938006151a045c0030a81021e00185428103000c55d407f800617fa03ac0030bdd01ce0018b6080cb000c5aa405f800628c2024c00314e5011e03a803e8027003400992db02bd0076001801d003228c456882b5008e1f1400d835f0692298c58790430a8a01248d288a7298247c4012864d16490126aec8330808f000c0f68a30803b006462b801d003607b4511802b80064eaa00ec01918ae007450d81ed00350076362850318ae1bac1ad934325e605ec31c801b03da4ed47558a268033006411d8a250092006401e8aaf09160d340044019800600645ee80470a562e5498588ad003a122c36186392a220124012802b0e6a15dc5de83dd0cbe21c412c816b14b209bc0304049800600640248bdd0c5a011c00e8005169a017c0018019009200145a68bdd0c5a2964865889b172a42c4359405f80b62c5c29584388093122c0018b1b00060074361802f0002003400f8047005614ac4f993f3116245c40028049162e00b44808543017900b6001802c8093195c00e950d13c628ea023c02b160500b601880d28033000c58d8019003a1b0c5628015162e06b45fc89ab00b628ea00ccac5002a2c5c02d8ac5002a2c5c0d6864f0d9a0d5c194802b003a160c2bd876b00321bdc016402b803a00ac024805f0c76011c3a5896f0131011e015805f04b6080c194804905921dac15b801d0d8e011c22586cd098a1fb43f4405f8006080c015832900920b243b5801d0d8e15ec54993cf143501260018047040601240158329035a1dac59f8b7d16ca28ec3488b58808f000c024802b0652112c0238dc10db64f5409d82a30299011e001804700560ca410182870696007431d8b170d7e012416482b703f6019442487d1092603e446a81b70e062e7c4b7805e80cb18ec04b405f83f6096c31d82b7114622843e182811229014e00180ba809b000c0324049800600ac1948739003a160c02486f71a86132c20d86cd0566044466c93d50e3e0e042dc808707c6527c0bd819114064b6c089915b05a250bc08b876b00f20cc43f789590b0e1b0c363864e8093000c58b802b065200745018049175602746e095f504062a4a024c003003a011c31c802b0652280c58b86bf0dbe00545cd865f24de080c0494041a50600de001854480574f1c00d401d803a2c42011c00500790076001848b00be00ac00290d1004a00f414380370c7a0024030826f06960074100802300810076002803d004a054456e80230006001409d803d0dae280c85a83db071a010439c844b1e0e01240c291ab092e0072020c005027600f4ad58343236d008e011804c806f000c8688037162d00ae245805f00ba00aa01dc2b506121b943e891d301f20b5c17f81ff05f900ae01d802b162e000c01bc6bd045900ae01d803704764f1c03f802a80772abc0018b170dbe1af401d832906920adc501934e8077000c36b8b17007601045ca864900ba12b4b3c8286808300dc9e3802b801a000c39d86d7012a150c05b802a80770d34020823b144900de01b803b008301743b5403b800600dc6e0807301ce1b5c58b86bd007601045ca84ad1142340c02e818880831af400a8b9f00a657843a2403b800600dc6e08b170d7a000c6118bab0de22f7450184b705da30bc3eb90cd00764aea01bc009000600349e38541048608ec03980e7004a1b5c07882df0286004c09b9493008251947748dd51e0a3bf413b803680ff000cadc4073800601cc5be807f047628a4004407f800607d45ee407380062c5c0378dc10012000c6578349172a2f2c1848a030dbe45343ec88ae80df000c018800d01a5017e24581ad1622017402f4065889601ba02fc05f0e02053a02fc00300be01945d58a1b01e22e7c59f86e90d8a01cc5db959f0a5a2fba032c05f00ca1bac03f8b6505be1b144d5959f003e2f2a03fc06500fe28ec36282b5135629649e38a810a461754546407f80be195c3758cdd155e01ce32b86350d8a0d34acf9415003e578a037c0a3070901960018b1a80bf000c01281d300de03f409081f70192111c1f988f500be2b1458d8a25155e1b141a68af915d60ad446e88af0fa20b54181809b0e4d017e01280fd01921b2c37b81290e42134c19181a880af0c7410685cf04120b9c2f4813500ee0e6405f404780062c5c9e38774805b1a3c3a5864f0e621c1c30f802d0dd615dc363843f0d2a18245c640438ee60c84345402d82e6000e00180d7008600b40d58b16805b010c00180d7005a2c0c02380b50006) (ReplayFast.packedGroup 6 0x194c0e9801105fa086408b80a711aa1452008c001003201fc0dd865303a6147c3c087c125c21bac3e88849056a1c043978307060a004429886c703f6318c24990c905b60efc08385d110960492008c3470d61003e005802b003201fc28f8781000a22b486693eb11fe08cc2cc400b801e080c00080250016158407780f502dd003e10186ad00fe286c00a93c70ac5002e50d82b5003201fc28f80cd0f8222b4866802b0162158c0bd800a800b01fc990916f0d51000e0b5820b02e100060048003005e003400040038052000c00780990f8e028a000c0290006003c000800909be02e2001c0290066004401680030cae007c2fe88ad000a1dcc018878f006e362408f8a38806300b40188050806f00b400f85fd115a1dcc0018033002200143c78d89169500ce016803b006300c4016800f0a921b34265844908da4b6c0438bf4806300c49e38098806300c400780050d9a132c224846d012a11a409b8131071e012c008802d0006147c017801f0f1e17f44f988ad008613e2018c01f00620dbc14e8033007100c6228800f0656431a008c037002200c201dc5490081004600893c1006d00460b68011005a147c007803b009a313c2dc8724809b006c00786f7005a05b42fe88ad219a152400186030c6618dc02786d1009a10dc3658a26809f18dc3198603001e1bdc36d804d0b12015c2a6404da77e4f144b0403b803600b40b685fd115a43340018419083a172c9df929b02f615fc64d8640802305b4007831d060600b400185fd115e474c0088475007616b411482b50da900ee0088475006300b4007854900990046016800f006200dc004831d0bfa22c401986b7115a433445791d310322564181851f0a92195c9e380b1002205ec3758021083a01643988f031116326c17f86030c1e179c09f84d1103610441dc8932804300843584033805a177c0308001006500de00186d0806300b4007831d0a92000c21b86d0805b003c00c81df005a4fec0188575064a00da010c6af2b8215fa001c0210006013c01d86b080b3001433e800f09961b3404a805b0a2e49741d685628077000c010803b0f0217f445690cd000a01640278bad005215fa02cc599066600a4008403b89ca00b601d801880431394007800d005a008400c402d805e003439d800f0a9200b42658d430156572c14240518a9201ba027c04f00a21394043800f099602f2028c04f07ba195c014802d001a01443f9809f000a02b2028c04f005a003400d404f89ca00ee00781df004302240ef8031012615ba001c52b0042000c8cc402180421acc001c8b110da00ec00d800d0c6a139432b800f0006013c016403b8a56195c007811f011a00ec18e8029143100ee1f48037811e0062010c52b0c6a003c00f8ac927e61db42ea8005115a0064a1b87732839003e01080a9006e195c010800f003e00ec02888b1115e22b420c91d30ee656d402c823b0aa6001403380692a1a0172034ca1913c62ac2033c1cb244e0e4c9da8031016501763e68a1b144e0e8c9138a2080b3008400d8029000a100a00fc01f0c49014601b8657004218d401d88b1115a21b43b986712b6a01442228a2d0bea01ac388801a80a3008401d8037116221b427385b90cae4ef402c823b000a01443e68ef480b300dc32b80210036047c00a8029143501462dc91b71b2100ee01b92a327e61c6c285852b25062ff201bc005006e08ec05c8008806f02fc01080c3019e020419480b5004218d41a493cb10be026c450888f27d200da010c07f0052008401d88ff0cae1ab412d80510cf205f4445861c80a300ec356802111fe195c941850b045e0a9a01dc03b046a003a01dc051002a00ec50d40518042006a01dc0210f02003c010803b0e3622bc8e9865700a2016411786870746166202cc005004200d2028c005001e008401d871b0dbe195c9fd805100b219f412d817d0142045202cc00f116225640108657045e3324913851680a316b411786668077142c2958783250658ac33395bd0b5900869e386d1003e08ec10d800f0e3622bc42d91d30a9200140108509108a296c36486ef00e2254c1d182b50866590a01bd50f0d8200ea010c71b115a45840ef887d02f656b4302400f80a2008404380af006e076c00781d90342040c03083cf213641fc839837500b200241b1805d1bf603ac0c78cba80bb01f40ae405983b20f3c839800f00c211f403490a3047e076c081907f0342426c81d816300b237ec07088ea80b3064c0334037807e014462a847d000a0c9a010c0510e7202c40c0818500b24a0c01b805d0a164f1c62a8419000a07a41018e41042e01e40028009007e001c051830301221b7c9a080210b8a2814513405d98aa11f40c58495092e030438c819f007e4de42514059816201440ec81a1031a49da028c01900ba1074028800d00f602c494d818f00121a841fd80770b7e0e0402c850b044601d404b834b009101660068019245202ec02c407b80a2003402e8087015e016600787e7001201640628651052e0a4409e926280b3003c030866b0032107403b909f09ee155c02c811920760d4c002875301460b3c27d40518032017420e8ccd0a16021c9e3929b001200143a980a300a2195c358822f0afd01de53786a906962f0a02ec01900ba02c403d8077199901ee94d81d703b6003ca15818f00c2002473086a107f6)) (q (ReplayFast.packedGroup 4 0x194136801c801b002400c851f00321474002800d00920d2c1a68097004601ca006c001001600941b7823b0131002e002800d01fe001c014800d003628b402f80151435001e00080070996009c26e86cd021a009405b800b0192003c9e3808b007e30041918016801f0264000802500160324003810d0d9a02dc265802706e20c8c21480c68017001c26580270e3a00fa003c007001e014a003c01900560004366802503ae076c0d281af052a04e2002c0010032002c0658005010e001c01684f703ae076c06c8138800f000400280ed010a009400580871e6a00640d18027199a037c023400580161b4403f801f0016021c01080cb000e0004012807f0e5e018400480051b6622c401480130d62158c32f83dd04de09e430840078652002401480a5000d00b600580190057021c2a740218002004601e8025002200840ed831900a900860008025007a02641b740118002068c94283cf07a60322005c041013a010400793c7001600d2007c0010dee1b340f191c709963cd40b482d0801700ac000800f0e02006403f851f004a002c3c080110dfe1664ae091a5053e22d456387c102a21b62008c07f04da0b2400887ed115e4b84010401180fe1e0400888ad219a4fac00d40118002474c3e882b500fe1bac3c080190a3e09b416481bb0f82) (q (ReplayFast.packedGroup 2 0x94005836f000a002c00680030022001c00a86bd06a64c8445788ad10b60c8450d8001004a00fc0b58303001e05c2003c0010022001c002800906920d2c55b81551459004600680130035003e2dc8614800700040088001004a002400783290006028a007c00d001e004e0318012801f002400680050146) (ReplayFast.packedGroup 1 0x40018083000600040ef8005000e05dc0b2400780060004012800504aa05140e281df0aea011400080c100d9001604780038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32842 : (runProg 6 (evenMask 217) (s32842,get4 s32842 0) p32842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z7633 u94 94),(R u1 Z4 1)⟩,⟨Z895,Z4688,Z895,Z895⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5731 u103 103),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2724 53),(R Z6891 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3833,(R (R Z7832 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1101,Z5165,Z1101,Z1101⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨Z2908,Z7068,Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R (R Z4193 u23 23) u87 87) u91 91),Z387,Z387⟩,⟨Z1367,(R (R Z5284 u23 23) u87 87),Z1367,Z1367⟩,⟨(R Z2346 u110 110),(R Z6310 u94 94),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3052,(R Z7238 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z632 78),(R Z4366 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z5404,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6628 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7689 u94 94),(R u65 Z26 65)⟩,⟨(R Z942 u23 23),(R (R Z5064 u23 23) u87 87),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2040,Z5800,Z2040,Z2040⟩,⟨(R u117 Z2744 117),(R Z6928 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u65 Z208 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5190,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2226,(R (R Z6100 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 Z2933 121),Z7115,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R (R Z4226 u23 23) u87 87),Z440,Z440⟩,⟨Z1436,(R (R Z5300 u23 23) u87 87),Z1436,Z1436⟩,⟨Z2412,Z6374,Z2412,Z2412⟩,⟨(R Z3100 u128 128),Z7281,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4526 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1793,(R Z5476 u91 91),Z1793,Z1793⟩,⟨Z2633,Z6682,Z2633,Z2633⟩,⟨Z3424,(R Z7479 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R Z7736 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5084,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2097 57),Z5841,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2781 117),(R Z6972 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4125,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u121 Z1271 121),(R (R (R Z5213 u23 23) u87 87) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u42 42),(R (R Z6168 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2950 57),(R Z7168 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4248 u23 23) u87 87),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1497 u94 94),(R Z5322 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2450 u79 79),Z6440,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3178,(R (R Z7342 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u15 Z722 15),Z4597,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),(R Z5538 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩,⟨Z3506,(R (R Z7521 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3786,(R Z7783 u110 110),(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),Z5113,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2176 106),Z5958,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2833 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4167,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1322,(R (R Z5232 u23 23) u87 87),Z1322,Z1322⟩,⟨Z2287,Z6226,Z2287,Z2287⟩,⟨(R u57 Z3001 57),Z7195,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4303,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),(R Z5372 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2477 u64 64),Z6508,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3257,(R (R (R Z7394 u64 64) u110 110) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u96 Z803 96),Z4644,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5575,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2701,Z6803,Z2701,Z2701⟩,⟨Z3582,(R (R Z7577 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R (R Z7642 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z903,Z4704,Z903,Z903⟩,⟨Z1986,(R Z5741 u103 103),Z1986,Z1986⟩,⟨(R u53 Z2729 53),Z6901,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3841,(R (R Z7836 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1114,Z5171,Z1114,Z1114⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R u57 Z2914 57),Z7080,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4198 u23 23) u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1398,(R (R Z5288 u23 23) u87 87),Z1398,Z1398⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),Z6330,(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨(R Z3073 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z644,Z4398,Z644,Z644⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5409,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2582,Z6642,Z2582,Z2582⟩,⟨Z3375,Z7458,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R (R Z7704 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5068 u23 23) u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2053 u38 38),Z5817,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2749 117),(R Z6936 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3880,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5197 u23 23) u87 87) u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨(R u121 Z2937 121),(R Z7124 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4232 u23 23) u87 87),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1447,(R (R Z5304 u23 23) u87 87),Z1447,Z1447⟩,⟨(R u15 Z2416 15),Z6390,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3104 u128 128),(R (R (R Z7289 u64 64) u110 110) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4536 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1814 u103 103),(R Z5492 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2646,(R Z6690 u110 110),Z2646,Z2646⟩,⟨Z3470,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3749,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5094 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5849,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6982 u94 94),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4134,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1288,(R (R (R Z5217 u23 23) u87 87) u91 91),Z1288,Z1288⟩,⟨(R u106 Z2270 106),Z6182,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2973 121),Z7173,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4256 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1507,Z5331,Z1507,Z1507⟩,⟨Z2454,Z6450,Z2454,Z2454⟩,⟨Z3183,(R (R Z7352 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z728 15),Z4612,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1851 68),Z5551,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,Z6736,Z2683,Z2683⟩,⟨Z3548,(R Z7528 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3795,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z5142 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5974,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2859,Z7034,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z4175,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1336 u94 94),(R (R (R Z5260 u23 23) u87 87) u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2299,Z6238,Z2299,Z2299⟩,⟨(R u57 Z3011 57),Z7199,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4328 u91 91) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5388,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2487,Z6526,Z2487,Z2487⟩,⟨(R Z3261 u128 128),(R Z7401 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),Z5585,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,Z6826,Z2706,Z2706⟩,⟨Z3589,(R Z7588 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R Z7659 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z913,Z4724,Z913,Z913⟩,⟨Z1998,(R Z5749 u103 103),Z1998,Z1998⟩,⟨(R u53 Z2736 53),Z6908,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3860,(R (R Z7841 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1123 u94 94),Z5176,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2217,Z6058,Z2217,Z2217⟩,⟨(R u57 Z2922 57),(R Z7091 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4210 u23 23) u87 87) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),(R (R Z5292 u23 23) u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2404,(R (R Z6346 u64 64) u128 128),Z2404,Z2404⟩,⟨Z3086,(R Z7254 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z683 78),Z4412,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u102 Z1750 102),Z5415,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2602,Z6654,Z2602,Z2602⟩,⟨Z3382,(R (R Z7467 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R Z7722 u64 64) u128 128),Z35⟩,⟨(R u4 Z976 4),(R (R Z5072 u23 23) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z2070 102),Z5823,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2753,Z6944,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),Z3884,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1231 u87 87),(R (R Z5202 u23 23) u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨(R u121 Z2941 121),(R (R Z7133 u94 94) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4237 u23 23) u87 87),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1470,(R (R Z5308 u23 23) u87 87),Z1470,Z1470⟩,⟨(R u15 Z2420 15),Z6402,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7297 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4543 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1818,(R Z5501 u91 91),Z1818,Z1818⟩,⟨Z2661,Z6702,Z2661,Z2661⟩,⟨Z3489,(R Z7491 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5101 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),Z5859,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6994 u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4156,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1302,(R (R (R Z5221 u23 23) u87 87) u91 91),Z1302,Z1302⟩,⟨Z2276,(R Z6194 u94 94),Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7185,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4288,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5336,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2459,(R Z6478 u110 110),Z2459,Z2459⟩,⟨Z3211,(R Z7359 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),Z4622,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1859 68),Z5559,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2691,Z6750,Z2691,Z2691⟩,⟨Z3566,(R (R Z7560 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R (R Z7811 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1081,(R Z5146 u103 103),Z1081,Z1081⟩,⟨(R (R u106 Z2187 106) u110 110),Z6002,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z2883 u64 64),Z7041,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4181,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1340 u94 94),(R (R (R Z5264 u23 23) u87 87) u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2319,Z6270,Z2319,Z2319⟩,⟨(R u57 Z3015 57),(R Z7205 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4344 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5395,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6554 u94 94) u110 110),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3325,Z7431,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z851 65),Z4676,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1962 102),(R Z5721 u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2713,(R Z6845 u94 94),Z2713,Z2713⟩,⟨Z3595,(R (R Z7617 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7681 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5057 u23 23) u87 87),Z917,Z917⟩,⟨Z2030,Z5792,Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6915,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u1 Z186 1)⟩,⟨(R Z1127 u94 94),Z5183,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2222,(R Z6086 u110 110),Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z7111,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4220 u23 23) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1431 96),(R (R Z5296 u23 23) u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2408 15),Z6354,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3093,(R (R Z7271 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4518 u103 103),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1771,(R Z5430 u91 91),Z1771,Z1771⟩,⟨Z2611,(R (R Z6670 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3417,(R Z7475 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z5080,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2076,Z5835,Z2076,Z2076⟩,⟨(R u53 Z2758 53),(R Z6955 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z3914 u91 91),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1248 57),(R (R Z5206 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6154 u110 110),Z2242,Z2242⟩,⟨(R u121 Z2945 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4241 u23 23) u87 87),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1485,(R (R Z5312 u23 23) u87 87),Z1485,Z1485⟩,⟨Z2433,Z6426,Z2433,Z2433⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4590,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1828 4),(R Z5508 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R (R Z6710 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3498,(R (R Z7511 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z146 4)⟩,⟨Z1023,Z5108,Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z5865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2809 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4163,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1312,(R (R Z5228 u23 23) u87 87),Z1312,Z1312⟩,⟨(R u106 Z2281 106),Z6214,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2981 121),Z7191,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4292,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1569 15),(R Z5366 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2467,(R (R Z6491 u64 64) u128 128),Z2467,Z2467⟩,⟨(R Z3235 u64 64),(R (R Z7382 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4632,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1864 68),Z5568,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,(R (R Z6778 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R (R Z7826 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1091,Z5159,Z1091,Z1091⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨Z2901,Z7051,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4189 u23 23) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,(R (R Z5278 u23 23) u87 87),Z1349,Z1349⟩,⟨Z2336,(R (R Z6292 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u121 Z3036 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z595,(R Z4354 u91 91),Z595,Z595⟩,⟨(R u65 Z1689 65),Z5399,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩,⟨⟨Z869,Z4683,Z869,Z869⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5726 u103 103),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2717,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2717,Z2717⟩,⟨Z3602,(R Z7627 u110 110),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7637,(R u1 Z7 1)⟩,⟨Z897,Z4689,Z897,Z897⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5734 u103 103),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2725 53),Z6895,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3835,(R Z7833 u110 110),(R u68 Z169 68)⟩,⟨Z1103,Z5166,Z1103,Z1103⟩,⟨Z2207,Z6034,Z2207,Z2207⟩,⟨(R Z2909 u128 128),Z7071,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4194 u23 23) u87 87) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R (R Z5285 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2351,Z6318,Z2351,Z2351⟩,⟨Z3061,Z7243,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z633 78),(R Z4368 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5405,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3359,Z7455,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7691 u94 94),(R u65 Z28 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5065 u23 23) u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2047,Z5801,Z2047,Z2047⟩,⟨(R u117 Z2745 117),Z6929,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,(R (R Z7852 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5192,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨(R u121 Z2934 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4228 u23 23) u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1438 96),(R (R Z5301 u23 23) u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2413,Z6378,Z2413,Z2413⟩,⟨(R Z3101 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4528 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1799,(R Z5481 u91 91),Z1799,Z1799⟩,⟨Z2634,(R (R Z6685 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3425,Z7480,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3743,(R Z7738 u94 94),Z88⟩,⟨(R u68 Z999 68),Z5086,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2099 57),Z5842,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6976,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u102 Z270 102),Z4126,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u121 Z1279 121),(R (R (R Z5214 u23 23) u87 87) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z6170,Z2267,Z2267⟩,⟨(R u57 Z2951 57),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4249 u23 23) u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1498 u94 94),(R Z5325 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6442,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3179 u64 64),(R Z7343 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4600,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1837 4),(R Z5539 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2674,Z6720,Z2674,Z2674⟩,⟨Z3531,(R Z7522 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3787,(R (R Z7786 u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u117 Z1058 117),Z5114,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2177 106),Z5962,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2834 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4168,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R (R Z5233 u23 23) u87 87),Z1328,Z1328⟩,⟨Z2293,(R (R Z6230 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u57 Z3002 57),Z7196,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4305,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1638 96),Z5382,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2478 u64 64),Z6510,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7396 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4646,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5576,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2703,(R (R Z6805 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3583,(R Z7578 u94 94),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7646 u94 94),(R u1 Z12 1)⟩,⟨Z905,Z4708,Z905,Z905⟩,⟨Z1990,(R Z5743 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2731 53),Z6902,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R Z7837 u110 110),(R u68 Z173 68)⟩,⟨Z1115,Z5172,Z1115,Z1115⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨(R u57 Z2917 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4199 u23 23) u87 87),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1403,(R (R Z5289 u23 23) u87 87),Z1403,Z1403⟩,⟨Z2401,(R Z6334 u110 110),Z2401,Z2401⟩,⟨(R Z3074 u64 64),(R Z7248 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4400,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u102 Z1744 102),Z5410,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2585,Z6646,Z2585,Z2585⟩,⟨Z3376,(R (R Z7460 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7711 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5069 u23 23) u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2056 u38 38),Z5819,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2750 117),Z6937,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),(R (R Z5199 u23 23) u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2235,Z6116,Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z7126,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4233 u23 23) u87 87),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1450,(R (R Z5305 u23 23) u87 87),Z1450,Z1450⟩,⟨(R u15 Z2417 15),Z6394,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3105,Z7290,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z711 15),(R Z4537 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1815,(R Z5493 u91 91),Z1815,Z1815⟩,⟨Z2649,(R Z6694 u110 110),Z2649,Z2649⟩,⟨Z3471,Z7486,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R Z7751 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5095 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5852,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2786 117),Z6990,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4146 u103 103),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1299,(R (R (R Z5218 u23 23) u87 87) u91 91),Z1299,Z1299⟩,⟨(R u106 Z2271 106),Z6184,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2974 121),(R Z7178 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4258,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1509,Z5332,Z1509,Z1509⟩,⟨Z2455,Z6466,Z2455,Z2455⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7353 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z729 15),Z4616,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1853 68),Z5552,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,Z6742,Z2684,Z2684⟩,⟨Z3550,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3797,(R (R Z7795 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1070 u87 87),(R Z5143 u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5978,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2878,(R (R Z7035 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),Z4176,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1337 u94 94),(R (R (R Z5261 u23 23) u87 87) u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2302,Z6246,Z2302,Z2302⟩,⟨(R u57 Z3012 57),Z7200,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4336 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5389,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2489,(R (R Z6530 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3317,(R (R Z7410 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1951 102),Z5586,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2707,(R (R Z6828 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3591,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R Z7666 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z914,Z4727,Z914,Z914⟩,⟨Z1999,(R Z5750 u103 103),Z1999,Z1999⟩,⟨(R u117 Z2737 117),Z6910,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R (R Z7842 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1124 u94 94),Z5177,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨(R u57 Z2926 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4212 u23 23) u87 87) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1418,(R (R Z5293 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u15 Z2405 15),(R (R Z6347 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3087,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z689 78),Z4414,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5417,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2607,(R Z6658 u110 110),Z2607,Z2607⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3730,(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z5073 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z2071 102),Z5826,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2754 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3885,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1235,(R (R Z5203 u23 23) u87 87),Z1235,Z1235⟩,⟨Z2239,(R Z6130 u94 94),Z2239,Z2239⟩,⟨(R u121 Z2942 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4238 u23 23) u87 87),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1471,(R (R Z5309 u23 23) u87 87),Z1471,Z1471⟩,⟨(R u15 Z2421 15),(R Z6410 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7298,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4544 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1822 4),(R Z5502 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,(R (R Z6705 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3491,(R (R Z7500 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5104 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),Z5860,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,(R Z6998 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4158,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1305,(R (R (R Z5224 u23 23) u87 87) u103 103),Z1305,Z1305⟩,⟨Z2278,Z6206,Z2278,Z2278⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4289,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1553,Z5338,Z1553,Z1553⟩,⟨Z2461,Z6486,Z2461,Z2461⟩,⟨(R Z3232 u64 64),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4624,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1860 68),Z5563,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z6751,Z2693,Z2693⟩,⟨Z3568,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R (R Z7816 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1087,(R Z5147 u103 103),Z1087,Z1087⟩,⟨(R (R u106 Z2188 106) u110 110),Z6006,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2892,Z7042,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),Z4183,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1343,(R (R (R Z5265 u23 23) u87 87) u103 103),Z1343,Z1343⟩,⟨Z2320,(R Z6278 u110 110),Z2320,Z2320⟩,⟨(R u121 Z3026 121),(R (R Z7214 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4345 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5396,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2505 u128 128),(R Z6558 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3331,(R (R Z7433 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z854 65),Z4680,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1963 102),(R Z5723 u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2714,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2714,Z2714⟩,⟨Z3596,Z7621,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u65 Z22 65)⟩,⟨(R Z938 u23 23),(R (R (R Z5058 u23 23) u87 87) u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2035,Z5794,Z2035,Z2035⟩,⟨(R u117 Z2741 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3873,(R (R Z7847 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R Z1128 u94 94),Z5185,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z7112,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4221 u23 23) u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1432 96),(R (R Z5297 u23 23) u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,⟨Z3094,(R Z7274 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4520 u103 103),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1782,(R (R Z5457 u91 91) u103 103),Z1782,Z1782⟩,⟨Z2613,(R (R Z6672 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3418,Z7476,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R (R Z7731 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z5081,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2081 u103 103),Z5837,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2760 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z3930 u103 103),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u57 Z1253 57),(R (R Z5207 u23 23) u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,Z6158,Z2248,Z2248⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4244 u23 23) u87 87),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1487,(R Z5313 u91 91),Z1487,Z1487⟩,⟨Z2439,Z6430,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4592,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1831 4),(R Z5534 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,(R (R Z6712 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3501,(R Z7512 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,Z7780,(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z5109,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2164 106),Z5866,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2817 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4164,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R (R Z5229 u23 23) u87 87),Z1313,Z1313⟩,⟨(R u106 Z2282 106),(R Z6218 u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7192 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4296,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1572 15),(R Z5367 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2469,(R Z6493 u94 94),Z2469,Z2469⟩,⟨Z3237,(R (R Z7387 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4637,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨Z2698,(R (R Z6792 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3578,Z7572,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R Z7827 u110 110),(R u68 Z165 68)⟩,⟨Z1093,Z5161,Z1093,Z1093⟩,⟨Z2194,Z6022,Z2194,Z2194⟩,⟨Z2904,(R (R Z7052 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4190 u23 23) u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,(R (R Z5281 u23 23) u87 87),Z1358,Z1358⟩,⟨(R Z2342 u110 110),Z6294,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z3037 121),Z7232,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,(R Z4358 u91 91),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,(R (R Z7443 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z882,Z4684,Z882,Z882⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5728 u103 103),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2718,(R (R Z6882 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3603,(R (R (R Z7629 u64 64) u110 110) u128 128),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7640,(R u1 Z8 1)⟩,⟨Z899,Z4690,Z899,Z899⟩,⟨Z1982,(R Z5736 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2726 53),(R Z6897 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3837,Z7834,(R u68 Z170 68)⟩,⟨Z1105,Z5168,Z1105,Z1105⟩,⟨Z2209,Z6036,Z2209,Z2209⟩,⟨(R Z2910 u128 128),(R Z7072 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4196 u23 23) u87 87) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,(R (R Z5286 u23 23) u87 87),Z1396,Z1396⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6322,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3068,Z7245,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z634 78),(R Z4380 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1736 u42 42),Z5406,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3372,Z7456,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R (R Z7693 u94 94) u110 110),(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R (R Z5066 u23 23) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨(R u117 Z2747 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5193 u23 23) u87 87) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2232,Z6106,Z2232,Z2232⟩,⟨(R u121 Z2935 121),(R Z7118 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4229 u23 23) u87 87),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),(R (R Z5302 u23 23) u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2414 15),Z6382,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3102,(R (R Z7286 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z708 15),(R Z4529 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1805,(R Z5486 u91 91),Z1805,Z1805⟩,⟨Z2635,(R (R Z6686 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3465,(R (R Z7482 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3745,(R Z7739 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z5087,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2100 57),Z5843,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2783 117),Z6979,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4127,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u121 Z1280 121),(R (R (R Z5215 u23 23) u87 87) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),Z6174,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2953 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,(R (R Z4250 u23 23) u87 87),Z517,Z517⟩,⟨Z1499,(R Z5326 u91 91),Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6446 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3180 u64 64),Z7350,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4604,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1838 4),(R Z5540 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z6721 u94 94),Z2677,Z2677⟩,⟨Z3546,(R Z7525 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R Z7787 u110 110),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z5140 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2178 106),Z5966,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2843 117),(R Z7031 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4172,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,(R (R Z5234 u23 23) u87 87),Z1329,Z1329⟩,⟨Z2295,(R (R Z6232 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u57 Z3003 57),Z7197,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4308,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1640 96),Z5383,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2479 u64 64),(R Z6518 u110 110),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3259 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5583,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2704,(R (R Z6817 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3585,Z7586,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z7649 u94 94),(R u1 Z13 1)⟩,⟨Z908,Z4716,Z908,Z908⟩,⟨Z1995,(R Z5745 u103 103),Z1995,Z1995⟩,⟨(R u53 Z2732 53),Z6905,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3858,(R Z7838 u110 110),(R u68 Z174 68)⟩,⟨Z1118,Z5173,Z1118,Z1118⟩,⟨Z2215,Z6050,Z2215,Z2215⟩,⟨(R u57 Z2918 57),Z7087,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4200 u23 23) u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1404,(R (R Z5290 u23 23) u87 87),Z1404,Z1404⟩,⟨Z2402,Z6338,Z2402,Z2402⟩,⟨(R Z3075 u64 64),(R Z7249 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4404,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u106 Z1746 106),Z5412,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2599,(R (R Z6650 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3378,Z7462,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R (R Z7717 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R (R Z5070 u23 23) u87 87),Z970,Z970⟩,⟨(R u102 Z2067 102),Z5821,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2751 117),(R Z6942 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,Z3882,Z225,Z225⟩,⟨(R u96 Z1226 96),(R (R Z5200 u23 23) u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2236,Z6118,Z2236,Z2236⟩,⟨(R u121 Z2939 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4234 u23 23) u87 87),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1455,(R (R Z5306 u23 23) u87 87),Z1455,Z1455⟩,⟨Z2418,(R (R Z6398 u64 64) u128 128),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7291 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4541 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1816 u103 103),(R Z5498 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2659,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2659,Z2659⟩,⟨Z3472,(R (R Z7487 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5097 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5855,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4148 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R (R (R Z5219 u23 23) u87 87) u91 91),Z1300,Z1300⟩,⟨(R u106 Z2272 106),Z6186,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7179,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4272 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨Z2456,Z6470,Z2456,Z2456⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7354 u94 94),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4618,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1854 68),Z5555,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2689,(R (R Z6747 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3563,(R (R Z7538 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,(R (R Z7796 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1076,(R Z5144 u103 103),Z1076,Z1076⟩,⟨(R (R u106 Z2185 106) u110 110),Z5982,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z2880 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4178,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R (R (R Z5262 u23 23) u87 87) u103 103),Z1338,Z1338⟩,⟨Z2316,(R Z6254 u94 94),Z2316,Z2316⟩,⟨(R u57 Z3013 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4340 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5390,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2498,(R (R Z6532 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3319,Z7421,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),Z4670,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),(R Z5717 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2709,(R Z6829 u94 94),Z2709,Z2709⟩,⟨Z3593,(R (R Z7604 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R Z7672 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z915,Z4730,Z915,Z915⟩,⟨Z2001,(R Z5752 u103 103),Z2001,Z2001⟩,⟨(R u117 Z2738 117),(R Z6913 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3862,(R Z7843 u110 110),(R u1 Z181 1)⟩,⟨Z1125,Z5179,Z1125,Z1125⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z7105,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4217 u23 23) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1419 u32 32),(R (R Z5294 u23 23) u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,(R (R Z6348 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3088,Z7262,Z3088,Z3088⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4416,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1765,(R Z5424 u91 91),Z1765,Z1765⟩,⟨Z2608,Z6662,Z2608,Z2608⟩,⟨Z3413,(R (R Z7473 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R Z7727 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5077 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z2072 102),Z5833,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2755 53),Z6947,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3886,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u57 Z1239 57),(R (R Z5204 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨(R u121 Z2943 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4239 u23 23) u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1472,(R (R Z5310 u23 23) u87 87),Z1472,Z1472⟩,⟨Z2428,Z6422,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7303 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4548 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),(R Z5506 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,(R (R Z6706 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3493,Z7501,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),Z5106,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),Z5861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,Z4161,Z334,Z334⟩,⟨Z1310,(R (R Z5226 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u106 Z2279 106),Z6208,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2979 121),Z7188,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1565 15),Z5339,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2463,(R (R Z6489 u64 64) u128 128),Z2463,Z2463⟩,⟨(R Z3233 u64 64),Z7367,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4626,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1862 68),Z5564,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6761,Z2694,Z2694⟩,⟨Z3570,(R (R Z7565 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R (R Z7817 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1088,Z5157,Z1088,Z1088⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨Z2895,(R Z7043 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),Z4184,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,(R (R (R Z5266 u23 23) u87 87) u103 103),Z1346,Z1346⟩,⟨Z2321,Z6286,Z2321,Z2321⟩,⟨(R u121 Z3027 121),(R Z7217 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4352 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z5397,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6562 u94 94),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3337,(R Z7434 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z859,Z4681,Z859,Z859⟩,⟨(R u102 Z1966 102),(R Z5724 u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2715,(R (R Z6855 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3599,(R (R Z7622 u64 64) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7686 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z940 u23 23),(R (R Z5059 u23 23) u87 87),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2038,Z5795,Z2038,Z2038⟩,⟨(R u117 Z2742 117),Z6917,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3874,(R (R Z7848 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1182,Z5188,Z1182,Z1182⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z7113,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4222 u23 23) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),(R (R Z5298 u23 23) u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2410 15),(R Z6362 u94 94),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3098,Z7276,Z3098,Z3098⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4522 u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1787,(R (R Z5462 u91 91) u103 103),Z1787,Z1787⟩,⟨Z2623,(R Z6674 u110 110),Z2623,Z2623⟩,⟨Z3420,Z7477,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z5082,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u53 Z2762 53),(R Z6967 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u102 Z264 102),(R (R Z4122 u23 23) u87 87),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u121 Z1268 121),(R (R (R Z5208 u23 23) u87 87) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨(R u57 Z2947 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R (R Z4245 u23 23) u87 87),Z493,Z493⟩,⟨(R Z1495 u94 94),(R Z5319 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2448 u103 103),(R Z6434 u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3158,Z7329,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z720 15),Z4594,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1833 4),(R Z5535 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6713,Z2668,Z2668⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,(R (R Z7781 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u53 Z1041 53),Z5111,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2166 106),Z5867,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2818 53),Z7020,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4165,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1314,(R (R Z5230 u23 23) u87 87),Z1314,Z1314⟩,⟨(R u106 Z2284 106),Z6222,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z2999,Z7193,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4297,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1583 96),(R Z5369 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2472,(R Z6494 u94 94),Z2472,Z2472⟩,⟨Z3255,(R (R Z7391 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z799 78),Z4638,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1885 53),Z5571,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2699,Z6795,Z2699,Z2699⟩,⟨Z3579,Z7575,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u68 Z166 68)⟩,⟨Z1094,Z5163,Z1094,Z1094⟩,⟨Z2196,(R (R Z6026 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z2906 u128 128),(R Z7058 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4191 u23 23) u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R (R Z5282 u23 23) u87 87),Z1363,Z1363⟩,⟨(R Z2344 u110 110),Z6298,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3039 121),Z7235,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4363 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6600 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,(R Z7444 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z885,Z4685,Z885,Z885⟩,⟨(R u102 Z1973 102),(R Z5729 u103 103),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2721 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R (R Z7631 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7641,(R u1 Z9 1)⟩,⟨Z901,Z4700,Z901,Z901⟩,⟨Z1984,(R Z5737 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2728 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3839,Z7835,(R u68 Z171 68)⟩,⟨Z1108,Z5170,Z1108,Z1108⟩,⟨Z2210,Z6038,Z2210,Z2210⟩,⟨(R Z2911 u128 128),Z7076,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4197 u23 23) u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1397,(R (R Z5287 u23 23) u87 87),Z1397,Z1397⟩,⟨(R (R Z2372 u14 14) u38 38),Z6326,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨Z3072,Z7246,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z635 78),Z4396,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5408,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2581,(R Z6638 u110 110),Z2581,Z2581⟩,⟨Z3373,(R Z7457 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R (R Z5067 u23 23) u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2052 u38 38),Z5813,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2748 117),Z6934,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3879,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),(R (R Z5194 u23 23) u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2233,Z6110,Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z7122,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4230 u23 23) u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),(R (R Z5303 u23 23) u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2415,(R Z6386 u110 110),Z2415,Z2415⟩,⟨(R Z3103 u128 128),(R Z7287 u110 110),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4532 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1813 u103 103),(R Z5490 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2645,(R (R Z6688 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3469,(R Z7483 u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3746,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5088 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2102 57),Z5848,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2784 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R Z4132 u91 91),Z281,Z281⟩,⟨(R Z1282 u91 91),(R (R (R Z5216 u23 23) u87 87) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2269 106),Z6178,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2955 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4252 u23 23) u87 87),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1505,(R Z5329 u103 103),Z1505,Z1505⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6448 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3182 u64 64),Z7351,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4609,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1848 68),(R Z5541 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,(R (R Z6730 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3547,(R (R Z7527 u94 94) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3791,(R (R Z7790 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z5141 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2182 106),Z5970,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R (R Z7033 u64 64) u110 110) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u4 Z352 4),Z4173,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1335 u94 94),(R (R (R Z5259 u23 23) u87 87) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2296,Z6234,Z2296,Z2296⟩,⟨(R u57 Z3010 57),(R Z7198 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4314 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),Z5386,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2485,Z6524,Z2485,Z2485⟩,⟨(R Z3260 u128 128),Z7400,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z5584,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2705,Z6818,Z2705,Z2705⟩,⟨Z3586,(R (R Z7587 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z14 1)⟩,⟨Z911,Z4722,Z911,Z911⟩,⟨Z1996,(R Z5748 u103 103),Z1996,Z1996⟩,⟨(R u53 Z2735 53),(R Z6907 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,Z3859,(R (R (R Z7839 u64 64) u110 110) u128 128),Z175⟩,⟨Z1121,Z5174,Z1121,Z1121⟩,⟨Z2216,Z6052,Z2216,Z2216⟩,⟨(R u57 Z2921 57),Z7089,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4209 u23 23) u87 87) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1409,(R (R Z5291 u23 23) u87 87),Z1409,Z1409⟩,⟨Z2403,Z6342,Z2403,Z2403⟩,⟨Z3076,(R Z7250 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z680 78),Z4408,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5414,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2601,(R (R Z6652 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3380,Z7466,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7721,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z5071 u23 23) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z2068 102),Z5822,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2752 117),Z6943,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨(R u96 Z1228 96),(R (R Z5201 u23 23) u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2237,Z6122,Z2237,Z2237⟩,⟨(R u121 Z2940 121),(R Z7131 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4236 u23 23) u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1469,(R (R Z5307 u23 23) u87 87),Z1469,Z1469⟩,⟨(R u15 Z2419 15),(R (R Z6400 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7292 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4542 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1817 u103 103),(R Z5500 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2660,Z2660⟩,⟨Z3488,(R (R Z7488 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,(R Z7756 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5100 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5856,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2788 117),(R Z6993 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4153,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1301,(R (R (R Z5220 u23 23) u87 87) u91 91),Z1301,Z1301⟩,⟨Z2274,Z6190,Z2274,Z2274⟩,⟨(R u121 Z2976 121),(R Z7184 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4280,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5334,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2458,Z6474,Z2458,Z2458⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7355 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨(R u68 Z1857 68),Z5557,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2690,Z6749,Z2690,Z2690⟩,⟨Z3564,(R (R Z7556 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R (R Z7802 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1078,(R Z5145 u103 103),Z1078,Z1078⟩,⟨(R u106 Z2186 106),Z5986,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2881 u64 64),Z7038,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4180,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1339 u94 94),(R (R (R Z5263 u23 23) u87 87) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2318,Z6266,Z2318,Z2318⟩,⟨(R u57 Z3014 57),Z7204,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4343 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5393,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6542 u94 94),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3321,(R (R Z7422 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),Z4672,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1957 102),(R Z5718 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2710,(R (R Z6838 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3594,Z7616,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R Z7677 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z916,Z4732,Z916,Z916⟩,⟨Z2003,Z5789,Z2003,Z2003⟩,⟨(R u117 Z2739 117),Z6914,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3866,(R Z7844 u110 110),(R u1 Z182 1)⟩,⟨(R Z1126 u94 94),Z5181,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨(R u57 Z2928 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4218 u23 23) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1420 u32 32),(R (R Z5295 u23 23) u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,Z6350,Z2407,Z2407⟩,⟨Z3092,(R (R Z7264 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4517 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1770,(R Z5429 u91 91),Z1770,Z1770⟩,⟨Z2610,Z6666,Z2610,Z2610⟩,⟨Z3415,Z7474,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R Z7728 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z5079,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2073,Z5834,Z2073,Z2073⟩,⟨(R u53 Z2757 53),(R Z6949 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z3906 u23 23) u87 87),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u57 Z1242 57),(R (R Z5205 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4240 u23 23) u87 87),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1473,(R (R Z5311 u23 23) u87 87),Z1473,Z1473⟩,⟨Z2430,Z6424,Z2430,Z2430⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7304,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4552 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1827 4),(R Z5507 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R (R Z6708 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3495,Z7509,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z145 4)⟩,⟨Z1018,Z5107,Z1018,Z1018⟩,⟨(R u121 Z2126 121),Z5862,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z7006,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4162,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R (R Z5227 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u106 Z2280 106),Z6210,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7190,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,(R Z5365 u103 103),Z1566,Z1566⟩,⟨Z2465,(R (R Z6490 u64 64) u128 128),Z2465,Z2465⟩,⟨(R Z3234 u64 64),(R (R Z7369 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4628,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1863 68),Z5566,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2695,(R (R Z6763 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3574,(R (R Z7566 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R Z7822 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1090,Z5158,Z1090,Z1090⟩,⟨Z2191,(R Z6014 u110 110),Z2191,Z2191⟩,⟨Z2898,Z7047,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),Z4186,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,(R (R (R Z5267 u23 23) u87 87) u103 103),Z1347,Z1347⟩,⟨Z2334,(R (R Z6290 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u121 Z3028 121),Z7221,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4353 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1668 1),Z5398,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7439,Z3341,Z3341⟩⟩,⟨⟨Z864,Z4682,Z864,Z864⟩,⟨(R u102 Z1969 102),(R Z5725 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2716,(R (R Z6873 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3601,(R (R Z7626 u64 64) u128 128),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7687 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z941,(R (R (R Z5062 u23 23) u87 87) u103 103),Z941,Z941⟩,⟨Z2039,Z5798,Z2039,Z2039⟩,⟨(R u117 Z2743 117),Z6923,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R (R (R Z7850 u64 64) u110 110) u128 128),(R u65 Z207 65)⟩,⟨Z1198,Z5189,Z1198,Z1198⟩,⟨Z2225,(R (R Z6098 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2932 121),(R Z7114 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,(R (R Z4224 u23 23) u87 87),Z436,Z436⟩,⟨Z1435,(R (R Z5299 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u15 Z2411 15),(R Z6364 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3099 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4524 u103 103),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1789,(R Z5474 u91 91),Z1789,Z1789⟩,⟨Z2632,Z6678,Z2632,Z2632⟩,⟨Z3422,(R (R Z7478 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7735 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5083,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2095 57),Z5839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4124 u23 23) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5211 u23 23) u87 87) u91 91) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u42 42),(R (R Z6166 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2948 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4246 u23 23) u87 87),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1496 u94 94),(R Z5320 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6438,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3177,(R (R Z7331 u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z721 15),Z4596,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1834 4),(R Z5536 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6717,Z2670,Z2670⟩,⟨Z3505,(R Z7518 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3784,Z7782,(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),Z5112,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2171 106),Z5954,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u53 Z2820 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4166,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,(R (R Z5231 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2285,Z6224,Z2285,Z2285⟩,⟨(R u57 Z3000 57),Z7194,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4302,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5371 u103 103),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R Z2475 u64 64),Z6506,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3256,(R Z7392 u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4640,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u53 Z1888 53),Z5573,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2700,Z6798,Z2700,Z2700⟩,⟨Z3581,Z7576,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R (R Z7831 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1098,Z5164,Z1098,Z1098⟩,⟨Z2198,(R (R Z6028 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z2907 u128 128),(R (R Z7067 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4192 u23 23) u87 87),Z384,Z384⟩,⟨Z1364,(R (R Z5283 u23 23) u87 87),Z1364,Z1364⟩,⟨(R Z2345 u110 110),Z6302,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3050 u91 91),(R (R Z7237 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4364 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,Z5403,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,(R Z7450 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z887,Z4686,Z887,Z887⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5730 u103 103),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2722 53),Z6889,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3620,(R (R Z7632 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32842 ok32842)
