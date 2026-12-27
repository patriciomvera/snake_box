import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s27039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 95664223191086) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022420479572934678) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 122052099424288) (lf 8523751535) (lf 8523751535))) (node (node (lf 1384601) (lf 810743599364210734) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 1144013269855305780) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 1022420481854636088) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 1153030368069730352) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 139646903238740) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 117655797940308) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 7231862344203410636812) (lf 68725718605901) (lf 68725718605901)) (lf 1153061709118554334)) (node (node (lf 14966546575) (lf 7896017206044386557996) (lf 14966546575) (lf 14966546575)) (node (lf 97322144410151951708749891) (lf 1135033558257041510) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66528037642343) (lf 738672804677025814) (lf 66528037642343) (lf 66528037642343)) (lf 3457325))) (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1035923579860729902) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 124805710135328) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 140751447654432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 963869285229969460) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 8043744288718243676218) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1044938474623098940) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 8117504244514963456060) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 119854821228549) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1135033558256894036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 7305586271203111387150) (lf 17114587355) (lf 17114587355)) (lf 3211529)) (node (node (lf 1351717) (lf 918828890037256236) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 1022418279878557708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108541313192) (lf 8117450180428713984022) (lf 128108541313192) (lf 128108541313192)) (lf 3309881))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 918833286741590068) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 1022408385884373028) (lf 14966988999) (lf 14966988999)) (node (lf 132506789224625) (lf 7231970443788607258660) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187983) (lf 981886982274367546) (lf 1187983) (lf 1187983)) (node (lf 33538930286629) (lf 1144016568390189114) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120885333) (lf 1022439174492110918) (lf 8120885333) (lf 8120885333)) (node (lf 1040507) (lf 8117504250012521594950) (lf 1040507) (lf 1040507))) (node (node (lf 101165338640532) (lf 126451891093509) (lf 101165338640532) (lf 101165338640532)) (node (lf 1423205656064114732) (lf 1035945570093285462) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 827491) (lf 1153018271159943182) (lf 827491) (lf 827491)) (lf 3178773)) (node (node (lf 10846892702916925472774) (lf 9298140892434703007788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503777987) (lf 1022408384407977998) (lf 15503777987) (lf 15503777987)) (node (lf 1941731) (lf 828752495148040224) (lf 1941731) (lf 1941731)) (lf 3260741))) (node (node (node (lf 598033) (lf 810742499852582956) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 9371909858729212428340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1022424878693253158) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 990883183661137958) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1135019265209892940) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 9371927886321861476428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357961290) (lf 8117206980551277395980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141304224522429)) (node (node (lf 10403094669) (lf 138547391594616) (lf 10403094669) (lf 10403094669)) (node (lf 139100905971885) (lf 9298239996915272777818) (lf 139100905971885) (lf 139100905971885)) (node (lf 65427989127239) (lf 936830091722489876) (lf 65427989127239) (lf 65427989127239)) (lf 3277089)) (node (node (lf 3288670245) (lf 7896017207143898185774) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022413882368851988) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 999895880608120864) (lf 7584194637) (lf 7584194637)) (lf 3539285)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 3959775267) (lf 1144009971320127534) (lf 3959775267) (lf 3959775267)) (node (lf 42336231399437) (lf 1022438071759241238) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 990899676335603744) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 963865986695086126) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 918836585276473402) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1044959920468590648) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 1153042462697816112) (lf 8121131093) (lf 8121131093))) (node (node (lf 83418980840614172431630340) (lf 117656670470230) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289616048152) (lf 1035947767908483156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718556749) (lf 7674638245168773726220) (lf 68725718556749) (lf 68725718556749)) (lf 17249067249)) (node (node (lf 14899429526) (lf 9297969755648862617644) (lf 14899429526) (lf 14899429526)) (node (lf 14161600707) (lf 1144046255204139120) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 891795194289324054) (lf 66527500738633) (lf 66527500738633)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1135002771931463726) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 103360737280032) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 1044957166320730144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270329483268) (lf 1035926879268028468) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 9298122885732774887482) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 140754334220348) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798679) (lf 8191345264005464424508) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 126450683117573) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450858) (lf 1144046255204073556) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827031) (lf 846754799298019342) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 55528894341157) (lf 981879282807242796) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163408068740) (lf 1022424876948422668) (lf 112163408068740) (lf 112163408068740)) (node (lf 893027) (lf 8560280124589605617686) (lf 893027) (lf 893027)) (lf 3473723))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 981883680853753908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 1022420480512458788) (lf 16040730767) (lf 16040730767)) (node (lf 8892402629997261095088) (lf 140748494716964) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 112156897607756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 991317) (lf 1130524466708447312) (lf 991317) (lf 991317)) (node (lf 2089211) (lf 8560280156475442823248) (lf 2089211) (lf 2089211))) (node (node (lf 1270064574753816586) (lf 1144040757645852677) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548475) (lf 9298239994716249522262) (lf 1548475) (lf 1548475)) (node (lf 1892579) (lf 8117459183229922230286) (lf 1892579) (lf 1892579)) (lf 3293461)) (node (node (lf 11342766243) (lf 8855473077860397006892) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 1022420479036063758) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 936838887815544864) (lf 1958115) (lf 1958115)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 963864884028997637) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 1035926877187637300) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1044959919260631078) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 1153049059096592422) (lf 2007267) (lf 2007267))) (node (node (lf 936845489248256140) (lf 117656804573268) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424645268) (lf 1144026463994675276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610379350171) (lf 6051207673089068548108) (lf 122610379350171) (lf 122610379350171)) (lf 9445872513899808129212)) (node (node (lf 14832607387) (lf 139646433427463) (lf 14832607387) (lf 14832607387)) (node (lf 174830805049390) (lf 126451891093604) (lf 174830805049390) (lf 174830805049390)) (node (lf 108203214755541699262988326) (lf 7231862348601457147924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178789)) (node (node (lf 7046832169) (lf 9297969756748374245422) (lf 7046832169) (lf 7046832169)) (node (lf 1044949476249747652) (lf 1022424877485293588) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693613) (lf 990893079265738784) (lf 7315693613) (lf 7315693613)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 9298122879135705120814) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 124804904779802) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 936857579513495584) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812062219) (lf 95666438078510) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849709) (lf 963872580610719802) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933445) (lf 1022424880169648188) (lf 5704933445) (lf 5704933445)) (node (lf 8389566517) (lf 8560280143281303289912) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1080981567373705302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 1144034160575987796) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 8117459182130410602508) (lf 138553297944780) (lf 138553297944780)) (lf 3195139)) (node (node (lf 158331889188880) (lf 7896044227642150830124) (lf 158331889188880) (lf 158331889188880)) (node (lf 55530505150531) (lf 1022395190134030348) (lf 55530505150531) (lf 55530505150531)) (node (lf 108807456308923179341512744) (lf 1044917583901622294) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 7896044232040197341236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 124807857881120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419363505) (lf 6789194542823244169252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11611021453) (lf 98964099989511) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 9371927876426256826426) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1022425980218163268) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 990906273405468734) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 131950455947364) (lf 3825410069) (lf 3825410069)) (node (lf 1126002723126591642) (lf 981902373222563926) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778321) (lf 999877188910317582) (lf 778321) (lf 778321)) (lf 3260685)) (node (node (lf 99517413499043) (lf 1135001672419541036) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736542807803314182) (lf 1022439170599796748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1007727) (lf 1153018271965249562) (lf 1007727) (lf 1007727)) (lf 3277117))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 98964100251700) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 1022438072698765348) (lf 16040845511) (lf 16040845511)) (node (lf 974965) (lf 8560280132286187012132) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 112159112200268) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1135019264605585484) (lf 101716973740181) (lf 101716973740181)) (node (lf 991257) (lf 1022439175968505948) (lf 991257) (lf 991257)) (node (lf 68727329366109) (lf 8560289170271767347292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1794203) (lf 131949449314311) (lf 1794203) (lf 1794203)) (node (lf 16980091067) (lf 9372081014206750490710) (lf 16980091067) (lf 16980091067)) (node (lf 64328477483077) (lf 8191345238716696985614) (lf 64328477483077) (lf 64328477483077)) (lf 3227927)) (node (node (lf 15503515811) (lf 1080958476622889004) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1022438071222370318) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 140748494503968) (lf 1859787) (lf 1859787)) (lf 3342663))) (node (node (node (lf 1646727) (lf 1035922479140667397) (lf 1646727) (lf 1646727)) (node (lf 792729753094504590) (lf 8855473082258443518004) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16174948497) (lf 1022420481317765168) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 8560136023695180660784) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 126452763508820) (lf 5570207763) (lf 5570207763)) (node (lf 12013854871) (lf 1080976068808933452) (lf 12013854871) (lf 12013854871)) (node (lf 9224362949183415074970) (lf 882782497342226444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093884496544902529118)) (node (node (lf 14832607373) (lf 1144052852877934716) (lf 14832607373) (lf 14832607373)) (node (lf 17248493745) (lf 1135039055815114852) (lf 17248493745) (lf 17248493745)) (node (lf 9076870068535266394310) (lf 8560117993903508357140) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309861)) (node (node (lf 12416524455) (lf 918829987132964910) (lf 12416524455) (lf 12416524455)) (node (lf 6107521035) (lf 1022439171136667668) (lf 6107521035) (lf 6107521035)) (node (lf 16980517101) (lf 103358254252064) (lf 16980517101) (lf 16980517101)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 9298140893534214635566) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1022431474957811738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089199) (lf 140750776483872) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 918833288956182580) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 1080966172667183162) (lf 11879686313) (lf 11879686313)) (node (lf 6241820693) (lf 990895278759051324) (lf 6241820693) (lf 6241820693)) (node (lf 16980549813) (lf 8117450201319434911804) (lf 16980549813) (lf 16980549813))) (node (node (lf 1252047977019793414) (lf 1144031962022789206) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 34638576115739) (lf 138546787418196) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604055) (lf 1153042460281896972) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 11476967587) (lf 9297996777246626889772) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 124803965255692) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404873) (lf 1153011674626949142) (lf 132506789404873) (lf 132506789404873)) (lf 3522869))) (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 9297996781644673400884) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 124809468690464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347121) (lf 6936804524210208047140) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171471) (lf 918836587491065914) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 1080966173204283450) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 1044959921273897028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440295481) (lf 1153030369411907652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 466969) (lf 139647037456484) (lf 466969) (lf 466969)) (node (lf 68723570860077) (lf 1035945568885309526) (lf 68723570860077) (lf 68723570860077)) (node (lf 761889) (lf 1153011674090078222) (lf 761889) (lf 761889)) (lf 3211535)) (node (node (lf 810740302977712260) (lf 963864886311043116) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430052551) (lf 1022399588314824718) (lf 14430052551) (lf 14430052551)) (node (lf 811051) (lf 1153035864151556122) (lf 811051) (lf 811051)) (lf 3547567))) (node (node (node (lf 139271) (lf 3506559) (lf 139271) (lf 139271)) (node (lf 34637904994319) (lf 8486466143189543338036) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159878) (lf 1022413883576811558) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 974931) (lf 8560081975002093977638) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1080976069681348684) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 981896875664425036) (lf 101716973625493) (lf 101716973625493)) (node (lf 52233044189211) (lf 140752723886174) (lf 52233044189211) (lf 52233044189211)) (lf 14020088513050138345532)) (node (node (lf 14698373275) (lf 1144046255673950320) (lf 14698373275) (lf 14698373275)) (node (lf 1548461) (lf 1035947769116541018) (lf 1548461) (lf 1548461)) (node (lf 107598678058756990325784612) (lf 1153049057485979662) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162395)) (node (node (lf 2751782949) (lf 1144008871808794668) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022399588717477908) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 1044926379994693664) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490125))) (node (node (node (lf 1646725) (lf 94566926450732) (lf 1646725) (lf 1646725)) (node (lf 1071952929991475342) (lf 1080962874669400116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 1022439173015715888) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7305793455477668479024) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 138546787287045) (lf 14161191059) (lf 14161191059)) (node (lf 135252279705750) (lf 981902372551442516) (lf 135252279705750) (lf 135252279705750)) (node (lf 6241869901) (lf 999876089398689804) (lf 6241869901) (lf 6241869901)) (lf 115457101795695841518534718)) (node (node (lf 990895282450497676) (lf 8043564137036567134252) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17181376688) (lf 1144052852273938532) (lf 17181376688) (lf 17181376688)) (node (lf 62129454243941) (lf 1153024868632461332) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 15637749925) (lf 9298077843139431333934) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 124804636344342) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 999902477677985824) (lf 16980484269) (lf 16980484269)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 1080959575597416494) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 1022424877619511318) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 17180377120) (lf 7584210991) (lf 7584210991))) (node (node (lf 1646745) (lf 837765197128482862) (lf 1646745) (lf 1646745)) (node (lf 62125695672337) (lf 9372080995515052818484) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 1022424879901212728) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 8117504237917893689392) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 139646433132551) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405154423310975000) (lf 1135024762163740756) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6241820749) (lf 7305649320498383061004) (lf 6241820749) (lf 6241820749)) (lf 1148555360443678942)) (node (node (lf 14966513807) (lf 8043591158634331406380) (lf 14966513807) (lf 14966513807)) (node (lf 13356277955) (lf 1144040757646000230) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 747680004065984534) (lf 66528037642341) (lf 66528037642341)) (lf 3522861))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 9298194936729743179822) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 124806381305888) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 999920069864292384) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652990688889487364) (lf 981883683739484212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 8486466146488078221370) (lf 16174686353) (lf 16174686353)) (node (lf 6376054855) (lf 1044959920737026108) (lf 6376054855) (lf 6376054855)) (node (lf 8121147479) (lf 8191291220809935880252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 119855693889626) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 1144040757645852756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 738668406630514702) (lf 1827035) (lf 1827035)) (lf 3227913)) (node (node (lf 55528894275619) (lf 9298077842039919706156) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342723) (lf 846753702403866636) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080992019110232232) (lf 8117504223624242528278) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3326265))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 918833288083767348) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027382927) (lf 1022413883442593828) (lf 14027382927) (lf 14027382927)) (node (lf 141303419117745) (lf 8117414159328276348964) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11745222795) (lf 102263507681338) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 9372080998813587701818) (lf 33538930286613) (lf 33538930286613)) (node (lf 712777) (lf 1044959921408114758) (lf 712777) (lf 712777)) (node (lf 1007707) (lf 8191345269503022563398) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 126452763656294) (lf 1269787) (lf 1269787)) (node (lf 1423205656064065580) (lf 9298194958719975735382) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 843875) (lf 1153022669206519822) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 10847144904496058220550) (lf 9371927868729675431980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 1022413881966198798) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 846766893925957664) (lf 2056429) (lf 2056429)) (lf 3293509))) (node (node (node (lf 335897) (lf 837764097616855084) (lf 335897) (lf 335897)) (node (lf 91277957880799342247591950) (lf 8855419039062914973748) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7583965261) (lf 1022425978204897318) (lf 7583965261) (lf 7583965261)) (node (lf 111830139851395718072385586) (lf 1153030367398641702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1144026463994478597) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1035940071327170636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357961242) (lf 1152999579327774732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131228)) (node (node (lf 14832328853) (lf 138546787581959) (lf 14832328853) (lf 14832328853)) (node (lf 16980091061) (lf 1135026961187274842) (lf 16980091061) (lf 16980091061)) (node (lf 65427989127207) (lf 999880487445200916) (lf 65427989127207) (lf 65427989127207)) (lf 3293473)) (node (node (lf 3825541157) (lf 8043591159733843034158) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022418280415428628) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 140749299908640) (lf 7584194605) (lf 7584194605)) (lf 3211609)))) (node (node (node (node (lf 286727) (lf 3424615) (lf 286727) (lf 286727)) (node (lf 3959775243) (lf 963865984480493614) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140421) (lf 1022439171270885398) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 999906875724562464) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 981880385204600878) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 918836586618650682) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 140752723574840) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 1153043562209460272) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981059645284720644) (lf 117656804687958) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515701) (lf 1080983764853276756) (lf 1515701) (lf 1515701)) (node (lf 14832853197) (lf 1153018271025725452) (lf 14832853197) (lf 14832853197)) (lf 17249050865)) (node (node (lf 14899429518) (lf 9371756731943835041836) (lf 14899429518) (lf 14899429518)) (node (lf 14161633475) (lf 9372081028500401651824) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 936831191234117654) (lf 66527500738601) (lf 66527500738601)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1144009971320422446) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 124807186710560) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488242360368) (lf 140752387293216) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11610988683) (lf 1080962875541815348) (lf 11610988683) (lf 11610988683)) (node (lf 1482931) (lf 9371909862027747311674) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 124807723647038) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 1153042463503122492) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 126452763508836) (lf 3825410071) (lf 3825410071)) (node (lf 1126003273486450842) (lf 138546787582036) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 2089183) (lf 891790796242812942) (lf 2089183) (lf 2089183)) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 94564711563308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112163609419908) (lf 1022425976460066828) (lf 112163609419908) (lf 112163609419908)) (node (lf 893003) (lf 1153042460952985622) (lf 893003) (lf 893003)) (lf 3506491))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 98962758074420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966939847) (lf 1022424878559035428) (lf 14966939847) (lf 14966939847)) (node (lf 9445818464107209818288) (lf 1153029267752779812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1140973581) (lf 102263507845178) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1035940071327039564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 696345) (lf 1022439175163199568) (lf 696345) (lf 696345)) (node (lf 2056411) (lf 1153042464845299792) (lf 2056411) (lf 2056411))) (node (node (lf 1269907) (lf 1144040758250029158) (lf 1269907) (lf 1269907)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1153030365788028942) (lf 1859779) (lf 1859779)) (lf 3326229)) (node (node (lf 11745435815) (lf 1035922480349102124) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 1022424877082640398) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 990882084149297184) (lf 2056431) (lf 2056431)) (lf 3227975))) (node (node (node (lf 1187975) (lf 963864887183458348) (lf 1187975) (lf 1187975)) (node (lf 131403519221927) (lf 1080962874132430900) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 140752723427366) (lf 16174948557) (lf 16174948557)) (node (lf 2007251) (lf 8560118009296671146032) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 119852807913479) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 8855473095452583051340) (lf 12416606375) (lf 12416606375)) (node (lf 121510733439131) (lf 792710503452639244) (lf 121510733439131) (lf 121510733439131)) (lf 9335178535360133824700)) (node (node (lf 12684796045) (lf 1144052852273938437) (lf 12684796045) (lf 12684796045)) (node (lf 12685090993) (lf 1135033558256894052) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 8560027921910960783380) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173)) (node (node (lf 7046897705) (lf 9371756733043346669614) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1022425976996937748) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 999900278654697504) (lf 8389501005) (lf 8389501005)) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 981880382990008366) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 846761398985261082) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 990900775847247904) (lf 17114718439) (lf 17114718439))) (node (node (lf 9597722763) (lf 95665565057031) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 981886979388637242) (lf 11879702697) (lf 11879702697)) (node (lf 5704933397) (lf 891816086956720188) (lf 5704933397) (lf 5704933397)) (node (lf 7852564565) (lf 1153042463234687032) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 117655797940229) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 126450683117652) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 8117504218126684389388) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 2617548835) (lf 8043618180232095678508) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 1022398488668962828) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807751456828358694338600) (lf 140747554947094) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 837768493448773684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 124808529051680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 6936768495413189017636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758505101) (lf 98965107179572) (lf 13758505101) (lf 13758505101)) (node (lf 1532083) (lf 102262635266106) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 1022431477776384068) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 999920069864292414) (lf 2023655) (lf 2023655))) (node (node (lf 204821) (lf 8926462052) (lf 204821) (lf 204821)) (node (lf 1548349) (lf 8855419057754612645974) (lf 1548349) (lf 1548349)) (node (lf 778273) (lf 1044913185855111182) (lf 778273) (lf 778273)) (lf 3293453)) (node (node (lf 99517413531813) (lf 1144008871808499756) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 1044959917515800588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 1153024869035114522) (lf 909387) (lf 909387)) (lf 3309885))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 34637904994347) (lf 1135006070466052148) (lf 34637904994347) (lf 34637904994347)) (node (lf 14966907023) (lf 1022439172210409508) (lf 14966907023) (lf 14966907023)) (node (lf 958547) (lf 1153042461892509732) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 112156897542151) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1144026463994544204) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900401952093700120) (lf 1044959922884509788) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 14020088513050675347548) (lf 1153043565162250332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 131950456012912) (lf 12550627475) (lf 12550627475)) (node (lf 12685058221) (lf 1035947767908565082) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 8560280120191559106574) (lf 57731139018789) (lf 57731139018789)) (lf 3277079)) (node (node (lf 15503581351) (lf 9298239971626505338924) (lf 15503581351) (lf 15503581351)) (node (lf 598085) (lf 1022439170734014478) (lf 598085) (lf 598085)) (node (lf 1859755) (lf 828753594659684384) (lf 1859755) (lf 1859755)) (lf 3375437))) (node (node (node (lf 1187973) (lf 1080958477495304236) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866342) (lf 1035926878395613236) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132505178579145) (lf 1022424879364341808) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 1153024870511509552) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 131950321729620) (lf 1812127763) (lf 1812127763)) (node (lf 16577257623) (lf 1135019264605880396) (lf 16577257623) (lf 16577257623)) (node (lf 9224371956382669815962) (lf 891789696731185164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544902529086)) (node (node (lf 103364428988556) (lf 7527055302971760164908) (lf 103364428988556) (lf 103364428988556)) (node (lf 12617973936) (lf 1144046255204073572) (lf 12617973936) (lf 12617973936)) (node (lf 9076870068535266394278) (lf 1153022669609173012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162407)) (node (node (lf 15637749927) (lf 8043699246124900122670) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 1044959918052671508) (lf 1679563) (lf 1679563)) (node (lf 16175177933) (lf 891816085010481184) (lf 16175177933) (lf 16175177933)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1035923578652753966) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 1022438072027676698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 990906273405468704) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403045515) (lf 98964972666932) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 102262635135034) (lf 11879686289) (lf 11879686289)) (node (lf 5704818709) (lf 1022438074309378108) (lf 5704818709) (lf 5704818709)) (node (lf 16913440948) (lf 8560172059089269456956) (lf 16913440948) (lf 16913440948))) (node (node (lf 1253527) (lf 119855693725786) (lf 1253527) (lf 1253527)) (node (lf 34638576050203) (lf 139646433263700) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1153043559793541132) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1022407284762116108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131957033582792) (lf 1153018271696814102) (lf 131957033582792) (lf 131957033582792)) (lf 3178809))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 9371783757939645825076) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 138003608223776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 8117396144929766834212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1215980696489771014) (lf 102263507550266) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550824083) (lf 9298239979323086733370) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553853078) (lf 140752723673156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 8191345268403510935620) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893333) (lf 1080990361923141637) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 1080981565830103126) (lf 68723570810925) (lf 68723570810925)) (node (lf 663585) (lf 8117315068041846112270) (lf 663585) (lf 663585)) (lf 3244303)) (node (node (lf 810742502000967812) (lf 9298122878036193493036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 1022401787338113038) (lf 15503794375) (lf 15503794375)) (node (lf 614443) (lf 1153042461221421082) (lf 614443) (lf 614443)) (lf 3359043))) (node (node (node (lf 204807) (lf 3539327) (lf 204807) (lf 204807)) (node (lf 61027123601455) (lf 8855401024664405458996) (lf 61027123601455) (lf 61027123601455)) (node (lf 1071971074081079438) (lf 1022418281623388198) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974899) (lf 1153018272770555942) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 112158239719429) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 8486484170782192386124) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 140753059471464) (lf 51133398278219) (lf 51133398278219)) (lf 114852565098911132447113276)) (node (node (lf 14698111123) (lf 1144046255204073479) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 9298194960918998990938) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 738671705165398036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178785)) (node (node (lf 3288670247) (lf 9372080991117006307372) (lf 3288670247) (lf 3288670247)) (node (lf 860233) (lf 124804502126612) (lf 860233) (lf 860233)) (node (lf 1941613) (lf 96761184387104) (lf 1941613) (lf 1941613)) (lf 3375445))) (node (node (node (lf 1253521) (lf 94566053412871) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 9298239976024551850036) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1044959919931719728) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8560172052492199690288) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 138547391594580) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 117654455763028) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8389369947) (lf 1044912086343483404) (lf 8389369947) (lf 8389369947)) (lf 9445881521099734106334)) (node (node (lf 120958896734348) (lf 783720901215895596) (lf 120958896734348) (lf 120958896734348)) (node (lf 140750106329264) (lf 1080990362460094566) (lf 140750106329264) (lf 140750106329264)) (node (lf 66527500755045) (lf 1153035863748902932) (lf 66527500755045) (lf 66527500755045)) (lf 3326247)) (node (node (lf 12416589993) (lf 9371864819434403758126) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022413882503069718) (lf 1663171) (lf 1663171)) (node (lf 15906480301) (lf 140750105313312) (lf 15906480301) (lf 15906480301)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 3959791659) (lf 95665565368366) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1022425977131155478) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 891820483057057824) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646761) (lf 918829990421299246) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 918836584202731578) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1022431476971077688) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 1153035865627951152) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836929063844724740) (lf 139647037456468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 1144031961552699476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369941) (lf 1153011673955860492) (lf 8389369941) (lf 8389369941)) (lf 141304359002353)) (node (node (lf 10335993998) (lf 8855247897879028072492) (lf 10335993998) (lf 10335993998)) (node (lf 13624713411) (lf 9372081023002843512934) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 828744798566613014) (lf 62129454227529) (lf 62129454227529)) (lf 3359023))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 1080959576134516782) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301381) (lf 138000520839200) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992464) (lf 1044956066809085984) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 98964972798004) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8855234388183685070992) (lf 8855401027962940342330) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376054807) (lf 140750105632828) (lf 6376054807) (lf 6376054807)) (node (lf 8523800679) (lf 8560226102284798001212) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 119854821228551) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 131949449314388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587355) (lf 792711602964267022) (lf 17114587355) (lf 17114587355)) (lf 3260681)) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 918844288368394372) (lf 1022420478901846028) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957033337000) (lf 1153035863883120662) (lf 131957033337000) (lf 131957033337000)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 9371864822732938641460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845521) (lf 1022418281489170468) (lf 16040845521) (lf 16040845521)) (node (lf 9445818464107210014928) (lf 8191201135623248773156) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171595) (lf 1035930177802911802) (lf 1171595) (lf 1171595)) (node (lf 31339638464533) (lf 963882476215369804) (lf 31339638464533) (lf 31339638464533)) (node (lf 991319) (lf 140752723689542) (lf 991319) (lf 991319)) (node (lf 1007675) (lf 1153042464174211142) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 1135033558256893957) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 9371981935014948159574) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 1153024868229808142) (lf 811075) (lf 811075)) (lf 3227925)) (node (node (lf 10847144907794660253702) (lf 94566053871660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503909063) (lf 1022418280012775438) (lf 15503909063) (lf 15503909063)) (node (lf 1941707) (lf 882795691481792544) (lf 1941707) (lf 1941707)) (lf 3342661))) (node (node (node (lf 598041) (lf 918828890909671468) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169870) (lf 981883682867068980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965257) (lf 1022431475763118118) (lf 7583965257) (lf 7583965257)) (node (lf 2023669) (lf 8117504232420335550502) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1144026464464650316) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1080976068271964236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357895706) (lf 1153002877862707212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513900345131196)) (node (node (lf 12684845197) (lf 139646433427461) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 1144034160576233562) (lf 16980091053) (lf 16980091053)) (node (lf 57731273252903) (lf 140747420729364) (lf 57731273252903) (lf 57731273252903)) (lf 3359011)) (node (node (lf 7046766629) (lf 8855247898978539700270) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 846758100450377748) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 846777889042399264) (lf 8389501029) (lf 8389501029)) (lf 3277145)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 8855401021365870575662) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 1044942872669356064) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812045835) (lf 95666437914670) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 9298077849736501100602) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 103360737296444) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 8560136028093227171896) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 1035945571099918422) (lf 12147925139) (lf 12147925139)) (node (lf 1515689) (lf 119854821228628) (lf 1515689) (lf 1515689)) (node (lf 16980353243) (lf 1153024868095590412) (lf 16980353243) (lf 16980353243)) (lf 141304291885296)) (node (node (lf 14899396750) (lf 7527109346167288709164) (lf 14899396750) (lf 14899396750)) (node (lf 8338874188302428700867) (lf 1144052852273938552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642313) (lf 990874387567869974) (lf 66528037642313) (lf 66528037642313)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 9372080992216517935150) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 15234220064) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 140753058463776) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13758472331) (lf 98964099989509) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 8855419042361449857082) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 124808529051710) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 1153043563014766652) (lf 17114783959) (lf 17114783959))) (node (node (lf 204823) (lf 126452897726564) (lf 204823) (lf 204823)) (node (lf 1126003273486385306) (lf 139646433427540) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778333) (lf 936826793187606542) (lf 778333) (lf 778333)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 1080958476085788716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1022431474018287628) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 990876586591125530) (lf 892971) (lf 892971)) (lf 3522875))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1035926877187506228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1022425978070679588) (lf 13624729743) (lf 13624729743)) (node (lf 9445818464106941382832) (lf 8117504231320823922724) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214731791) (lf 1135009369605242938) (lf 2214731791) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 1080976068271833164) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120868889) (lf 1044959922079203408) (lf 8120868889) (lf 8120868889)) (node (lf 2056379) (lf 1153043564356943952) (lf 2056379) (lf 2056379))) (node (node (lf 1269899) (lf 131949449314309) (lf 1269899) (lf 1269899)) (node (lf 12685107381) (lf 1135024762164019286) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 8117504219226196017166) (lf 1859747) (lf 1859747)) (lf 3162391)) (node (node (lf 15503532199) (lf 9298194935630231552044) (lf 15503532199) (lf 15503532199)) (node (lf 598087) (lf 1022425976594284558) (lf 598087) (lf 598087)) (node (lf 1958091) (lf 999889283538255904) (lf 1958091) (lf 1958091)) (lf 3260743))) (node (node (node (lf 1253511) (lf 981879285692973100) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 98964100382772) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 1022418282294476848) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 1153022671488221232) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 8926298196) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 1035940072535146572) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029675210) (lf 828739301008474124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2089087)) (node (node (lf 14832279693) (lf 1144052852743716988) (lf 14832279693) (lf 14832279693)) (node (lf 17248526521) (lf 1144040757645852772) (lf 17248526521) (lf 17248526521)) (node (lf 131407277777063) (lf 1153011674492731412) (lf 131407277777063) (lf 131407277777063)) (lf 3227941)) (node (node (lf 11342766245) (lf 837765193840148526) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1022431474555158548) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 1044936275599491104) (lf 8389500973) (lf 8389500973)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 8855419035764380090414) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 1022420479841370138) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958119) (lf 999907975236206624) (lf 1958119) (lf 1958119))) (node (node (lf 10403029131) (lf 1144009971790233646) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 102261292957754) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 936852083230507068) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 936852081955291196) (lf 7852564533) (lf 7852564533))) (node (node (lf 1252013892092182534) (lf 117656670634070) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1531963) (lf 131948912345172) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 8191345237617185357836) (lf 6376087639) (lf 6376087639)) (lf 3260675)) (node (node (lf 87650737709102135901454371) (lf 8855274919476792344620) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55530505183301) (lf 1022399588180606988) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807751488355205487591464) (lf 6936714444521079078934) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424565))) (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 97318390292645) (lf 8855274923874838855732) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 124809334456352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347177) (lf 8560081973902582349860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13758734477) (lf 1135006071070359604) (lf 13758734477) (lf 13758734477)) (node (lf 1466531) (lf 1135009369001066554) (lf 1466531) (lf 1466531)) (node (lf 999917328870719638) (lf 1022438074846249028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023639) (lf 140752253059134) (lf 2023639) (lf 2023639))) (node (node (lf 3825475609) (lf 138547391594596) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 981902374564741206) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376005665) (lf 140747018076174) (lf 6376005665) (lf 6376005665)) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 8043744281021662281772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504451858438) (lf 140752723214348) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909355) (lf 1153029267081691162) (lf 909355) (lf 909355)) (lf 3309887))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 1144013269855010868) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040648847) (lf 1044959919126413348) (lf 16040648847) (lf 16040648847)) (node (lf 958515) (lf 6789194543922755797030) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 1035940071326973957) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 963882478497087564) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 140752723869788) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 1153049062720471132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111123) (lf 1135039056419192944) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 119854821310554) (lf 1548469) (lf 1548469)) (node (lf 107598678076773038304280644) (lf 1153042460416114702) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463)) (node (node (lf 8486285992611741450374) (lf 9372026947921477763116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1044959917650018318) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 936839987327189024) (lf 2056363) (lf 2056363)) (lf 3440973))) (node (node (node (lf 1253509) (lf 1080958476085460999) (lf 1253509) (lf 1253509)) (node (lf 1071953480082866318) (lf 9298194940028278063156) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132505178579089) (lf 1022431476434206768) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 990888681219276848) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 8926462036) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 1144026463994839116) (lf 101167016493206) (lf 101167016493206)) (node (lf 1810525) (lf 936825693675978764) (lf 1810525) (lf 1810525)) (lf 14093884496544902398014)) (node (node (lf 120958896783508) (lf 783720898799976492) (lf 120958896783508) (lf 120958896783508)) (node (lf 17181409464) (lf 138546787582052) (lf 17181409464) (lf 17181409464)) (node (lf 9076870067985174806694) (lf 8117414150532183326740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211559)) (node (node (lf 11879653541) (lf 8486421103894734667822) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 140752723279892) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 936852081955274784) (lf 16175177901) (lf 16175177901)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 95665565499438) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 1044959918455324698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958063) (lf 999913472794427424) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 98961684070407) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 1135009369000935482) (lf 16174686381) (lf 16174686381)) (node (lf 51132995510293) (lf 999902478013808700) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 1153029269363392572) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 1035947767908483077) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 1080990361923141716) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070935) (lf 1153049057351761932) (lf 14967070935) (lf 14967070935)) (lf 3383707)) (node (node (lf 11476983971) (lf 918828887621337132) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1022408384273760268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582760) (lf 8117396137233185439766) (lf 131957033582760) (lf 131957033582760)) (lf 3227961))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 918833285667848244) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989003) (lf 127558583386144) (lf 14966989003) (lf 14966989003)) (node (lf 141303419314385) (lf 8560118002699601379364) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9961448974183116652550) (lf 963872580610506757) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 9372026955618059157562) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1022431477910601798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 1153042464039993412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 1080990363332509798) (lf 12416393367) (lf 12416393367)) (node (lf 1423171021246464044) (lf 117655798054998) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1585318752055590944) (lf 7674638246268285353998) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3260687)) (node (node (lf 810742502202318980) (lf 9371909854331165917228) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023060679) (lf 124804099473422) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 1153043560733065242) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178821))) (node (node (node (lf 204817) (lf 95666437472263) (lf 204817) (lf 204817)) (node (lf 34637770711055) (lf 963869284357554228) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065159822) (lf 846767996055027750) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 811091) (lf 8560118003799113007142) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 112159112495180) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 981896877006602316) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232909905947) (lf 639588115048153100) (lf 52232909905947) (lf 52232909905947)) (lf 141304224653533)) (node (node (lf 14698111115) (lf 1144046255808168048) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 9371981937213971415130) (lf 2072765) (lf 2072765)) (node (lf 65428391796839) (lf 828743699054985236) (lf 65428391796839) (lf 65428391796839)) (lf 3211553)) (node (node (lf 3825541159) (lf 7527082325669036064814) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022407285298987028) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 936845484885409824) (lf 7584194661) (lf 7584194661)) (lf 3424597))) (node (node (node (lf 1384593) (lf 1135001673023848492) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 9372026952319524274228) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 140752723509296) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1153029268558086192) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 138546787287047) (lf 14161207443) (lf 14161207443)) (node (lf 135252279607446) (lf 1035945568885194836) (lf 135252279607446) (lf 135252279607446)) (node (lf 51133398294605) (lf 140746883858444) (lf 51133398294605) (lf 51133398294605)) (lf 1153061709118619886)) (node (node (lf 10403111055) (lf 9297942734051098345516) (lf 10403111055) (lf 10403111055)) (node (lf 4765294659) (lf 9298240003512342544486) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 8191345242015231868948) (lf 57731273498697) (lf 57731273498697)) (lf 3375405)) (node (node (lf 15637815465) (lf 963865983540953134) (lf 15637815465) (lf 15637815465)) (node (lf 1794251) (lf 1022418280549646358) (lf 1794251) (lf 1794251)) (node (lf 1957999) (lf 114354578505760) (lf 1957999) (lf 1957999)) (lf 3375461))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 1135002771931168814) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 1022431474689376278) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 936856480001851424) (lf 7449927727) (lf 7449927727))) (node (node (lf 7379454317793767374980) (lf 95666437783598) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91882494582086001678942224) (lf 8043699252721969889338) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1022438074040942648) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 8191345257408394657840) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182981044251920580612) (lf 981902375437156438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405189058262794264) (lf 119853479051348) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389369933) (lf 8117315066942334484492) (lf 8389369933) (lf 8389369933)) (lf 17249067261)) (node (node (lf 122056126677134) (lf 810742498980167724) (lf 122056126677134) (lf 122056126677134)) (node (lf 14161584323) (lf 1135039055815180400) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 846759197344530454) (lf 62129454227497) (lf 62129454227497)) (lf 3408175))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 9298239972726016966702) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 124806918242336) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 140752253059104) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017446539126980612) (lf 1035926877187244037) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 963872582892437562) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 140752723607612) (lf 5839052823) (lf 5839052823)) (node (lf 8523800663) (lf 1153035866433257532) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 1144034161046044762) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 1135039055815114836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 828740400520101902) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 55528894308389) (lf 963864884029325356) (lf 55528894308389) (lf 55528894308389)) (node (lf 109964384813188) (lf 124803965501452) (lf 109964384813188) (lf 109964384813188)) (node (lf 909421) (lf 8191345243114743496726) (lf 909421) (lf 909421)) (lf 3391803))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 963869282075836468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988943) (lf 846766896543399972) (lf 14966988943) (lf 14966988943)) (node (lf 9445818464107210014896) (lf 1153024869706203172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1433743) (lf 1035930177937129530) (lf 1433743) (lf 1433743)) (node (lf 33538661720085) (lf 981896874993287244) (lf 33538661720085) (lf 33538661720085)) (node (lf 696393) (lf 1022438075651555408) (lf 696393) (lf 696393)) (node (lf 2072827) (lf 8191345275000580702288) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707979) (lf 1135033558995271782) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 1080981566367072342) (lf 12685107373) (lf 12685107373)) (node (lf 811043) (lf 990869989521604622) (lf 811043) (lf 811043)) (lf 3277077)) (node (node (lf 10847144907794593103878) (lf 1144008871808630828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 846754801915494414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 891802890870751264) (lf 1941675) (lf 1941675)) (lf 3162439))) (node (node (node (lf 598057) (lf 94566926155820) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 9371927873127721943092) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965201) (lf 1022438072832983078) (lf 7583965201) (lf 7583965201)) (node (lf 2056437) (lf 1153042462026727462) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 1144026463994478599) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 112158239916108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584816600607743361050) (lf 675616912067182604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445872513900345000124)) (node (node (lf 14832328845) (lf 139646903238776) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705583) (lf 9372081016405773746266) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 6936714443421567451156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457315)) (node (node (lf 3825606697) (lf 810743598491795502) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1022420479438716948) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 891813885987192864) (lf 7315693645) (lf 7315693645)) (lf 3293529)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 963865985822670894) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 140752723296278) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974511) (lf 140750642249760) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 1080959577006932014) (lf 2885787659) (lf 2885787659)) (node (lf 11879702701) (lf 9371864826031473524794) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 882808887701962812) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566549) (lf 1153035866164822072) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147957909) (lf 1080981567239487574) (lf 12147957909) (lf 12147957909)) (node (lf 1515673) (lf 1135026961187029076) (lf 1515673) (lf 1515673)) (node (lf 16980353229) (lf 140746884104204) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 122056126677134) (lf 837764094328520748) (lf 122056126677134) (lf 122056126677134)) (node (lf 1613893) (lf 138001326563388) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 999881586956828694) (lf 66528037642281) (lf 66528037642281)) (lf 3260721))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 837768492375031860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 124807723647008) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363537) (lf 1153012775078117412) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 112711552835723) (lf 98964972961844) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170915) (lf 981886981401952314) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 127558583386174) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 1153049060572987452) (lf 2089207) (lf 2089207))) (node (node (lf 2214797333) (lf 131950321729636) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1144052852273938516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376103969) (lf 990869989521358862) (lf 6376103969) (lf 6376103969)) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 94566053740588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 1022438071088152588) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909411) (lf 140747823382554) (lf 909411) (lf 909411)) (lf 3244349))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 1080962874132299828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966939791) (lf 1022431475628900388) (lf 14966939791) (lf 14966939791)) (node (lf 9445818463007429755056) (lf 8191345250811324891172) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 112158239785036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 991305) (lf 140752723771472) (lf 991305) (lf 991305)) (node (lf 2072701) (lf 1153049061915164752) (lf 2072701) (lf 2072701))) (node (node (lf 1532059) (lf 131950321795184) (lf 1532059) (lf 1532059)) (node (lf 12685107373) (lf 1144031961552978006) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971941) (lf 1153035863346249742) (lf 59930430971941) (lf 59930430971941)) (lf 3211543)) (node (node (lf 11745419427) (lf 9371981911925203976236) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 1022431474152505358) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1044925280483049504) (lf 1958059) (lf 1958059)) (lf 3293511))) (node (node (node (lf 1384583) (lf 94566926286892) (lf 1384583) (lf 1384583)) (node (lf 96218744414351) (lf 1144013269855141940) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 846773493613166640) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 7674692308155511570480) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 126450682986501) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 9371981929517390020684) (lf 16577405079) (lf 16577405079)) (node (lf 9224371956933029609626) (lf 846753699786391564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 69826975096895)) (node (node (lf 14832607381) (lf 1144052852273938439) (lf 14832607381) (lf 14832607381)) (node (lf 17248526513) (lf 131949449314404) (lf 17248526513) (lf 17248526513)) (node (lf 128108608413863) (lf 1153018271562596372) (lf 128108608413863) (lf 128108608413863)) (lf 3260709)) (node (node (lf 11879653543) (lf 837765196256067630) (lf 11879653543) (lf 11879653543)) (node (lf 6107521091) (lf 1022438071625023508) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 140749836845088) (lf 7315497005) (lf 7315497005)) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 981880384332185646) (lf 12550791339) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 1022424877887946778) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 1044943972181000224) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 1035930175722389562) (lf 16174686383) (lf 16174686383)) (node (lf 6241820741) (lf 1022431477239513148) (lf 6241820741) (lf 6241820741)) (node (lf 7852433461) (lf 140750105329724) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256777027746147745798) (lf 117656804851798) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 8053882964) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604059) (lf 8560280119092047478796) (lf 8523604059) (lf 8523604059)) (lf 3326211)) (node (node (lf 11208532131) (lf 837764096744439852) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1022401787203895308) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751488355205353373736) (lf 8117306065240637866006) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473717))) (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 837768494790950964) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 138003473989664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419347153) (lf 1153018272636338212) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7527046280383705464964) (lf 1144013270325116980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466515) (lf 1144016568390025274) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 1022439174357893188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147497) (lf 140753058463806) (lf 8121147497) (lf 8121147497))) (node (node (lf 270361) (lf 139646903238756) (lf 270361) (lf 270361)) (node (lf 68723570860085) (lf 9298140915524447191126) (lf 68723570860085) (lf 68723570860085)) (node (lf 761937) (lf 8117306060842591354894) (lf 761937) (lf 761937)) (lf 3162383)) (node (node (lf 774711505958748292) (lf 8855401020266358947884) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512067) (lf 1022398488803180558) (lf 13490512067) (lf 13490512067)) (node (lf 811083) (lf 8117504225823265783834) (lf 811083) (lf 811083)) (lf 3350935))) (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 8043744285419708792884) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 140752723410980) (lf 16040845455) (lf 16040845455)) (node (lf 974947) (lf 8117360117232259432486) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1035940073541779532) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 9371909871923351961676) (lf 103916265447573) (lf 103916265447573)) (node (lf 52233044189267) (lf 1044959923018727518) (lf 52233044189267) (lf 52233044189267)) (lf 14020088513050675216444)) (node (node (lf 12550627467) (lf 1144046255204073477) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 1144034160576069722) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1153043559927758862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231)) (node (node (lf 1384489) (lf 1135001672419835948) (lf 1384489) (lf 1384489)) (node (lf 663625) (lf 140752723230734) (lf 663625) (lf 663625)) (node (lf 1663147) (lf 990883183660941344) (lf 1663147) (lf 1663147)) (lf 3457357))) (node (node (node (lf 1384581) (lf 94566053412869) (lf 1384581) (lf 1384581)) (node (lf 1071953480082833550) (lf 9371981916323250487348) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080978823225868432) (lf 1022438073504071728) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 140749300023344) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 9060679764) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705766) (lf 9372081008709192351820) (lf 135252279705766) (lf 135252279705766)) (node (lf 6241869909) (lf 990868890009731084) (lf 6241869909) (lf 6241869909)) (lf 14093884496544365527102)) (node (node (lf 120958896783500) (lf 7895990184446622285868) (lf 120958896783500) (lf 120958896783500)) (node (lf 17181409456) (lf 139646433427556) (lf 17181409456) (lf 17181409456)) (node (lf 1908841) (lf 8560136008302017871892) (lf 1908841) (lf 1908841)) (lf 3227943)) (node (node (lf 12416524453) (lf 918829989548884014) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1022401787874983958) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 990895278289027104) (lf 16980484301) (lf 16980484301)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 1135002771931299886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 124805575901216) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 1044949469739221024) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 963869282075574277) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 1144016568389894202) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726246480931749908) (lf 1022439173821022268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 1153030368875036732) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237139) (lf 1080983766262743130) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 126451891093588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 675618011578810382) (lf 14967070935) (lf 14967070935)) (lf 3178761)) (node (node (lf 12013887651) (lf 8043699245025388494892) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 1022413881831981068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110232232) (lf 1153024868766679062) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3277113))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 8043699249423435006004) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415695) (lf 17181728800) (lf 14027415695) (lf 14027415695)) (node (lf 141303419314353) (lf 1153022670682914852) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1215997189231337478) (lf 963872583764852794) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 29140480991253) (lf 1135009369001230394) (lf 29140480991253) (lf 29140480991253)) (node (lf 712789) (lf 1022438074980466758) (lf 712789) (lf 712789)) (node (lf 1024123) (lf 1153049061109858372) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 1080990363466727526) (lf 12416393365) (lf 12416393365)) (node (lf 1423205656064114740) (lf 1144031961552814166) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1859683) (lf 8117360104038119899150) (lf 1859683) (lf 1859683)) (lf 3293455)) (node (node (lf 1368103) (lf 981879284820557868) (lf 1368103) (lf 1368103)) (node (lf 14430036163) (lf 1022407284896333838) (lf 14430036163) (lf 14430036163)) (node (lf 1958125) (lf 747687700647411744) (lf 1958125) (lf 1958125)) (lf 3195205))) (node (node (node (lf 335889) (lf 783720902088310828) (lf 335889) (lf 335889)) (node (lf 61027123585063) (lf 9298122882434240004148) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071978770662473870) (lf 1022420480646676518) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 811059) (lf 1153024869840420902) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 112158239719431) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 9298140910026889052236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 50033349713947) (lf 7674485122781442850828) (lf 50033349713947) (lf 50033349713947)) (lf 141304224653501)) (node (node (lf 14698373275) (lf 138546787581957) (lf 14698373275) (lf 14698373275)) (node (lf 12685058221) (lf 1080983765390327898) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616103) (lf 846758097832902676) (lf 61029942616103) (lf 61029942616103)) (lf 3244321)) (node (node (lf 7046766631) (lf 810743596075876398) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1022408384810631188) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 990888681219162144) (lf 8389533805) (lf 8389533805)) (lf 3473749))) (node (node (node (lf 1646737) (lf 1144008872278605868) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 1135006070466347060) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 846777891659677752) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8560181059691454447664) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 139646433132549) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135251876954262) (lf 1080981565829988436) (lf 135251876954262) (lf 135251876954262)) (node (lf 68725718605909) (lf 6936714439023520940044) (lf 68725718605909) (lf 68725718605909)) (lf 1153061709118619870)) (node (node (lf 14966546583) (lf 810742496564248620) (lf 14966546583) (lf 14966546583)) (node (lf 5570601027) (lf 9372026979807314968678) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498665) (lf 1153042460818767892) (lf 57731273498665) (lf 57731273498665)) (lf 3440941)) (node (node (lf 15637881001) (lf 981880382318870574) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 846759199962005526) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 120952453578784) (lf 7584211047) (lf 7584211047)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p27039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c4521898714fe29b41f682050a0215047e78849104a205c2de86091e1a279a36fcfd115021b7c36e851714c93d6e7cc8a3706ce279c09187d7818e063236fcfd1150218047cc8a370d82171c2df86df0de21bdc7e4869d0d4e0d9c5398a5d13ce074c091827306e20bf236fcfd115023e6451b86c10bb6213c42888410dbe290c2fd85f71ede261c19c8a7e8dbf215c41288171fa22a0430086dd14ca3e6451b86c10bb60fb47ad8a7f0bf229b44c38541040a16f236ecfd115021f5c2fc89870be229e43008a6d0bee290c36f86dd1fa6176c2e285c314a20e643498fd908c63f6c428884f1f96144c28c84ed090a29727e5cf99146e1b0437886f71f920d9c5398fcb13cd3f6e2a087fd0fa6156c116841c9fb329b45218a51073222bc74c83ab07c6118c75047d79fa229fc3eb89870bea1c327ebc3c50ae122c642787a5115b1b04379865b063d1f5e7e88a811f3228dc10283391fa63f3c42488250fae200c2ed88b1115a29443478fd70b6616bc300860514f217cc5218a6d073210542aa855b0836035c1ec81e50b2a203c3fa8727099601a27ebc84110a21e947e88a811f3228dc36085c50b863f5c52e8fd90cb60c940a18f6a9fb312144278fd115021bc428981230d6a12da7ebc84110a2213c7e88a810d4e14643784fd39fa22a047cc8a370d82176c7eb848514ba29443538fd914fe142452185fb0be6261c53c83390c023dbc4208851109e1bc42898fd29fb317dc2818a429faf170c27a85c502a213c2190c6c50b8a170c27684f309ea050c7e783211fab3c6c4204fd38b8a170c27a815109dd3f4629585c30b7e16727e7c6c50bb63e743694fcd88fe14542704fcb8d4e3e92196c34906593f2635286050de13f1e2e8867b09e13dce7cd8f729f8b17c438586e49f8717f43028fc184f2074c5394fbf88d6116a7c2c3f3086120561f280868fd71fac40a8f849f7b152430585d88eb320f43ac4fbb8ec215b62b680689f731d7c3cec8330f391f9e3f387a18fea1e827dbc56f0b413eae3008faa9f6b18043784fb38c22192a7d8c8170b793df630686fa90871ab437d42b98d9a19fc15c82bb1efa13ca38cc71910853d5e36183ed0bd63d5a38ec71d10821b52196c6cd042e0cb27d7c0c708b93eae3618f9b1f563dca7d6c5fb016a092a7d5c7e90de21c7432888410da53ea642887e89ee71b0c27284e30b663dca7d3c6c10ded3e9652e8fa3878a3b5a7d0c4f714a13c063668f009f3f18343804f9d8d1e29427cdc6bf109e214c38e871910821fac7cd4f3580d23cd41844f9b89ca138c2d586530da53db63668f6c9f33053c7cbc3491dfd3e56180827b06e53bfe3668efe9f1717b47c586f09f271ad409182fe89771fa438e881d0c5112d625d867309693e4630785d887f70ffc1fd80309f1f1b0435286050de515ae2a1856a9f1b152430a83c50d6215d27c5cf4f0db13e262a4854d03a93e1e76f86f09f0b138432e85bc9f071c7440985bc9f0316f4420885110251fc614b83768e371c6c3f84f7f908a1faa7bec40100610fe61fc83f500613dee3788f799e2a1faa7bbc5790acd3dd640588549ee719643784f718a9615340184f6f8bee29fc7b1cf6314d93db61a4832c9ed7121428f84f29ed321247b3c8250fad3d9642b86f09ec71a3436a4f618c4e3d7e4218845103d3d2676c881c8f0b178c7a486270f0a3d76428881c9eb70fb43608f569eb311f427e84e09eaf214c38c87eb109e1c7442085010da6194c2704f558c023d4e36086f29ea31ad409182f89e9f3cec4274f4d8cfe12f20e6c6a5039a29ca405c83b10153d2e10382609e93080c13e82609dbb3b742de4f4788c218a27a2c349146d3d0e2de87ef104a205a7a0c29d048d1bc636086f09e7f1fa442887d29e7b1fa479dc85110811e2641287889e7303d40884f37860e01a479ac79f0adb206c392426b80a615b413581d485d301040f6819703710b7e16f866d05d13cce41f875c9e63034c0c84f2f855a0ca2796c2ab05f13b5e3598ed69e5700fc09f80869e53065c0db4e0d80a6083410781d49c0b381470b83cb1c1938161e783d51c093c9e0ce821e9e4b112c79183c708820e0c2184f2387ba0f7c2184dbf83b607846df4f2183ce0c0a6afc16102ca357a6edc3711bb53c7e1f3863d0b451dae41f876a8f8f20f43e34f1d87ce021a0aec61d08bd056e0ad815d00613c6e42887a49e330ad418681c905ed3c5e08d818c9e2b1c64429448d891a13ca789c3bf00613c463668f0f84220d1c1964f0d818e09d2785c5f906b6092a784c6c106ce182410386f71dd60c8a772c5410d2a17a47724f078d96142c7834f058a1a05443638f049e0f0544782c52307fa13ba781cb1d09922dea780c32b065a19b42e386ea9dff0acc1954efd86e6068413d822e9df709ec1184ef98d9a0acc0a7832a9dc31b2c0a88ee09def048c0c44ef5818e062a3fbced90fed3bce36584850a3a0ff42764ef18d96121428e83fd09e53bbe34885ed06761b52776c6c10dea1bdc32885a70da93bae42987a7908a1e9a774c51d0a1a13b2773c2a9063d3b960d4855a9dc71b043f487eb0e3a1c6442088530da6169c3784ee187fa12142794edf8b7a214c76ec84510293b6e361847d09fe138276cc851109d1236245848d00613b5e2a4861703a615d22cec6af0e05166e2cd80850b39) (q (ReplayFast.packedGroup 6 0x1afc36c46f98d821be2272c6c309c9138636184e089c71b0c27144e78d86139a2abc5410aad15662a085588ab715042ad4f158d923c527f0c5f31fc10c8636683209f3f1b247cf4fc58d8e3f127bec6c91ef9210e364884284d707bc1354f39807e3ce2797c6cd1e5d3ca60f68f289e3f07fc78f41d580a607521e3c055078d1bfe36486fe8dfb1b2437e47018d921c0237dc6c90df51c0e36487028b3b1b242ce41b7808206da277c6cb09dd0cc6366833089e71b2c27944ed8d9613b2278c6cb09e11b9e36386e6871b152c1c645758a9215d205bc03d016d044601f81108ae715242b945718a9215c20dac041036906f602081bc837301040dc41bb808206ea1d2c04307490ea602183a8874f010c1d343ab80860eaa194c6cd06510cae366832a865f1b341974eef8d7e3bba375c6c70dd51ba636386e88dcb1b1c37246e38d8e1b8a011c04100453dbe2fa8f6e9f8f1b2c7e34f8980a63e227fbc22b044e3412387c70f0031122603481050e861c821c4c3c70a960e243404487890e12240184ff59bf614ec7534ff38ba6174404f8f709fe305ec0ba8095016d3fbe30285669fdb17a40d4822e9fd7015425a4fe98d4a1a9c5a14fe79da2393c2a98eba944718243028a229fcb38242a98dca9fc70ffc062809e804701bc01181b89fc3183c235864a8e3b1afc38e4fdf9db21ff27eec68d1fb7081c7ebc3671fad3f6614e824e9faf1824458c6bf11613f4e0988f369fa31a342f285410d7e1ff43c988410ab60b3c24e86da9f9f1a342f286d58d7e1b527e5c29d042209227e1c7970f0320943c046d78d7e1b5a773c2071dcd3cee23f851b09c522c636a8f3b11611e9628d86f08e3b1c743d24fc1807e0104156834d05cd3dde1648803900620943cb4f6f807a0104148820d04913dae400883b0efd3d760d48c489eb70764634482b80d220ac0544f3f8732392a799c1031e6d3c5630686fc9e1f3cfc20a4f0d8c220a5c3234ee9904a200a76dc4fb0a2e3e2a391c8330e4601a275ec8011076211a6dac13d010d1d3641e874c90532114414866295bf126c377c6ef00d11db63b687508e8720fc3a149399316213e19b899a90571c9439048178f221fd439f481381da045a406c80d09ee13e4568480d95be140c587472d9e661cb23f5c05100a60bfa3f4c6950f5b20ec41586628e6f20f439b476d90661d7a392c83f0e591bde19c833710c11bce28b8b308ddf1c94083881b0e8d0a7e14f80868dbf20cc3b646dd926e24e404345db85460a8404345c38c2209d2275cedb0d1e16ac3694321829e3c3a18ec7ad0f721fca0e6c1cd1f3228da0e6c6ef063a29940e68a7f0b8a170c2428ee8863b073453f85f9130e08142fb8a430be229e436285db07da0c84289831d14ba149c540860109f23f2c78a87ea891716f43128f5d10250c762ed86c5039a29fc2f88a7914da15042fc8987040a17dc52183ed063a2a042958321839a29fc2fb8a4307da17e44c3820514da15042f88a790d8a1b742ed85c30b7e0c842bc8a730916297418e8a810d561bea245c1cd14fe17c453c8a6d064215e453985770b8216fc3588fd68643073453f85f714860fb42fc8987040a29b42a085f114f21b1436e85db0b8a170c2df832114ba210c54086010b7a204c428881d0c4a189c230827d1f5e279a190c1cd14fe17dc52183ed0bf2261c1028a6d0a8217c453c86c50bb60c747b58a80863b180428d86a71f0d0c663dc87ac839b073418c831b8a562a0218cc1cd0a261b7c4c385fb148617d453c860106320c6c37843198dbe261c2fa8a790c02073428985fb14861b1418c86f70637213c42888410a0e3f3a18cc6a514e6171c2df831c839b1b7c4c385fb14861b142e385bf1ed62a047e08fcf109221044128851101a213c18c81cd14ca0c6c32d86a51eee29cc190831d86ce279c0e9828f04e50c6e2fa8a790c0229b42a086c50b8e16fc379836713ce0a3c7b78272839b17d453c86011f96146c52e81cd1eb61bca18cc6df130e17d453c8f6b150217ec5218fc11f9e2104428884f0fd2211c41d882b1092209440b860114da1a342a086c50dba176c23c831914ca0fb42de84e709c20c7418d851b1e190c6623c8a6d0a82290c36288af090a122c52e8a5107521a9c1cc86f30cc63af418c84eb1b693f062848a509eef1b7436f89871ed62a041998fc11eee3c3652e8f0d039b1a94539869d0b8216fc1e28fc3039a15d27e1c5f50b8a17042df83c508b215c41f385a49e1b1b7c4c385f514f23dac54086010d8a3c343794fc186ce279c7d2c28f06ed3dde36f89870bea29e47b58a810c021b142e385bf0d4e3c34379836713ce031c14782749e1b1b7c4c38a6d0d1a15042fd8a430d8a213c42a8851107621044158fcf0cc611e47864f6b8dba170c2df87009ec720944064f0d8b8a170c27a850109da299236fc6c50bb60ce436f885110823d8a36fc6df14ca05442e285c31ed61bbe52e84bf14a11b7e36f8fd115011b7e10286c50b8e1b7c1b389e70dde031c7e146ef9026213c40485c70b7e3c3452185f314da29e42a080c71f9609e43778f6f837e074c7bb8a729e1b176c2e385bf07da16f42a180c71f811b7e10283390f4a1b1418f865b109e3e3c45886f514e6182428d8fa513cd1b762ed85c70b7e3f4454086c11f3228dc36e8a650dbe29e42f986390bea) (ReplayFast.packedGroup 6 0x43b62e285d7048d43ae2fc842b8d321baa17ec4210856176217ac2fd0cea0bd2874c4a7022d437e1f98436a183037c860477181da041a0cdc0ed21bd019e0cd81b880cb0194030806703561dc43a48733212b041400780a2802301940308011002a4252873c7710e65439639780a2a12b028c84a8106a1c703bc08350e18e72029a86fc81321bb1d3c86dc743020d43660d790d783861dcc3b4475981161d6239cc7250e714276082909d022d435615b80308eb302ec39c872501491cae04680a3029305243ac872a915b3b6478d88aca1a719f433882faa1a31b1486788110f52215c45650cf8cae197c866cf5321973bac18f50a987fa148c2794f13890e42a425981211e2543260fa81b89ec33d8436950c783ee06da827c4fb0a2e413a862c68f0a0a1b5a861c129216603cc39d8751022d20560218814802f15b403487530fa2045c00b83aea183024c05b50bf8a0a13ec58450bd90021af285dc6930d2a1a1c52850b98d861b045b250b78cb60c7a85ac0cf019a3772859c0910175349606d80d11a4942c63a881149ad300dc01d80391ad142be1eb8ccc8b2f1c843df8596a15b17b434786d4a157377c29d8e82a153121c25b50a7840e099241cc3dd107142960c981aaa14708ec0db50a197e60b1c62a46f38de62cfa3fbcfa70fee14f284fc5ed0db142763a1874ea137182437c509983ca15b284bc6850dad3ec63478fb0a0a3179c82850958e621d1a849c3ed08351f962b687e4a1231a7c37a47e58fca134a847d08d15fe13245a3508d898a12fc592508b8d4e1bd2844c1d305fd421e32c85b309c1421642c884b1f4e1bd42d386510da5420e2fc86e4a1030acc340507f8bf20d6c372507d85660ca283dc6150d620f142b8507983521a542ab50778dea16d432d8326a0eb0cdc41250738c123e9a838c6990dc941be34c83570dc941b615a81d4a0d708341255069841a09d2833c20d0bb1419606980a8a0c71abc81e49e5866e2792830c47d09c541461cc855a869b0d34828505f9ef21392380c6190e0141761fd85d8a0b71b4c7a786f48b6f16dc27050538d2217b48295059812600c282bc5ed0da541567718f72a0a70cec36d5051855a0caa827cf9b0de941362bb8572a097085c80f5049816a17ec823c20d051e092a822c7af0e8a0412821c6850d1e2c92820cfbb032140fe1aa8374a07b186437e503b8d0a3d6281cc5d7049540de2d786f0a06b1864381503380f611da7fec34f1ff940c63a1871ea05f1a3c7ac8f3d0ffd40b61fb901aa0570564814c3f70a1613c2813c69f0d0a4062812c5e50d1a1b4a811c50f0dd54086108901ea02f11f480b501f868a3cba80ec3870749406e2fd80b5086d406677184e10b5616cc3698f4f0de1405e34784ff09d63b8c27088530b661bc280ac71b09c5404e1ae86e8a0233d3c36a500f8aea15c40f985a4a01b3dfc270500b87361edc03450098f9a20d2803ce19094e364a802c82910a5400e18082e08ecf1c6c3b3500183fe167a7ffc6870af61af27fec211065d3fee10b83289fdf3f2c2724e2d9c5a1aec6f74fd98e421e441454fcd8af620fe2f3883e9f973cf436d4fb18bda1b6a275cf7f0e3213aa388c7110e710a5614a8293010d202627c83ed10113e2e27c8eda9eb3141c79dc5eb0da53b9e2f585011dce3cf43694f258a1e17dc3744ee788fe140476dc3ed09c11bfe35685270dfd21460fa81bc85370a6c14c8086908b1c843c8828c907f0e642aa483d8bca1b6a41dc207064d168e0fe85a290730e0c1e348338e3613823ffc3ed0ffd20ae01a882a90631afc7c5482f8d7e3b6a275c6bf09d51e1613e8784891b1b2c246482d80aa3c92413c5431fdd20963628ee69027012440948238bea3f6240dc5f51f9520663608f3a90131b0c7e647ff8d863d622b4c5430ad10c8e36283228aab15042aa4105806e04120d6c039035906be01c81ae835700e40d5439d80760e721cdc03b07350e7e01d839e814f00d405340a3806a028a052c035014902a601a80a8822f012408b41198092046208ac0490229042601b8108817b011c05e40bb808e02ea05fc047017d070e02581c28383012c0e041c78096071a085c03702150e8601d83a0838b012c0e24107806e041a1d8c04d07610ece02683b2875f01341d743b5809a0ed237ac6c10de9159e2a185668ff721143ff472990a21ca21c0c85107011c9e42887268f9b2144404471590361c523e0c81b0f811dbe40d876e8e63206c398478f90361e3a39ec81b0e791f2e40d87cc8e2720cc389477790661dda3a8c8330ea11d1641987448f7320cc3e547998f721e623c1c7b90f051f663fd87d8902320947d84195904a0652407c8251045200641d88388f2b20ec3ca47dd90761f723e2c83b10011ede3db87c48feb1edc40847d18f6e1f423dfc7f5101d1ed63fa87b48f671fd43d947918fea1e423bcc7f50ef11dc63fa87708e2320fc38847bb907e1efa387c83d0e1d1dce41e87728cc720c43314767905e198a3b2c82d0cc51ca641386628b7b20642de43818f760e020cac76703291c9e3b2819480d31ca403447218e4e01a238fc72100d11c5e38f806880331c5c00c47158e2a0062389c71300311c4638880189ff30e642f386930836028412681a10ab50c7e362831e864f1b1419343258d8a0c92369c6bf0da51b6e35f86da8db3))) (q (ReplayFast.packedGroup 6 0x300406e8c210096076c099848886870d940b980ab00462f6c60880ef0bf219a4375850f0a960ea46178c2b0dca19f411086cf0e160d0c7ad87af0f6229ac3a2878f05ce041411d8c0100c601746118c21185a09541424341804617e433483650dd6174c11086cf0e661ecc1a091ab049a092c86482bd092946ae0b38c108683008c1b286cf18561ccc3d9822106820c5c6164b69824e12ee0768114892b0d0c61544139eb615248d58b6916aa2b9c5b784950bfe0fb4273840d082612ea7adc5491eb646ac1cc8af1208b15e45764f5b8b0615ec57583991639008e2fc866906ca1b947ad802294d71524534ca6914da16045354f5b8cfa1524338854d06e20a3c14c914e98bf472c65c83d119992fde8e68f5b18a92f9e16390a495bf18fc2cd40238bf219a41b286eb0a1e152c1d485d323ba1b942a482210d9e092c1238167015605b460080230e16166a011c02317ce46dc09b8adf19122fcc0fb8bf695bf470456f8be317d22f7c5f0917107aa012c06c82bd0e461ebc1a14adfa3822fdc03781f71ee231b46418c5b01d62b7a5fbc54d03720af462f904501de03b45fb4c5f80a23dc407590449803174c8ee867b0cfa19a402982e91ee20b8c17680fe97cf47046518c71190230545f38c9103d203648b8812f01de0f5415e81050e8e15b4025804918be0bb46004023a38219f42a68669060204d417181b900460ba404281d71ee203ac8e88ca318e22f9c6488c5f15bf03641ea804b15bd47563a38106a3a304d48e091df23c20b0c8e88be100960f6c06c88450c3e43fc8ea51e186861ebc3ce86bb0611477e09a91c118f632e45f98c6901b20b0c082804b07a640c28eec041007a0932822d0450685475e2e9867d0a9a19a4125824722da475a8edc56d0d761e7c18451d9811a028a864c54d2191475e17181b8a3ab47042a4859b0272474402591d517da2fcc5f083d901ba188c42251d58a92166c1618ca319221aec24d91aaa1e715245a390f3167946968d28a72a3a7474c5f382c117b9474e16182c51891474662f82c317bd473e29d8c96a39b07940ef8c40a3970f641ea8cb2a38b471438f51c981a6036c5d651c78e461c7c39790958e8642528e2c7430215470e21683a896772cf42c08b3aa323464458051c1806e00ec5f44489806e12228dfc5c90ba211628dec2d922e146ee29d8ccca373012c0238bc0850f188c14351b7a36e31ec0ed8c68a36f07a40ef8c58a36b332c61c85311865332e29d8533199546ce29d8beca3631d4c08b51af8c8240028bfd17f0eb946b640887a9064946ae2a48b2523532c5c2bc8b1ea34f2b3c565857b159146962bc8a78a3471cdc05e51a1a2121d6a8b8c54d22e1467e35d8c86a33b3c6c3c9519b990a320c2068ba0a333154c61751978252045a8cac04d009230128c9c0d9108946462a48afd0af62bea8c7c6710cf612e422084b6a2f346348bc8c34a31b14ec29c8cc6a31715348c4c1f90371461e24d8cbaa30b126c61751838a2a11fc27151818a960e9a3dfc7bf0e410a1e12b8286a2ff1c94051517d999e14ec61f517b884a0f8c1d251798a6e30ca8b6c03f22d945de338867d05f145d603487b7074145ce1f180e5084e11da87fc0e521fd45c60fb81b89983309c60f82c517b5302e66084a7181545be0f781d4a2db03dc04a8f709efb1c147be516b8c3214ac2ce51698c021a7c7a94aa18a322a827dbc3e11f6d1f9e18387e709a5459e2df85c704e93ede0f98fb69aaf0e0c1d34d4b9a6a01346a5853b0a66353c2208d569e7304ec79c41b5832e06d28b2c5fb049944a63439128a2c70dd43218372a2830144027818e8573057c15c815f22820cc215cc67f057145062eb821b043a123288ec399228120d688e8834a2c30fdc276515f83ee06f28aec02b0371456e353847f0c9d404680886f08c9f13ec80c464d8c9e16fc32651599e7a139a3e6c7cd10810ae627984030571455e1e286b109651e9635387a4a2ab057c1955153871e1552840c6cd210145461a982e0a29f075417b514d8a52048c25a514b81aa0a1405187250f19124e7a985b5063d0b2e3ca87ad09260b2a8a4c6bd100220828a3c41508c219128a2c8110ec9450e77487eea283155420a913f8fb2201289ec1f9037944ee1f283aaa2731c6c42586d8a26f0aac34051358c0217842318624a267081418f513184f6189a897c6b30d01400e42b88551dd220042ab86bd0342400a896d11f10ad44ae3fd881ea17b42f442a48378b06155c41b86bca253160c2aa48378ff620da893c5370c494496158810d05c5448e127824b0362084c01851218af2155288fc80f0c4d447676c86f0a2371a4419b86d4a2333d243784ed58aca3b5288bc5050d1e1b4a88ad115135213ec4d8511589ee14144e0511384ba0702888c0cd0321419e1f9861d20cd443e30b82728877442438b443388761714219510d820a0c0c885c7a10e9143d61e5837d020e43d41cd51098e9a0452883c2d9022144163e88756a2070404162849b05ca292a143c7210f220a1a880c0e708ed43fe2148476a1fb045400a81c0a1c3024487090b2a05b142c81650fb8b7e173421b50f9a1f2132426289a6a1f326bc87bc4bf1371419e2fd9066a1eb1edc3a550f38af22d02395c0ef0e553d862ef8f60a1e30f3c3914f4d8d6a048c7a68f92a1df1acc30b81d30ae5) (q (ReplayFast.packedGroup 6 0x4132946c49f2126040405081728c430e64349854107da13f42f08ee91ece204441f862108294a2e89f9092a5133ca416f509389fa424a943c2b51f254a162dd8324a507074c17b51a38bee468a895d12b0c490c7618e9276a09b1aa43d642618f12203c1308627037e4132940c0f702210b2e34482caa4ef13f493b4f4389fa0fb47a1527f8b8a175c126527d808200f4122461b8c361672203c4070c5149ee07180b69e873d0c93b5279836209325b8cb8716e215ec5be442f8b062e02211c423085e176293bc47d24ed3fe67748f671ff120de2ee8836a4ef0fb4273527583e207522e6c5cd09e549ce2bc8b84a21f074c88750898d664222938c58116d949be23e84e687170e2c24741cf839e09c2195c14f065549b62f18230886f10cc21b804307f120a6361847d105149ae34f86a716013ebe30e8faea01b1e9423f851b201a214a724ce49045a343a797cee9101e155c1138626842f085c7975269816a05da933c5e50d1a155a932c3f7016a17ec21c42ad855a3ff2931c5f50422091a930d0bd22d1497e343868d165546b636291aca4bb18042ee91690b0644b292dc2031fd909ce308820d052217d413982e9048d496610685f50bb13fbe1f685011fdd495e301860916511bf637486e70b7e199437e52558bce17745665253864e19842735149a292189a928c33b040609f47778fed249f1e0c426524da2363f5483a513385520cd489944898b0612223f3c1390fcd001602480049e2714a47894017879a005a269c13309a547e61e591f8a1bb04ac86e51e383be478a168c13f05a1475e2e091d698031704600510d826244321c4c055071146c609c91b08eb3032c3ac47e39f121f8a90dc69f24352a8628b8aa0a1c3032c870524b826a4442867c5af219d1e16301878484ef0c2c13b51eb826247aa8f4c0d523d147c61ea91f0a1d304b487440a781a2029a5f3c1d917cd48b6097810689d713fc2754fff8d423ffa1c0c545070106562a381948e4f151c39351a386c648b222ac3fd08a942960ec90a4a25317748945107827e441a851c1f5214542d606890b49a4b0374692504986b24122413c6a5104d204e09388128f17033c14591a30f15352e0238d4a9aaf0f746ab4f2980823ca2917c61d018e09e2158c2b1245d41c61b286e886c30d84838431d863a0c92924c35d1f89491e30687090d5e1bf2922c6b30ae9490e1f3864103fa1692920c3d701ba1c5a8d8c6bb060d005e02684a7000b005c0028003236148fe024812d0e4548f60ef8553035b064c0d6523b8a5212d291cc61d08b548de2fa86488e5b173c2eb845e80cb1cb47984011802201923acc4110eb1061e2218186a46b16fc2e78246a42703949095233884e480a78ec1fd1e3948c607381fd0c820a92917c2af00610e0e1c1917a9e2b183c1f985f30bb11ab63568f14a45b143c215522b82ae054c7b851519ebe18a213bc2ab22a1045639b874d0176003c08a427184ee173c13852298a8617fc7c152278dce1ba434c81cc90b7216c7d3522590923ba42ad522385663fea890c5dd224148861858f2ca43f19b417c521d8bbe446a90dc685202148663058570897703b425d4771824e1dc290bc7091e2948563929200a427109c05b50dd860a437408a52118116032c052520f806a036c8fdc12923f5093e20280a4848b09142e3824ea41b1f1c1d7520b822e482688283b2a25f1acc2d050db8ea61f2c1d747e38056075415b912e89a7134c86d87e2a40f0df41d7520582da092a8d0d1a103211d763ae8104a4070e0c1ee83a4a403023405245278d5a149c81a50dd8f421d5225dc12721ba12ea8ffc0cb0eb147f604580cb01753ee60c88fb9060d1d763a1875d0321442e0669040a1e30134878401b8036008404350958e4a4252085d10b021547ee0249040870b0e141d251f9809a0df480542db83fe1682168c11105a20b6c34051f78c2a15ca04cc4270755025e04b80990bb147d61f283a6836b07b40da51f38ebe0642377c0370ddd47c61be85650761029e045840d014d47be21f84490bb147b61e5837d075e0e6c3dd87c8a1d70d84875480da3da20342828507158d47b627d880c88ab148c276426d889a11542ec426784ce09b42ec442181ca108404c80b6a3d703bc1628104a3d308a405351e7805e0f040ea51e58e421e8418151e380960f3c2b2872123c31de40e151df83b2064c0d7419b824e066a002c7cb0ada00141d74f1d81ce3c728e9c03b07a615b28e8c091017947362538c0ca39714ec5d64cad8a7632b28e0c53319ad46ae04d8f70a187033486150f38a7630627adc05100a6434a3d8c53b190912568e98c4519020b1c5f14413819a2f3a1a1c62318650d060998bda804717e433483650dca1bac338867b0ba615242a582210a1e0ea40118341185e0d0c0b1816d182209341258b9915be432404683d1187a0b640518c33184e032c3219101177a0f7c2238c31187212cc35d84a321e50d0e011836518560d042fc86690dd6143428786e517b6104c1a182bd058e0b0c60f9171184d104e2a583a9185e13d42e985490442050c0b3824b173209ec56f8c3d07a230cc3218f5b0826461458a84898b022c4a1e8c40d01ae02a21a1c02317b617e433483650dd6143c2a583a9185e1b942e98549182205cc07780ab068630f42cd863d15be30cc1238c2307a2) (ReplayFast.packedGroup 6 0x459e0639166a72f0c2c14b9396a74b184414b86488f9b177c2b387cd0da540f6332903ca7471a645ba84c916314e861858f50a73f355c22d50bd8d3e42f440c539d84f64e6e1859396a3532c54592857b1639122624491a8a7332c9c595858316314e5e1aa83728f7f16042bc8b748b2b1efc2ca539586ba408a9c9c7ff22864142139c35904e542167ec81e703d21af27c5c4f91eae421437a871b0cb23e2a9c8c3fd26d9404e2869012a71f1464551c6a71f692a5e38393748393072455184bf152d4e3608d830f05f14e2e2bb90789ef7145c80b4f4d8a2e3dea463c517118b3e9c27588528393048c29488c5118e07247a68f93077e0adc15a938c8393048c35a8529118a231c9c581f103923d4433f82b7097a0efc9c6c031031f03140a6818ea7174e24091852903aa0ad425a86b502460be446388c50a520ee40c680c1061e021a9c4c0c70a524e1e091818ca1fb031c22d47518ea21ddc87e53859c1e126c6b24109826603bc084538387e611ac21847678d86202423f8766a663414c19d81a92662211a94ad2950c494b6638d92d8a70315dc9bfd26722a73af48124efb8bd20fcc23590df0c1e454c0508efaa6fb0fb440843a387ea0e8a975c67d25d546c60f591b0a2b7145c8ad50518d2641422b5c6a50ad5435634790d4a58717cc961483f8d2620fa92fc69324bd41e62f49078a6df17c49b7443b809610ea881c3012205400e3439002a6f701f423b5343851e4d0a89fc3ed09f21062838c419227e4d127bbc5e920f206a47bb4fa586b23e92355c5f920e1184e3558612a6f317dc837537788d611629bac35d1e4916a62d4911aa6e70cd44ed4f9f8e123e7a992c50f26494dc62fb842aa6df1c2c837536d818e05729b5c50315ed4da62ff8624a6cf02d412246ff8e0e1bfa84ec0ed21394d96103831ea6c7131457c5361898a2c0a9afc0c101d14d762308648a6b7031c0c24ef58a523bd29acc4630bc218a29abc6010c494d560699040a6a70fcc21c499f89f6141c4cf53518a0a25fa8a9c649086215dc8a9505d8c1e417282dc51709f6416a9a7c5410bce4d363628609040e20429a5c6990dcd455e294915689bf197426f93498d8a08142f188109e5f1a1c7975347a18249ec1ff845ca68b1a1c2f3855686c317e41b05343841a091a834c0c7051e1874834503187b61c8a4f4c35513d1042681881089f17145c7c553418c1e17cc235864506de192211ec5f10e163c3211ac235047a17621dec5990d62182c1de8570a67f052c0908188a67b02b40a68176a677175413a52b190923d84774827b2562499a248c6890a82124299cc31f1faa1b6a99bc7090dfd4cd6088808103713cbe2c18f2ea667083c8c453318f2a0b22997c50b24d14cb62ef86d2a65707ec79550238bee408a03dc07b05490e8e23983a308613d0e2f78f42a653010c01e84388dfb1c1c37e5303a60645a2993c50d264b0d74986532386aa0b8a2dbc84710821eb47d485b6a6430544854531f819e21127e6c6891f993de609186b50cd612da40cc69f1f691e9640c8f790f494b4e36186f110aa4b4c429531d8a92166c66d4f6b9ed63fb2950c6b325414c6e79c8188a6330c041bc4803835241e440182cea62f355c218519d855208140d48325233a0b3a7d9c2971f6543361b38609040e4332215c36308554c563d687ed09c1124624887aca627031c30e8faf0bae09d2988c52903114c3e29484b6a61b17c438586e8a6173ca417a53099e361ff2983c2ab06160bda982c6af0e0e40f281fc30b207d4c0e42987a722654c061ac92ff853a0dda97ec1510faf148c77a476d8a261f5a08cc76d02314bee2858ef2a5f3173c12551618a164582277c15109dd4bde14e83728ad718142b5432b86920caa7ebc339040a17b47eb52f586024bce1ac8f97851e0dca0acc1591f2d4bc679c81729f2b3e5431352658a164992856c3392159443e106828f221d4bbe2ee8810a5db07bc15252eb8cd24ba679482e0a5cf1ad424281230a3e12da86ac5091e753b7e1038ede88070ad486a44018bae100420191dd00614b9628690ea89df0ff429184eea5c713b40b484f2a5c3056477852df808200fc17352dd8a1a3bca96dc52120694b664258f3a9ef73dec3ff5147818e09c27bec5e707320fb430685f11efa144c3ff87ef1dd23d9c8a3883ea5af44ec1d583e30c89451e2bb9146a5ab1c6c3ff52d38f5a3dfc2db52d18c1e11ac32444938d82124a967c3511df14b3628d9016a59718247a950cf9e720be2804c5131f91124e2dc86630f5a0c6442a84928b7316e486748278af63ffc8048826a59313fc36952598c224962963c5f3008600f496152c58a4a1672148c35f0521437e2f9846b21bd4b0e23592c187e610d2148c291041a3eb295fc46b07e6406a95ec3e307554aee0508244a57314ac81a52b786a2488a95ad27f08714ace13d92b183420912309c6130ae14abe7ff8aeea55b065c12452ab9ece1052954c57b15dd4a9e0508176869b053c1a652a58a1213fc57052a38ba21a02950c6150ae1413623d904ca0c313fc830526f89fe49ba94fc3d90e453db60af8f6ca51b0e649464491892244a294ec05300aa15d294dc5eb07da106294cc83908b14a5e0cb81d48acf17fc2c086a10acd4a562d98418a52703bc0825291806e00ec24f528f8b021a8435e504d8a86)))) (q (q (ReplayFast.packedGroup 6 0xb7c1808ffe8c7f0c8c34182170d32416c5978f5910923d9c2f2866b0c7e44fc9908b108c7f0c8c10b869920b62cbc7db86831eb221247748291268a4a543c3863f1d4a0d547378e730c7a39c2752c0a103420ccc1168245136518fe34c9295042e416c5978fb705220c8c3418f5910923ba49a28eaf06de18fc321829d1d4a08b44d94eaf85223edc1918683042e1a6482d8b2f1eb221247749345252a4b14921829d06aa26cc1168eaea58b0c8c10b869920b62cbc7db86831eb221247748291268a4a541aa80a103423a9c116882313651e1e05082911f6e0c8c34182170d32416c5978f5910923ba49a281a104f61e1a94ac323042e1a6482d8b2f0bca3edc148868316523d64283846310923ba47b3880f268a18b494a81a104f602843c3c2290f0e26ca944c199043d496621881710869136e26d883ea24f211c86a5067898a2d2a7dbc323052215ec10b8fb7202f13245914fb78aee085c14884c9098a41ec5824afd8b06180c13e8f608ccf13fc81242178522132410b453d8a7a0c0a26dcebd21a9085e10b866d0a2e14649d693a115f1115627a902487370d9c92e421785220e6c19185e50dda1a6410b861f0c021c3490d8333202d085e82d839b064619ac57e8fcf204a085c7db82910d3e0e6c30486f110ae13d482d83230bca49642a086990d0619ac22a84db069a13ec54944db89ea0ce49a69115257e2c2c26d864e842f0e6c1918afd204a13d47e7833320b6496434c866b0cd2199c10b906708aa449c88a83391531449e2f983f3018e11ac98b92389f6f13d427d845513fd2bf614888411db21314148869f0de218247e4905b0cda4e8457e458b84660354117453d8b16078c93343ef87de14f406c80d304610fbe06e80d704610e6e33593210d32416c47c88fd24b2101414883230d062c3c7db9399164e20642ee8601217a215c42981391dd2203c7bf91290aae189431383d303c6037438f87bb073612041f7912709c13ede92c830b1f6e0d4c97b52598cda4e8482d925905221a649b05259a0b60a4434f83230d324eb4406902510823b647e486f10c12131457ecafd276227f282dc4c90521405e18583749e970efc22c46118c0218245014327a1de2842148c327272e0a443368f4b065618427a5d05b06464a247e788411db21794341866d0cd63f6c50293a1141e1a9c80b46119e962a6a148d05b052218447a5833906461794944911710823b6419983270cda19ac18593a1202e1a9c97b89b8a02f3dec80b851926422cd280bc6f5097e405a7a5c66d274212fc7a5461186660c9c14b830b06e50a469d5833320b64a2419185e5064e19ac334866715360ce44d785f5053a4ee442488411dd23d9c76c93bb140a18441489259041a2b3c1f590ed0496141c0d080a124ce4b1420c53bb8c120d9c7c78f53163e455c93553b991ea23dc82d83230d063d648128acf09f60b7458653b78bca445a9a0c16708614a269468b2d0cda12fc9d08b4ea4430c2c16f4fb78cca17cc23583f30616183c98392211aae3edc9618431268205b494452218cca488422d818308b14e8e1b38fa6a6bb028441152cd966a41ec5ac50b79f4e1bd42da90b6889b175c2268278a58b15dc9ae528da48e0c9a945c17f02e5494e23e839909fa127a82dc699165619b49d090288b2b0fb427e847d0bce0e64360854127261ffc3f787ed1dd23d9c40887dd107e106c20a8605093e07941ec80d702661652827c3992516414281dc76f0f3d40a625f8b4ca02f0d9c5074f0f8bba13dc1cc83ed0ffe118c7874f978d4e4b327a5c34d154d2c4e2a08339269221247e747cd8c023e9a3c3c35304891d76284883f1d7a1b6a2e6c57926d10c9e33292b9064d159e077812f0eb9149623e928c864f1a64386903e86470c8c1938b77162e149c25f8b3c864f0c8c335832726422d52193c32306162c5c9d1866d0a4a1a9c1934525a02e146c193cf5116790c8e2648323069a2a52191c7cd0992159c50093a30d0619ac191814322d62c6c34f860906ce3d4c429871920b62c1c814903b15910c8e2648787160e0c8c56493a30ace28043e686bf0cd619942928327207514961b38b1b258a14940a885cc864f210478d8ed9040e0c9c32f865b162616cc7a992db16352c4e4208849040e3e0c9a686031636491c58a478789920c8c56493a30ace28043e682070d0614041f686d310823e5c7d48f1b24a50c8e26493a30ace28043e6868316262c1c1918333067226ac7cb830b0f9a13242b38a0127461a0c336866505ee0dcc0df827b053a2c543018f4b0f0e1c6427d86d29f2f13242b38f9714010c8e10386d510823c6c1918f9786ce45ac58d4b138cd6202e0a8902885bb142c1aa80b5205a49941f1817b05ba043c14d82448f9b13242b38a012746177c2f585ed162a2b244d5924706420d4c58d8a950d3e0d9c05a882305ba1f348278b070a1605ea3e6c14302e5159e2648f97163619949d1868327624c1c9238b13037e2c542ff85df09121f342b3880b1042449a7cbc665274613243348667276248845898f970bd617b4564906713553e5e302904b152a0c2c0918afb1f2e146490d4f9786660ce47cb89aaa7630c2c9d853b587c207e42d253b38bbe445a79ed2771e7a43529d8c66d0cca4a0a9d7c29d0e194eb63359320a75719b419553a9877e12f29d3cf51167d) (q (ReplayFast.packedGroup 6 0x320664085830af22e0a640c54924e22dda11cc54d04722e260fa81b6868730f41a18c22970f06a44ea4b7f85521a5410281a91fda3f0c1644b5f98a2154c65a495796e615245bf85d30b8215345c3907d157a2dbc5c48957061a0c2c6ba81b916bd255e5b9895712b615245bf8e99190230ac6388ca303d604d406c857b0afa3cda74cce9914fa0cd419b89d500462e2a74ccb730a922dfc74c857b03613a6633e866905c60af42e08c3d191231ec09a81e701b23c843cf878f051a0ce41158b8b176605b43754b899712174c5c3907d157a2dcc2a48b7f0cfa15343348293051e06dc4ea8d7505c229f419a8f5c9713174c5c3907d157a2dcc2a48b7f0ce219f42a68b8913aa35d48b782f69aeb0c0418581b114fa1a1c2bd833505523dda5c4cb6f0ba62e1c83e8abd16e615245bf867100460a645c58f89260e29f40d883370af6328a5c3c5490b362dcc2a48b7f170e0c2c0d8917114fa15ec62a81a906b227525c3c67d03623d448334b7b81f646aa5b7c5490b352d7e12389d4968f2a044ec907916ed2c9618685c10ba6172483e836b0c8e192c578c3e7203d2ae65408a6f0af629da53ccb29165a160c58d4a2581a6274609781908ad73f247ba856a92bb389c29d8eca818303040c64953829e25460919310929b183c02a804f07e63efa487c60f07fa148c22c47fb8a32145c59946ff80a2015425e46738ce6144c37f87fb02be144c8a082b90a323bc448747118e2202ea3fdc673157a14649738aa48ce7054428990a90ce640d237fcabd12ba256415c44e58bae171c99444558bf21baa0d8c1b116be4b9c5c341b1a4421bfc5c485170ff606c4592850f15e21ffc38d88591f922dec4a987ef1dd20d9c51290ef0aee20fc5b741b18dfe2e2428b87fb16de13944e88b25129a214c7bf87ff15e20c840d884551571253637f8b6f09ca27445c4851712a63f247cc8b7b15720d9c8878a2489cb1fec1ae87fb0dfe2e2428b8f99157213944a68a7903520cd41108b2509ee390c0dd81bd005e00ac0428081074e044474c849b1ae915d63598574929b2e241b18fc916f61acc1558eae89cb3e6455c86ff1712145c3fd8951129a215c4298f7f1ee629e48d18af109f20fb4404934f09ca2d1c9468a249ee721543ca88570f023ba42f4820505520cd434a81a920f208bc164858b059e156c1ea81e91fa51bfe3fd86ff170f42345a347fb8ff6145c28a8b890a4e2d1a3fdcb8709f6454c53c8f7313a245ac5c4870d1f322ae419b87fb06ce45827b9d15314f22e1c27d905310823ea43489227144a45ac5c4915b1ee62d1c946c1431de9489e19d85ed0d2245ac5c48fdb24433e6455c5153970e45ac8a98b888ff72e244a98f4f0ff545867d28a24a2a739bc5928f97168d432e19c820506ce410e30486549e7707ec152494f8a023cea3fdd0430dad06c67cc8ab910a61fec4e881b1040a214c3d388570f02468c287835d14f20aa419a8b6f064a17a40d48143254e08ca22ad3750e0e2e241ae90230cd6253c8d18a790552254c42987a7226627448248a2526ca115441d49539f4e1bd47c786090d4e2dec5128fa3168d253e289851722c22d7a22ac1430ff602d41998455170e143c0bb4455a0922894304932f16be231c59241b1970e410c0d8871908a91fee1b39049144911567e78b6e83631c643fd8953129e0ccc19c833713a229e418585fb016a085c155912505c22dbc0d081b10bca156c1fc838f08aa10e2837c3df078d416e1548691267113ce36592a309e5124e23d86a70925412e1998335244d1be635286f887ff0ffc062845ea05715049774f81815a10e238ec5410bca3e047e7441d8e3a0c9220bc41d0b56105a80fc5490b413d4e86a8ebd20a122c677490788cab22c47a9865521953d4e7a9865111610d8638383610d5e085c1ab830b25d24c1a80cc5df0da93ffe2f8906e9f6f07e40db43458566085c185834505c13bee23f851b0d4e406276ec09500613abe9868217085643ac18585bf0aea0b82752c4c9097e2d3a738c217008200fc17245759e5215d49da85729cdf0aac9d04afd87da3b7202dc7450e26016c082490587e64dda3c3c00b03551a661cb85890aa918fe1af9366864702d416ec5fb25690a4681281a110923ba49334217a51a085c82d8699165e18fc569829106be02d448289011f6e0c8c341904905ba282458887871652495c27d92b120491e1e1af80b51046068493384fb22a50a4610b905b13660c8c10b869920b62cbc2f28fb70d064eac54f83391f9e21247748555071e499c0d0829116521e1c31f8ad315fa11ac1f9925924412bf619182170d32416c59785e51f6e1a0c9d58a9f06723f3c4248ee90aaa0e3c3c08afd05222ca43c3863f15a63bec0b692c28523085c82d829115fb08141018a9f20962822148c6830d320c8c14882171f6e416c9ce87870c7e2b4c597866b1cde0ce454f902b20962c4450484fb15f939be2f28fcf10923ba43c0880f0aaa49b4316838f014211849604787a73a085c34c905b165e0a4431f8ad30be62ca41918787153e0ce47e78849101e17947db866b0c4e17fc59184c522ae2c123c3c5c7203d18fe10b905b0d060a447db8699165e3d644238801098a2c1431f832310923ba43358405268a06843c385290a22141c298853b1c451e1e77983550a223bc48ab81631646) (ReplayFast.packedGroup 6 0x488602581df0e3d4836025804918c20bb460151d78a922b7c65d51af860a40ec0d551ab8cfa19a411c82e3219107f61e481fd18bd466609781049e1b213c11080a29d9705347b84bc3819a03645e1453d8b92170429e8f0d1d96191a786c5c11e1a3ecc8c3c1f315e146162bd8579036145ee06c8190a2a717242e9804f00a609e27afc6271ebe4062656ccad1859434e01f854d0a96026c07b8030817b033405e90af8e6e42363ad8190927324e45619373150540d69c086489ebb3d74618502587b642ba7b1c54b22f53d76610856518792e165c28cda9e831794346922520493cde658855318992ebe115822d18852e1e2a9849b17b92e16635856519892de68c28bda96e7336c65d855318ad2d1e6408c3c95732dcc5c38a7c94ef174c33e903492af15241f391ae815f255c05786692491271e83c9309226525ae0ff8af083fb07f480f484f8a9a2e221d2cba9081e32ca165cc23044e30aa057c0af059607fc4ab85d306162bc48b8884f157241f41d2893912e1213e2e485c106d60db432543a5815e0c2c541917112ae174c55c907d07490b2e05782cb12ae213c53b830b138e25ac6514a77815e0b2c4ab85d314ee0c2c4e38ca320fa24e253bc0af12ae174c2e0830b053a271c8b88246909f02bc4ab884f138f17242e0836b06da191a427c0af0596255c2e9867d1946271c8b88c55109e05841978ab912724884541493994ee24e255cc5d30b823d0253bc33b067228ea427c2cb015e45c462a8ca30ba617045d9824d045a276c4c5907d109d271e18580ae92d745c48508a828f372e94648840d192d16868c38bf48aff2e646118229183d14fe0db82d50495133e0f78f88874b4a3456140af859614fc1d280af057a088433e8eef10923ba483c8b47098a4e9a057c3a512ae15fc29f8221015e0b2c338867d0a9225ac4b7922118aa31146218c1f0ad204d406c82f7208207cc1e485a0874b0e948d5853f074a0b2c267457d98da31141148ba08ad3078c0f38c428a7b15242a6857c899f19f433882f7037e0d54537868d0a9229dc2f683331f9e2a0442488470d423ba47b188010d7a15542b484c5099e04e429e837d241a1e6a29fc53f074915f6150829703a914fe1ac89d9099226ca1d2c67d0ce2255c2be8372815f19c433e80af05d20bda057c9570a9a0e9433e86691e6e0b8c0208f5b0596255c30f85c90ba617049388c890c9231ec6518ab903ce04ec07a8f71138e02bc4b5896f171a14fc110824b170a024c1e48bd509a24c7a29fc6710cfa2eba057c0411eb619f433482e3157203d47b881a10ce24dfc5d780410ba6170412580af0a7d271e2e9907d0b822de455b833923ae271a79bc6710cfa0d7c5d7cf2905ed2e1602085d30b82092c0d980e5010d0a7e2a6804103ea0a7c0db4b5d9882154c6304b258a0a141c56942cb859625a65bb896589922c6a1d2c1f5053a06da165c2cb074a255c2bfc6710cfa15f615082971f120bda1d2c2cb170a255c2bb85c10b9219247ad854b164a010c1f183a5084a109c2be857b233e15247578b5c8afb15245c1896512d215fc2be8baf09f63abc5b24baf990e2ebc63b813901aa3cda592c9570aee17042e4864908d6255c2bb85c10b9219242308549164a174c2e08549229e4edc28288491dd23d9c1cc9051082e320c63981a1014208a435d824913b12c969548af49573434c84682e885972e1459282cb0aee17044ab85c90c8e174c2a4854d061a0c2c1b681b91572091c5bf833b1eb92dfe4ec857b139d2db6777911b133514fe27a8eaf22a50b2e5928b850a922db45bb86a10aee17044ab85c90c8e0c0435f85d30a7e1534186830b06da06e455c907d048e2adc4e3833705523bbc42382cb16352c961808b8512ae152413d830b06e20dac14e8ab9164a2dfc4e3833b194d2dfe8cc857b03922dfc4e7519993b22b045bfc33b16fd453e591857b165940d6915832e970b2de42a48b850af62e32640d199183d25c68e78c2a92af255c640897096df49cc5bc497192e215348a782bd16de322481a802303763154160835d194540d64b88b6f1912453c15e90350ce219f417b82e918aa4884160835919454a3691089db066a31228a7c5490b36453a938cf5b0cfa39c42e985c10a9a19a41aa82e1224a3edc7b891d78156092a8a7d14f06ba453c81a91ab86aa2a0a8a7c971206a19c433e85490a9a19a49468a8305c249c40d991ab051e453a8d5d0350ba641f45618ca312e23d6c8eb91aaa4e325c433e867124e14a364b886710cfa008c9139271a5d60bda913ca81099229524b8d03512ae17042a48669061645c42cd8c8118aa25c454180231316489c65186e5044e0dc463d497192ae32042a4859b12e2489e1b68cda92e315242cd895719020c2c8b88c55206a174c2e0866920fa328c850897124421b94375837102c632bc63d8c1d044e0c5c4cd522196f206a44ed49719946174c2e08023049a25c4561916d235732bc18b8c1ca2df0b1488651618cfa19a4991515389f6141c5704f818ba217047c04b5d89f62d72867c6710cfa433a81ac9570d9e320481a4eaf8a9a152c75750a986a606da846c30b22ed40d6386931c9f8f0aa419b82c897c32f8424d8c729f7f315c63e822917693dd662b8c8b058a2fd2765c1f31f1132062a48c809d5f056c7e34e998a2a2d5a6bac3510391))) (q (q (ReplayFast.packedGroup 6 0x35c84a92210eaa30824d1c5d12036268a617c1ff1e55305e2a491a514d5302e20283a8980b17a419c8fdc97d306ac5e58be89807052c7654be9835602e42e485d1273d12662a584990752331c202842d24222eb22d1c5490b452f2e1f191808b4719042d14ba98a9647d25adc4a71811268e2a583a88b3f334465f84ab181102be1b380ae8947302c25184a5180903ee02880fb0b3d1ce604591fd0e72028a22ec5d10b9211724abc6710cf6014402a84b88fd701bc038901e853f267c4d14251a17e2c8427b8b5a835709440d58be9007e174433d85d30b8219a414f805101ea05fc0c18f71013e02b40b6816b196a13c44ab429f98061fac14f8c168fd706ac5f4803f0ce219f407b814d0fd63dc24abc6eb10190a7e1288c2f053e1e2a3c7c04f20b11e2e09480f3234111663a6908c853f036c066829f19650e9612c878a860703d47b842878c7a166a128ccb70a6630ba121c04f21a507062a4854b20dd06ae0d581c1190604040f381e318e646ac62541ab838245dc1818cb30382320c098803700a20f5c22c874704a2090c5e580470e3e1c943b5828718960b148f58105182e03ac00a81ab0b3e2ea4908822d074a4004648459f8a9a152c01e8edc850f0c0c6598251006e0f5c0e08c830262090c5e580470e3e1c9422c874700a2040433e854d0a9619a40208287057a0b8c08280eb01de00c460b8095175240849084287838204048d58c73008e320c09880370a9a0ba48c581bb18c232e4110828684870c0c659825108b21d1c1eb80510382320c09880370a9a167c6398957189601045bd8c1701de041415e82c305d2462c0dd8c9118c232e4110824324422ea4392878e92af11643a3859f18e60c0c659825107ae01440e08c83026200dc16291eb020a305c004801516f61c7c01e876b175208a40d5459f8382320c08091ab189647ac0be8c1688b30c0c22c859e8f3b07bc3aac2691f11167e01b830319660f5c0e08c83026215b40238bcb009a32c42298531196d0c0e1818c1701de07046418755057a167a3aac1c10606305c0778c830eaa167e2cf910c8f1f023406a80a28eab0c0c60b81c11906167c0988101006e153416282c3189632448d5918b03760ba41218c73197208846308ba901aa012c8ec90310e5d0c0e61781c1190604c4080830301b2034c0668c7317522f2c8d5803d02ca013c2238b7b092a32dc60184a521390c0e0e08c8302620c0c0c8459f8a92075c0f581e7197231cc32083e70b3d0c0e0e08c830ebe1d843c7874f18961d5415e83028eab07046418101235631cc0f38131006e15348c581bb05d232e41108c6121e20a14658825708862f2a181c1c1190604043a78c4b235631cc0f3875f0f3a04c4181474f8ebe1e74144c13103c60b1418141f18a9a3edc1a9918a838315240f881c118e630bc097917b0ebe0a2465c8f1f19750a7e2238bca8513070463981e9185e0364097920d006e40c20e0c28903821d0c2a6829f175200f404a90a302ca312c64882c7185e04bc08280eb01da3dc40288c02853f0704392874f053e2f2c04580a30442213c4ab8c4a853f1d3c14f81c10eaa312c617812f212a255e11691128e9f034c617429f857a45c462582c722250a2660b80ef241a07c40e08743185e04bc08282bd22e2312c14f828903c20794639895719710a7e0f8896b07b632e2144cc1701de07043a18c2f025e041415e917118960b1c648828906d631ca144cc2f025e305c01b80d90e461cec1448bcb23a209646554289985e07c42238533196d07c601b8cb3051207c463084590e9e31cc617812f1956076c0258255053e3f623a7cc2f0e9e2f2c8cc8ba9011607040f88c6108b2012c1448725006e04bc7868c4b03b21c8c39d80baa3330dac2a690a3189607c463081c10ed61d0c64882c717ce08849128095233148962e885c124f610c40b39199982e30bc07791988e9f070422c8743009e1d546258c2f025e1d3c01e80931ee203ac11f8c9123af0b1c082423f8ba2170411f8171086243023a7c1f118c207043b584590eaa312c5d4874f22270dac6485021874a40060b48cb48eab013c0fd81c10e4a15340209171036e428c15e8221175242548ec8127182e2dec601474f845a2f9a22cccb304a3036c61741f1851232cc0f88f8904a203740688c7304d22f2a144c3c908b1094612882ed1806049c90680370ada1d4c5b4425183e23e24128922b0eaa1d4c3c8873d051231cc13480bf17950a260f88f8904a215242a681e103d2312c65c81b70b36088430f828883831d3c91581c088b3152416d8c5e853f152430f86230b3632e20e0cc610eea489414f84591972077c80081c10326312c1859170a00332ac65d825506e231ca22cc5c9197617442a48f1f05b60f8422c429f853e04bc617429f99561dd401b854d20020a7c65c83db2442444c0c98c4b008245c40fb81b705aa408464892491796033c06591d6a49301442a48b7b182e0c5c92481c8a227444c0e18bcb249315942298cb0853f0a7c655813d00a2012c3ba92491896064c8898183179549260ff854d0082021c57883c919661c7c06b80dd23af2ea48518c72a003076c0ef8c7323ae32e214fc13d00a2152403f924903b2076c0ef8c4b18e632e414f9000a493032403f804b0a921c7c1ed82db197148963a79224a4570bb4912cb691805) (ReplayFast.packedGroup 6 0x22600785490082022449540198126034c14380cd17221e745ce91c9085a2ecc2218bab0aca174c33e8549172e00645d2832f03920c5c5d340898aa62e6a00cc019007e0c0c04980d3050e03345c8879d173a47242168bb308862eac2b2800f04722e6c2a986710b92174c33e8549174e0cc40e4818301861c0c0578a1a8033034c0498b97050e03345c8879d173a47242168bb308862eac2b2804f001e15240b982391736154c00c892b023e3dc200cc09301a60a1c0668b910f3a2e745cd8193001e47242168bb3172603bc2218bab06fa016401d808900321f448f84093850e036c064800f071e03ec209823f009e024c3ce8c9718ca044c1d081ab0306332a1d0c54d2146313c007838f0ba217048b68bed17ce08849a080b6835703ec209804f007a024c7b8867b0cfa03fc0b6918c8227036c07d800f0a9a0a1c8518c4f0826013c01e80931ee203ac1c7823f00ba1da43b78747022644246034113992e00f418191d717d903ee01e81130a9a0a1c85180cd177e06ac1d080fb179a003c2168bd50aa6174c33e8549096e0bb41b58bc117920cbc8f885650f9207243b591df066a48f225bc0cd0226003c143842d17aa15348518bbf0aa619f43348bc5220614e45db816d17a10e860668bcd074201c46018184874303345dc800f06fa0a1c2168bd50aa601840648549231e129c1d78b3912161f242b287bb17820e7c0f7849b22ee021c09f8bb68357003c143842d019a044c5ea854d21462efc2a981c107be11040d590ff0c862f5a0d5cbd3001e2f4477981ab01f62eec26c8497160d06ae338867b096d044e22185c1050e14fc0b2866902ce1bac007804f22da19ec2e8844709da03ec01e80931ee203ac3ce842d0a9a428c066805d0ce2152425e81ab02260e845ec8bf117ba2f7c5f585530aca12ac59c4113822630221d0c05d00c2003c24e81070e821d1c3e387c10b3e2c1c58c85010741167e007838f1e6e47c45ae41ab981a31540d58bf31946330c25582c7213914fe049804f007a3dc4223811f031110b61f385a28227044c02e8061001e111c221859f197e045c1be90da850f036406d867b0cfa2f0c5f48c75009e024c01e8f71050e044c2168c7702ce12660b680fe885b03645e180db18ea14bc2238c78850f2fec2238c7901f619f433486710cf613cc2978c77085243040118510849f075c0f481eb03ca10b463641ab97aa111c66b409b8a920a1a007c1ab175206ac535854b2386003c04d81e5049e075c0f4842d035629ac7b1837122f910b62e985c10a9a310c29f9170813706ac5358f632376026a1d4c30b1e71003e12781ab14d63d8c04d917d0a76003c06c837118e9003e04d824f035629ac7b1902518c2305c09b854b093200dc38f80690e4a1d0c3e883a9035629ac7b18c61013614ec65e8405085a2eb4052800f002648b425f83ae8933026c29d824f035629ac7b1902518c2305c09b83010a96470c1d4849917422eb42028c63a42a1c7a5d0c037007200d45d08b92982f2d6c17691948ee303bc377424f835629ac127809b1ec6152c1d4842d239512665f681631831093e04d81ab14d63d8c8dd8c172366034c01a8137204a010c29d8c8503d6093c6308cbd009a43c438f872f0e861dc424c9181179e01c45bd91768ee317242e88771180e01445bd845a98c3355c0d5424f813606ac5358f6301a643cc1278d571979093e04680350a9643c4397824e982f026c0698035026e06ac5358f630a960ea46ab840502c643cc04680a50e5e305c878853b1979305e29d8c1698b307a40f081e718aa46f4644481583fe20525d0cb9b237a2e8260bc1eb03ca32148de8c4e860701441814bcb83b23162535c1ab179629aa5f4c0d901a62e7a5adc04d0096318a538cb5b197d29ae8c6809a9347075c7c48bf68827036c209443ba39a330a16ac54914d6305c8c2858314e1026e61f8be90356152c5de91f5179630f416a8c1f03ca00e4027804318660f6404d843b18461d5406e89a30dbe48fc5fc80f51ee2024c2bf82ed18424294605c2bd1e71268e1218c110e5e268c29b8c349347152c8e183a91732101404691e88877026c619804f008615342a5843b01ae2e64049803101ea21d61b8917688770b5460f879d1842026c1218c3d18660f640f28039009e010c2a6854b10ea2e64049803101d603d45fc812d087521d6610804b182230f461983d9183e079401c854b011a21d438f8725049f093c1d4487582720dc4613409b987a30cc1ec8bdb13462e6406b887502660b5460f879d1842012c61e81e50072010c2a5871f0e4a026c6088c0b2401026e3ce8c21009e15342a5809b16f600c45fc80eb087521d661989a31732035c5ed8c3d07b20b5460f81e50072013c02185c90ba617041a186490afe092443a8c6116f62fe4093854b181620aa630c87517322f6c60891d90e5e04cc3914c4b983e03ac5ed867b0cfa2fe407f8165221230ac3a091d69347013c2a5854d0086024c018867b0cfa268c60180fe934717242e885490306048494c4755984e30f435d875485ab30f416a8c2703d62f2c61983d90a9a152c09c86bb0eaa428c4278b9904420ea46ab80d7080a30c4026882a8eab17242e083430c9206c216acc3d179630cc2a6854b03ee45c48de81b7057a0b545ed81331346470c01b822107b2174c2e08b990496)) (q (ReplayFast.packedGroup 6 0x15c7cc801f110a22e41b38655249a0ccc269401f803a007c7cc8059271e015c20488890246015c988814302a23cf4445440981c200742ef860108c63e6402c90d51092203c314827d0d1e09ec01e80410812218c1ac8244881300742ef803d00820d9c32a86f70666091202cc01d0bbe015c44388bb06ce1954926833300b6226a00fc8530e324ecc468805911d90076339801d00ae221c396801d10ce1cb43ae801d0e6623b400e801f0676226a00fc2030c12007c00e86c11f9e1c744248ee90ed21024772889a8ed33f3c4248781003e080c30486c10e3a0fb42f582330352056445146f78dee3f6a399c01d0e651d7600e872d0b461cce02b888710ce23b460288ba8e5b00f4020835910451a6635385192021007e00e801f0ce700744794655840e410a1a2c3390ca9007e01e80432586234200ec01d01c2015c1a2801f0d3e224445792c711ba43544208f1b0d32232c1908879099a24ca1a2c03d0086214c3d3871921aa4b0c0708057110a226434c8eef11720c84432401f803e4b2c061401f803e030e02b84c91121007e30483670de2144c7cc8517118205440c481230a3222fa00ec34510823c6c4248ee900ae223c07088ab0d32232419088730bda0cec49790791192015c44786090d9e007400f81b1230a1a6c90d893d0ce61524359895301851a661b39074868b435446c81b10d3e1a3c1a288730d323dec48f434580ae223c0208fd71dde23241a288aa8d33010c932461b869e49f22d1c2171f81167e7da85099e9e4cb2266c3990a12083225dcf3f117112de09182f48957215c407935689230cd40d483991c81123e2309356857f1804313423f9f322332106d0531d7a3b92061c48f210101663468f5880af0834061823f00ea01cc03b807900ae016442488411dd23b647e484bb11e103ee34c8801040a1a7c36082a903523fb426684910b164212061c23f00ea01cc03b807900ae01644208ed91f92030c476892b09823e8c484405980b203ec2f680c30d0a1b54199922300b612aa07dc0c300b208fc03a807300ee01e410688671ede03ec47983330c02177c02b921a841b1324061c059007a010447a868f018621e41068f6f01f60a3c0d883330492177c2fd88dd12661d742bc910f1285030e03a807300ee01e402b80590bda23d4347823f01861b5442488411dd23b647e4894321de074c3598577260e22bc83c893281870ccc19d805b115d016625b80c3057e0164432803f007a0d74287817a896f030c15f803d0082238443e820d0bf60a3c12440c3896e0afc06189330aab132447644d380b62262061c0c30992134a26cc70b0fe1134e46e91a3115e06a41ae91a3115e134c19a88cb204619b47fd44d391ea00fc02080431c82126c6b342bf896e0afc06144bba1de074c359910f0aee4c1c43390791135030e061889b00b2219c95b88bb066a23b40d4807700ea01cc03c8057007e00f4020835d1c8a359c25d928b1b290afe03b807500e601e402b823f09a6030c26c8059256e167c3ff871b10b2206415f892f09e31c2c1ae87f0857f01dc03a807300f2015c3ff87ed0fba1fbc774847d0d1208fc34f86c10a820e642f393931f9a155492987ad0aee0afc278459f8082010c451891b10da23041cc81a9066a0d74720453f92a62422278d0ef1151136649988af12464e4c0d4805910f1134e286803f007a0d740bd44b792c2132447d44ab9dde1b5419c8896889b24d42c18954882700f40218d1d1d7e103476743c783524dfa1d0c6591f690da628b8818866315043f4432f8bbe1b6217dc5eb1fdd0a1e6e082c71bc9090e7f28e24847f45ac4b384c912010036063800c83571ccc3da836882d74b0c472405780ae048c3b641558a3221fa089d079066a3daa02bc057010e144c30d811302aa05ac28c8517120d05ae2898057010e044c00f83c72721055600f83c70a26246428a9391124d044e28990ef0c2e3b5c0e9844d018e3ebc921827081f70a3c93e40e185560c2c73840c386c6016a02cc36500b1016e10b82ab25bd016610685f923b9015e02a8053009e144c006c61d0e5a09e2005c0e125d9002602b800d001600240038059058e016c8724093858a35da044c5e72239017600c8bf90032017443a8c3e80bb022402e8161003219f40b5867b0ba205b427886711846033c5de80af021a024c2e086690dd630d42e98247183e0b2c88a4093a37a0ba417d405d8126030c00c805d001e2f6c5de849b01da03440838c330e82463c0e0874d21d230c2061c54d0112428c00c805d189602ba049c67b0cd2022405080190cfa17046118bdb019e03740768bbd1866110c057918f186203fc0aa84a702ce05943758092815f00f42a6854b0f1d024e02e8061001e126c87a8afb09a62c0c57c84f90bce1a1c3698f692535022600c808901aa308c04480cb0032024c3ce8bbc8127024c216918f0382006402e806100be003c0578c211eba30c41be84a70766482c3e7801523c102be00c8bf88127022406b8019186502265cc801980c2003c06980cd050e024c8e48b91085a1e745d98b9d08862eac1be856500322e540448b9701e602bc1d99105232d02be2218bab0956111c5d84089801e110c5d5837d0486111c5c98bb109564824409401981a6024c14391c9085a2ecc0668b910f3a2e742218bab0aca02240278b7b0031) (ReplayFast.packedGroup 6 0x1de26484bf154d01d6096811680af091412581990371010e00e80511b69010634784ff1f9649ba01fc03501a647ea00ec0e1003900f66ac8eb704ba39a2019c5d70869007e13e925a803b00748b5803312b2007c43f80c30081007e00f827b01f5007e00e916b0086233c020803312b2007400f896d0bbe0cdc02b801f003a25b4348803f007a1b6c27a807386b205ea02bc849101e007c00e896d0bbe015c44a860300ea01cc03b80790c4e1b742c1896680870074019916b12b2007c4b685df00821a4402b88950c06010c061887f09a623947ac846322a1030e00f801d12da015c44a9251126d010e00e8057112a09ec13e861b10fd010600e88b72572007435788b6806700740199247126d00ce9238041006600741ac887f1202007c00e896d007a010c266816a808300740204033803a00cc020d247116d00ce923803d0082208c00f801d008625b443f833b126e06a472092c30185007e0199063003d016e7398d0b045a38da019c707003f0d7400e89370066259c343870b12b2160c2ee8057112a180c03b80790b4a00fc02d88b702f221fc11f827b06e2189c41087c50aae007c74682c71ae105e602b8073008201dc110827d03520a9471a4033803a00cc9ba88e4806700740bc88b712ce24dc0208043080a09844ac803310fe06a40618e4a84c31014039807700f2187c2c185a508ee104a0bcc01d12ce24dc039807700f24dbc9bc85a508ee256447285830825030e00e88e507322402049c4fd1ef900ce14e823e803b007404980330c12030c0bc85f906b649f48ee81b1126609ec10885dd11960d9c13089430af244b47c74261803a05e406180e1115e0d6c2fc91dd0422232c47a82a900660d9c49986950a82024c0d885dd0b9e080493e827b0c121b041b18f5510ae215413087ad0d6211ec48a4363803a05e406185f906b6477404985cf00f21a74353900f078a24520bcc0c310f200cc0498179018609f40d8417981c2030c45780c310f2024c061893300e6015c03b82a5008206a40bc8e33066a19cc465417986ba0072061c0c3259e0072061c077012601e400e85a50d3e0384019803f008205e4061827b04fa08fc437886310c21a1c2c183670502498416082c31ad508fe1ad927c82f31a7c00e8093006600fc01e892f119222ac2a0868706ce0aa414092cb0666214c3d3883b11e6050c41481790a1a247a061c01d01c2030c1ad855500ee024c03c85a50d3e00cc304803f0d0e17742c1925d0c4e45241b38821112e1f1400f85568187024c019805700e601dc15280c310de0e6c43140c380ee024c03c85a50066030c46188a506ce4c0a061c0410b06497471a83670352225a00ec01d01262554019805700e601dc061827b054a258449a801d24ba0d9c19088cc8187007404989550066030c13e80fb10f9030e00e809312aa00cc4b080c3103a3b648b48367047d030e061801d012625540198609089a189a061c01d012625542f085e311c221f493e84d3018623320aac35d1c8d024e049804100860554199836307ee0cd438584e50b46230c16388bb1e4a12ea272c09302aa0fdc1998363006600f4020870b0a7e139477f8e490b460b1c6828dd1025e3cc43ad874d16d236641768e2f04ba05f469c45a3807e00f40208d6d045a339229fc03f00820b041618d6c89cb00fc0208e3f058e35ca1fbc15506660d8c9b78fc5261a19b427a83f7112e0ccc01986091dfe050c4a9915511421e9445143f782aa0d8c3858093006600f402083671c910d8e0aa8333003a0d8c02d88b486c700740aa833301260cd433988cc82ab00cc00e80e102aa22d44b0869f047e0a0615490cc82ab0384049803f0082010c385835d1c8e35e474e81550352126c44d4155893623b2049c03d0082024c41188790992219a049c01d012621f44b0801d007a0104061881b1199030e34f83330066007486682a906be22d2049c36506c60ccc01988610696218c15490cd0d3e21e2019c0570186221a00fc2c10125007602b801d003e00cc269815510be168c4408eef10923ba4446805720f2160c44841558066168c019801d02aa139492882810caa246c7cb853e8503055400e85df0c0209f400f872d00660a0427a932d1092203c3148461007a010c1fb44e5803a177c300815504fa007c3968033050213d49968849101e18a4230803d0086139445183f787ee10d42e38f6c89cb226c0198f9712a62282140c5df007a010c21984e508c218a440f871920320ccc83e4155803a007c019872d02aa214c38c932d203213d419984e520f9055600e801f0066134c376828110d60554551428192a600ce396801d0bbe00cc14080e10eba1bdc431475d803a007c396860106b217ec2ef803d0082010c122927f04f610e421a84f508c245449964733866e0162140c05705020384440428180ae0074441921d1092203c00f803310be17ec2ef8601007a010402180fb04f618a4230843506b249fa07dc35924f900ce396801d0bbe015c019873310ba221c4418339040a42b442488471dd21e043ca80e111020aa43ae82810506223407d81a920f216141648f33059d1d7602b8fed11191cce396801d1fae038444b925111851cb6347868d11d919ce01f803d029e05ca32ac89b24a223b2269c03d008208441a3916488130d64152405986ce195200fc01d0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x3882432c1f903fe0b92431c5e108c64da2404c5eb22722022284c509271d21861548330842b146428b8b3683a7074c10a485f8a2a2d9242ed0bb14da1a5c58b438787ca0e1c1d3485983f607dc122483f81de45ba3f8c3f723e5101e2f0880f080e20422d9c69f0a2e1bc218fc337063d16be2d985af26291be61a5851720291bd61a5851725a91ba628b834b0dea3e9c38d90868b3b0aac1704595806e04bc06c8716822f03cc2528116842b185492283c1018e09e410c8215080600c408f908886a30d9c84d434b8a2e21643e6834b212206c21a5c34b0a2e216484883510df22e042ca885d1f4d0d4628b88592122212c27d859c86971c2c2f8834b0a2e216437c87ab0dd20ccc85b8d750a2e21643d5909106963e9c37a86a70be21ba419990b706a2217a1a5c5950696145c42c90910df22c0458f8fa70c123e8c502459d8dea1a9c37c86f51f4e19442d386090da620fa2cac51710b2422a1a5c8610a2e216437c90911096167437a86a71f4e182441f870b069613d423e86510b6613843f687dd25221f3428787f10b2920fe41f8b8090c3216428b90910f9a06c22cec8c70b4e445a1a5c84b066643142ce81430a2e216484886f90f5642dc37a8fa70d4e0d2c42f81c88697145c848832d10c60d2c511483b956628dc83c89968b3b145c2ce883b06922182431c35110b9218642c90910df2072437a8fa70d4e217e42f860913dd20ee2ce851710b24244430883a8b2b16d4304859490c3145c84886f51f4e1a9c3048f9913de217e7d18aa68b2b224c4fb859514392176304883f969a3e8c514483b8b3a145c42c90730a2e20ec37cc6050df120ee0e492231441167628b88590f5641dc2ce46199dae074c14b8fb3088609c22cec51710b23e9a25ec3ed129e14048ac418f8a26167428b85150a2618645a2894b024603040c7830d061e021c1dcc3b92299063e09186b512963d4433f84bd077e063a0f6c1ed252d20e62f8870b0c95186628985170a2a1862414c11b271a063e0c78402812f025c05b4821842602ac0a68fe28c330f1458283c51d490ffe1f38476878b1acc30a929d1f1a0f1409181d107fe121c25e459d8c32167240dc83908b5201e361937c8fc302d493f901a8ebb00e401a875d19fe21a445e8335113d1e666888d070aca345a3aec0350072340c2538ce88cab1794414875c8c9f038c15245598fba449a166c2cd123a206c4a28035007614341ae930d128224ec4949129100a1f642ac8949152e23544778503100d156640d8945059a2474286835d261a24ec01d8929128244a43e288210bba160c01c869f0c023e5432742cd859a13dc47742cd91de195445389290d2a150441d81c905521b0c01c803b006e11f494887df0fb61f8477487290f32156416686b9128120f601c803b0d2a156a41dc321007621c441d88a711de11f434b92910fbe3ba47728928907721c440d8945234623542f788ef1036251401a803b234623541f6841b0faa1f7441d86891281195640d89452346235401a803912521954477483b88fa4a4241bc2cf1f8608ca414cebd007200ec346855a9037206c28288ee903700ec01c8f411251201e2318416824f2f9c163876f0e8e049a00ec01d18050c0e00e83029007007453b47e9803a3aba3e4c01d20b90ae600e82b88807007420142b1803a0ac20adc01d02b51f0600e8f1c8f6b007489147a5803a3c4a243c01d090d0a5600e82948f1f00747f84771803a3fca14dc01d0535176e00e85da87f700741fd43f9803a0fe23b6c01d1ee1123600e848c806300740184087803a021a3b4cd0d0452391a3aec68d1079026604280988ea317a479740938d26024a3a7cb87001d1cf619b905a8e3b1afc38e47318a2e3e2a396c69126611c163488fc68def1a4c92946558bce413a2d1c3350ca9049e09385a284d30f2c903400b84d2002a004c22d00111b7606691d086c30aac1b043a38be60e8a13bc21704ed1a6e10b912485c3085c17042e7842e0b9a171c21705c50a4e10b869a83970a4c0e58270868f0a741a392628d5f085c80140938e0a024a2dbc6c30b6d19ce26493628cab1a548ce44018b8a1002310c6c30c41193e34388368c371a7c9304017825a005a2e7c03b23f1169628b864e8b4703b408243898ade0e222aac21705d10c7e38c87a70552446c2d6831e8a7f20647ef912889cb16fc2e2845a89a71274076812721e9133667b8e1b09771034704447b8a6e3872226c7ff228620fa209d3b31e9e4e3a1fbc25503b61d42172c21705c90ebe00e84031f250e6e01a8c62872b04c43a78f3080271cf43e580bb00260eba1b1c5530936292a1adc1f705b24574883426185ea41b417c423f8d3e1a945ac41798d0a1a3c586416b8d0a1a447ce415584b2095c73041139a7e34ec12a8d4681f717d412582450b9e068481a40c3963606a434a85e9057a088448183150552081419a80c320f2044c4018f770ffa201c3e2813103ce3c6c3c18847064a162c11980ef21c61bbc3a383c90e6248042028395075603ec1ae8b6d165d03ee720913d1d35030e0618b1b0bd20884597831512062db4070c335040a0aa40d486950bd2212442388411dd21e043ca8f1b1dca08bc2c58fc7059e0c941ea81e702621dc2061c577066a2c6c0d482bd044229e48a785f10c161c2c32382a1037a055203cc0392131) (q (ReplayFast.packedGroup 6 0x1b667628ed51ccd1b4636c86d10dad2d4e36086a5200a3f225a2c471010d2ce656d839916a52c7e2f992d0877f0efc48248b19dd60d42070c84901c222c2513cabb06ce289a581c4f716c12b9e27d8b0a95c7003c1c78c5f187a33345d9920f18192ac65c2892c9547177c7d54a799aa647fc68b4a7785860bd2537d2590a2129ae794835f05d1295e40980130ea5249e09480f3124d288e07991968dc71b8c37c8cd48807100c17c46f98fd22032054c0d5015109be27b86f8822f04dc08b409d813a09ba478c35311e106b60ec81ac920b183c48245258bce1492084c03702110e6e069839a94431b0c7a14a1b83c646ba4f0ce931afe36ec41f8e528cf319e417c49c59c3247b4707491d809a011c6a4481781b2036c74146e38cd21b8a23bc68520310a162fb8476819f033c05f881705092306460891c938334d48ff8cfc936b34bc8ff8cf692a708545b3493592a635522ebc61d0bad1bce89585568487388c12184cc84df09bc79344cd8de6146474c43a7926a0e9a208cf551e920afa207c4cd081e104244ac135025236723acc7591c35206e44a881a855f07d415744bb897633da3acccf51c0e1d6469649ab806e3f4a4b9d1190c5125b62ee85e310e90abe15781bc90370fcc87d881b08650e9e8228ae6805b00b41d34967825e04d46b9440f881e102c6784961922a41024acc0cd01a6338a43cc50709f22862211c42310f20e9a4aac3f324712396059817691c323944704953a3fe3462491c4f913810556876845a8227055408989231ce9202627d8808812b025405b40338b8e00ca4a7c4e90a21252e4a4816d118d25262e085d1086125162e085d108710abe17182af05bd248e12e8e5681ff19f433d80fe891b083c24642b185620b8a46cc04911b1247648e89231c620794735415582aa044a4a1c1351e6925062e085d3049924f611b82410bb124ee2e29038926f16fc97c49358b06160457140a7801e3d745de8c331862029c5cc492f840a46b22ebc2750bae116a3dfc12f208110be3df842f16d524a609a8fb8923f0d641b940678372019c48f42eb85d61a042e9892891df23bc49748d9809a2362499c58313952476491891c8687187c2a4859b068523be06c88ee925f23bc06e80d519e915fe5a3857f10e924ae0078245173e31c463d8885188524a613a8f88922b24540f181eb1ca123ce6d08da90aa6365a093c1271bba37241138df4850f024405d40ff81fe1db20b2c16502c20a1a472c0d911c9238647088e4850f0a1c479492788b2465a08cc12902320642470c0dd11c1049e6c58d611bea37240938dd4924707a40f081e7118238f21e7c3cf1cf60f2c73f43cf87aa0f3c73c491d9182247248fc54d0d01230617488c0923b078c0f58e348217078c162810a923700e42a983d522e924664838ded03ca370248ace3b03ca3a42484c76b035d241e0f181eb1b9d23d602488f49203348c1608d288587014c0f78086850f0a1c16182c51b8523ce6af8d5d0582356a45dc1d711e622ea47dc4a5094e3a2c2298e80910f14cc44348f5808e347a468c037238922f60f588d0917722f445d401b803602da479c053010d23c60d9831105bd23be47780d301b63422477cceb01ae37720aec3fb02b923b647688ef01ae034466e48ef99ea032c69648ed81a6036c0668cde91cb42d46928d3c8c5b14ec29c8e828c2f0f8c30b462b8c5a169c31548d58bbe1a147af461781ca235223bd35308ed12f630b929c861325ec4b989790d0a12f2085c13102160c22470c0cf1a590f7602a83dd010d237629d85391d9102a611480a891b3011c69048838452220a05dd0af0175235600d921291a30f6c8ed40078e4a001c05148cf81ca11da446c5f32705222e446888a919b00ec80548cb894e2432464c3170391231e2e085d10869230e06b87170e6e47f2169c21705a61a02460c8bf118207a40ed8e5c918322fc72a81df1cd522fe0ee81eb03ce396245ec1df03d6374a45dcdd903ba37b245ccdd703ba37a217ec2fd016d22de0f5929e916b129c874910507691ece3a690e88e9328c4530836713c10cf694983170e921ecc19e46f988fa1be2358c6b109711da628b905f0b6500160968004871b19fc1c682b080b7016c7fb8768915f038c79d4345840a0d12455c5ed219522a61f19100914f04cc09b81391ab91cd601b91c68003012408a80bb00021c5a1fcc05507c230ba053c3cb06fa029c1d887d10e690e160cb826b00a60f94794823507f20e1203dc08100f5229630e90fc8823381c2088cf484af34b46ea82571bb91b8e2e086e29147228c28b85191369228e4e18515137922864079134913f14ec6dc489b9556145455848998a7635ea44bcdef0a763a3a44ac3f30c2a116a449c05100a60bd20f9c05303e6021a448c12304c1223e23f847d134d223628b851914ad222e533851514c12226349869714dd221e29d8ecc910b08b4441c55310e9220603f80850549030e52a89b301862a7a1b1c2c706c521fe01d8039006a340243ec579138d21e6017821e8b2f154c1ea85968da316ac32986d109c121d64e284c913550abe15781b690e71a1c3e288010aae1af40d0830105c121c613e8a2a90df028413d8f0a900b0fb41cc905127262014298886d8fb21052435d18522564482249c6970552124a434c0832065219e67e8e0f081a) (ReplayFast.packedGroup 6 0x4d6c2238453097605dc06f817506e604fc5dc895d14b20c2c18683c90e1a17d4149811106b603e412385d50fc618b431a8e1b1b1a2ea47098dbf01ba001231ac8170a7604dc6d187f11cc912ee0ba8373027e25740bb80df101a116e3868433911a205458f440f858222f212bc53704ad0ede31d829d1701096e44a8bc9186e386c67b89b51a5e23d46f483d7006a103c46181eb04b50ac623784711e5509e66a6853b1a5d049e29c8de081d347fc059c5391a61004e29c8bd6801b004c4a9800d08f611ac3864013801a06040748013080a437c3868934802706040bf81610166004c4ae870d07e6183c2f9845b1e462e441b88141053d004e0c0817f088211ac3868ec5079a004a08cc4a714ad03a62778181001a1d8408c80e90866355c40d40e9a1be05ec236846901d21c34995837482330fcc0c0817f029a053c2898161016604644ae8b6d024e0dc40a0829f14ee22044aa861d075a3c8c1dd83b70b8e09441588279127206fc2b5429f87e6183c44682a107ba116a093c95d06e61c344ae83f30c1e223458f863508b6205441683130ade457c29c8537024d04660b0817f088211ac8b9870d080a14e49c29007138903a62358bbe801b053c074876108f62f0c14f83f916d6254c27784bb02fa110c08c822b0ca6190c005800d12c1194e74385331bbd04664518e231b4e3b0c0698118897703a43b0847b17860a7c1fc8b6b12a613bc25d822b0ca6190c386465386e63a1c18582148977228c7118d5101a604dc045917f03210fe668a853319ed0a7e277880c83f714e467c40e98ec2050c277814f029605fc0c081fb12ba1da447680e906e2203444a8bc9186e37a470d8cf7136a34bc47a83d7097600d48fe873b118622dc12dc1e3117223741c28dca81d323b40bd8b6d12ba0dcc074829f17421c3418589390c5a2ee430f860f04b60fe490188dd03d20a348af88750f223f944798763061304a40c8425b8bae116c1f5830904b6194c4bc897d22b625da14fc62d053e08ac5f6476989de1d840fd8b6d12ba06040a5814d029e144c93d809506e601f4406870d0c5a2ee43078b9521f2089c3b483ad1246459c8a38649037e15bc2b5830b0392293419a8a7492472f145e091e704b200c40cb8d368ed318b45dc85d708b62f145e083fb032e096469b430984b60c244be425b86ce096c4c98769132d07ee0c0817f178611040bd892301ce20340fd899fa2c62fea0fdc37103f63cac1e4801292470ddc51a870c853f267c491829e946b2eec1b9476195421d8451a4bc9912a23b40c8875b0a76368c08a8d4c913730ec6f58d8f1c2a08d42538bf11b991d8655087611136039c05a817b08d22f245fd406580ca41925f8c2c10e912f6606980cd19c1226e05a889b06e51d865508bd915422fc488083df079213bc406844702fe2fec1b880139c4e35546d58ec5026e03340c884a700261d825fdc70d06e92fc65508bbf8e1a0dda550c4ef053a2a8423d814b0302183c95f906906e62efc91b880d178a2fc422d83e114b12fc6876819707f52f160898bc095432eec8b1489b82f603dc5e24215842a2a84445833711352d162378b4490b30a742fa88230496216410781b89793058442c8f2a95432a8410a833711152eb65e48bac972f2e5c75a4bed8a6e14e467a462d8c5a42ac29b8ddc84af14e412b44ab89561f325f5c30b022128d6386895c932b265419d8a3497732ee429b85391bf92e86855822b174233da10bc217226d2fa6785824521d6083c99a48dd91ba387c29b8e2497bf199490f486b8bfe21aa5ecc70d12a502ee06680ba97af37346b18e2906c6382a5e9c27d14112f26299852d1bfd2f160bd910704891e6601a879905992c96592936b165d22f609c88bc9787039404a4bc19782132425f8a0e9783281426289fc973b21a45ce8111119e05ea4b0c881220115b629c813712c1064e29c81931c2e005c6c841938ada360c6c48d851b02064c09c91e28adb0f6c09680170ada379c3cf91b08233129c08c419fa512087c0cf82e0972329641b9464185462e4231ec63d0c820dea5dfc0b101d12eee237847114b30c3c1868086949b072419b8a4d14e6130452c4bb99d6214ec6ff48358d3e20d435e4bb7928a20325d5cc9b0a7230aa5cfccd50a7230fa23dc47b173d0bf617e88cf004a2e725d4cd8d094e384a430c6c510c12db65b68ba896d72dac5d54bad9c0214e47594b9d80fe020c088878e972b3a9458284c5097e2cb231bc6371d5525765ca895c92a7254c5ce4895912a04b46c64bab9bee14cc7544ba99bee14ec7504b9f975214cc5cf4ba99c4614c470d4ba79bbe089c6e5447b8a5a11ea5b5c52d16d511d623a8473010d2db629c8b6c8b2f07942cb4ba18a76344a5cfc53b1d8d2e7671385331da52e5e29c8e02972b14e429b8e2088f714e423d49538a5a254a5c9c0cd050d2e4631c8096970f04dc29d8db7050e35325c0c0e5012d2dee346901092a714e47154215842a254c5a84b6d8a6e37d25b5c5391bf1254e28a89528c6f14e46fd462f8c5e18da5b4c5f51f21246e007891b0b9e31325b3cb67161a13e45674b6789ee140c56e4945801e0e3c05a894493f344cc77590908c6f18dc2ec42fd81ca0bf243cc87913e613ec4fc4b5d8bda081420e43cb801e0f541e58cc290b714343f443198632216a0e8c1d10061))) (q (q (ReplayFast.packedGroup 6 0x6ec00b4061824e02040de80178a7243e41138dcc802b10840728869119e430405b83df08be00942df842b0221004e0ba85f900be0622001c001000a000c23d8b6b261a05ec07b801507f2005c03080130ca5005e0bd80f708f60f8c1d5937120460444332866d271900560bd80f708f64c3400b80610a5a0052030c0f701ce0194088937121d610ac88089610b8a0182032c083050a21a2030c3df26d9005e23d83e30756355c20f852d26e205ec79c80f7022204fc2fb8b6b261a1b1c0fd8015175a0494202847b01d2099c224814f00f6226c1108064802b07ec5b58127002708ac5f490f8801b0b044bf4003800211ec002930d22e62dac4a984ef02c200341b8924300060b7c00982430a660052009c95306e211ec8b9847b24860584009853902ca222a00acebb1afa3b441b18e4e801b00040068373002a05f4000847b087e112422180cf000900560c682ed228e2f12006c00108f600142778373002a110c224843f02fa058423d930d22e600342029371016a14e48af80df0226133444581a9114500565d6818d05da451c2968bc1024e09640594001817e00044ae8371000a4c343638115002a09e40238017030a05d40bb84bb00be038c70d8dad1bd216fc2e285f709ca03441eb81390326480c85984d31b961cec0f18722802f257408a83710d8e05fc0a5825b002e112c22880610129045698686c70302031422b80c7089e3c040bb893d1102430421185f70861005605f800112ba0dc4002930d0d8e00540c2817502ee038c02f85bf0b8a064c219405f88563ce200ac0bf00020014363817f00be112c22880612406025429c8014812b038c49e809480c317dc98b405f92ba0dc400bc4e517be1baa00ac5370eb1000e11d82ae800302fc00280e7088e111421e930d0d8e064c00a80050d8e4c3405f843d088a039c0c984470882000c48e924302fe053c0a6814b02aa0dc444a8915002e045402f8df71a5e37a467b80cb0001017e0bd815506e2490c986806100bd0456986937105c222a41c6405f97b224743ae805f173901865ec891d24864c34979829908aa17e4875824d0cca0444107857110d207543cc805f880a15b41ed8a78802f02fc002814b02aa0dc40a6817f0d8e10f422280e702c224f493d8141204611a4332866d05860bda001c0bf01ce111c222843d000a4c343638193000600560c2817501ea05541b88432800705fc00286c7261a13bc05f843d088a039c0c99243088e11040a5815506e214e40cc8003002e058408a805f002a33bc0658d2880bf349c0658cec802b018402f8015019633cc67d84a70d761f9c27b8b34802b34cc66e8d2312021aec11690dd002a286a08acd1f0196339a00bc6c702f60b7c49e82fd17be408a001c0bf000a052c0aa83710d8e4c34220843d088a111c92185390332039c0c988d90006058408a8de51b0e37cc4838016833304b42e3419383ea08d45c48f29054a066491741159232045446c80011b0a005c6f340018326005c00083db1c2d064e6738d911b0200d420741159a66349c68f8d2b03d6005a001d24301ce4c34363817b028245cc49e8bc3055e11a46b482c31176064a000c11500021c5c39d8003216105569868f2526961aac5ce413b8ce62c32067d30d051502fe002829f017e05fc09d8174817f18b45b68155017e060422981751e020dcc5dc835b019e36b45d4831700ee2a42067c8170a763934760830d1b4502fe31688e104f22ee412c80bf0e761cdc3ad82571b1a04b41fb8dd7019e0ba48758f28819f372c5d381e1019d095e09b819082ab18b49868373177205540c08453018e05d4780835b0a7214dc5ca8bc11b92362c708836703c2005c253807704fe2bfa0aacbb90c5a2db498688e102aa14e412b93b511ba07a429b8d2d1b16096405f80cf025a1cec11083f71e52375212bc5371a5a372412c81e1044e033a0aac62d16da13942eb842b0a7205541748257178105560aa853721f2089c6e44155a46a055214fc29f02ea175409dc13b01ea2fac1b945d5888e06122e3c1391b09134e01d80391b890bf607280970b8e0bf214fc17f088a10f42208005053e052c1b9813f17d50c360f08016853f0dcc986817b05170394006827188d22962089cd5b1b8a371c2698d80801b03943638095119e0ffc22a85f9010a199433685d90ae2383417f4005800a254c23d800d06e2267a006c00512a611ec006817701ca0dcc1868a58800b044c0028183001a05d40bb813b04e20a2c4ae845b053e1c3225dc0cd170d10ce2ce8f38853f038c318829f053a1902145c1751dfe04ec22087c1133e4a841b882ed0db22e5c31b88c91b7509c600684ef000a05d4089817701c604ec0c1827112ba203414f870c84e30ea44cf411389de00140068373027a0ddc0c1817705da1c34138861f097618b447084330baa044c13c80bf0e7e1cdc3c8875b0516018c0ed81911bad175612b88788867239421944bb81ca11bc52c445b986e14ec66440759b5a36345d48e131c1203cc134910500e90016006800503110c36237870c81bf363c70a8e0b094e125c8f6409d80764102002c00d02ee06149ad844708ae113c4ae800506e2031406f8eff05ea07bc07c893d24f60a9404e8f1481f319bc33c4005801a0614223895d018a05dc06f817506e604fc002845b016d0016277800d030a) (ReplayFast.packedGroup 6 0xb6c1f08c1703fe187c04d85d30b82462c1238259218202bc08f80ac84b303742178341001e00ec33885c90cf619dc33482eb081e32b421e82592082308a1b6c5c90b8216840f882f98a92166c17c85c90b8218f432541f1801e0e3c2a6854b03e205c4224846d08820d641aa836d037615fc460857d232a060c023444b88961c322bec42f097511b637086710b921704324842125b61c320f8c54b013610bc21084d509d205c40f888ef06da1074084843f0b8e11a4236848d058a15f22e3d1b317b5152e2e485c10a96168632385a08a9717242e085490b36192c2208171089215242cd83410b9217043258af103f2075c8c3861f001e00ec2178b5b18fa3efc4224431a37a0dc428a40ff883e003c1c7879b0862152c46980fe881f103c5e58c428b7f00740b945a1801e0e3c2d0857126390fde32283f6821319f41728cc1021115c62a484890ae11176860845c867b0cf461645b788660b8a2ccc175001e0e3c2a4879b0a96328c1d38ae48ae315248d4456d8606060c04f45658aca327a2b4c40d062e26322b2c00f19ae2ec44428c528257125c00740a78256029a2a5c00f1892154c651439b873607ac0ef8c5a873732240ee8c6881ff003c6518ba5182a0f541cd40ad815a059c07f4537801e0e3c2a48b73156114b68de816d0a2b25040078ca719b62ed44428c5689df329c5fa82c718ad02a65d98bf318aa31a4054822b21ce2f9a269c00f007630d44a18c868977003c01d84ba897b089c1158b9a82b715342a5851102b605ca095c01902560272033c6710cf619dc2a686692152019a25dd041086b04bc09a8be2879f174c2e08249001e0e3c1e7409d813a003a01fc00f071e17442e0843521e611a401f8317045a078c8cd898c895b011c3ce8b5a807f10bc01f8f390a76301a246c01909190416217800f007600648d990f308d203bc08287470e861dbc25681e30f6112b63c3871e82132f6c6088423021112368d9856721e5042644e810888db00648d9872b21e501e6217812d00ba31446698c09197e01e43a990e88597307c5a382cb10e9107e4a0841f001d11a629d8c4e88af14e46694451801e2e9462488831945113e2998c9e889719c433d867d0cd2144429084f28893006461180d5173111164a7816702e91086007838f0ba2170421043d1801e47641e88c18887f472c5cc443d977a14ec5e744338a9a431a06ec019186603746114431826e30aa20ec41d0ad20784622412d826e04b2023c04d008e2f32217c3d3001d0d0609b83408847003c1c78b7888431b84537441f983e30ac5cc8885187904e609c8137184d10762b48c6c825b04b45fc440f83c2076c62044038aca24321ffc30b0b390f3e5b98fbf10e90be62e485c105f2191a095c3cf184e04ac5fc43cf825204d45fe42f992d6192a16fc6b5042e12b4796427185be2d2a11dc8bf079e4792109c23b05f1009e23682708043009c010802504261f221fec2452666092a0cec67f090e06747c943f98d6a100a1fbd31d1eea0b521e0c9bf04fa285a132c60904c90eee1e683d31d7107960f581e51c7106760ce92ac871b1ad4130435b871a0d6a1dbc61f1c0a21146128c230c5d096612c8fd8875700c424393a8874b262c28b8982871b14cc2988df480af17ec02b4363835217a4119435b9d4614ec6fc431984f618aa186c36706324d9217fc47f0a2a16da17ec6c10c12080c7c342fb97a626ca16fc9b7141a2d244558aa48573177437942af8a86181c40341d18d664a848fb83c103a10a7e342932c85171a145408691171908c62f1827d040608c2143c54316a50a16103836721a109fe2178b7084f3178440341b98b3206e2133c69f0d4e2a9a12dc68f0d0a2a6a0e9c6b3097a074a12bcf4f212d090e34882fa847749d417f42158b0641e20afc15f22820ae20fdc6930111072e30586b30b3248dc1ef921883830a5c063931303963c5c5a241bd9f9e1b542f6887483730eec950419986ce22c441241939126100a0bac00f071e231a092c1250a0a2c0a0b2c165099240a20b2d3611655055604a812682832a6c2628a90824f2b142648ad4824b2b9c5934115822a132425f8a5c822b291c2628a508227227c6d740f7910e02da074c3e32039038e046809119c5037e6d785331b79034604883a4819f0aac17140bf926e48da05bce2b0a623882059c1330209025626284bf159d01d631983b680cb1b2c1fe848d16d10006000880300ca003c1c786690b821bac5d5801d02ea05dc04a80b31f021db4181810d042a01d4007838f0baa2522059c80d218230d460d8bd1003204dc1434095976e02ac61a876d060600648c68137032203ac60481c10eb61ecc65f407599a214e461c40658fd20002030c6870b06180440c90bd10ae0c04407913106e5005e81f830b275e0dca00ac30b26161672009c3730c720dd2002cdf10a763a52001c69105521072000c0050002000c009817708f64c348b98175002e005405a85f9119e017c29983df00e9005e0ba847b261a005498691731d760f4c0ba80e5016a17e48758869119e0ffc02f8111010a0f7c7688da7005603ac0dc8ec31fce22d42538b3a8027000c000800502ee14b40ba847b261a254c0098371002e005600a93712635005e0ba84550bf21994336805f05f1004e0ba847b261a2dac0938013002a4dc403081110056)) (q (ReplayFast.packedGroup 6 0x9c008403f800e05b401f40278c860272004c0090046001c00e85c10cd2009c287816d02de1b948da870b0a9a027c0db808526f5027e007838f0afe24ac22782272381009e00480070a9219a42cd816f1f8900260048007003a05bc013809f237a0dca04fc5d30b82092c06e85330ac9009e004803f0136009a01fc67d0cd219ec00e8671000e058c27981750a21009e003816f05f100260b68007801216fc0038239004e00241b780d0804f0dac003401199b214cc61f4009800e0074338867b0cfa1704334817102ce13cc00480110c8610a43728510802300748da40098a9a428c004867d05ce004424a82d5187a2fcc60e80190acd00462a690a306e20962004c42d2369001e007803b0ba6170401f80ff004e092c22480ad01ba24ac22884bd10ea00241ea824f0212154c30f8b9b17ba0a34097878d000e464a004c4bd001e31545f98bb321420784004812f0e6a0e5c008402781fe0074338867b0ba619f4334816709e6009c04f80ac804f19f4334867b003a19c40b384f3007e009c2e485c1020a1924214870b0a2104162e985c101fe091c00e85c90ba2041487f842907be430422f4105804e03fc2e985c1048e007433885c90e061c34287845c81ff174400e867b25c600fc01386e101fe2c7c28840ff8ce2172404ec7030e1900fe013801d013600fc04e8372813f008c7d68510813b152416d83e1237d00fe013809b003a174433d92e30841009e00e85c90b82009c01f85a10a92047c2cd403f807e05c4224800f007630fc66d8bf5079e0f541278a6b18d6012c3df403f803a009c2e8867b0cfa25ac578886503f24b8c0b885d30b8209242e486710df633647ba8fbf0749009e66c8ccf0a6a30fa00ec01d007e10b422083cb095a009c07f816d02de058c09c81050c86056c427822100460a3c22584cf013e10141cd805d105602745cc415b804e03fc0b7867d05c2433a082c42d0a2a432434d81f081ff009c00e803f085a11041e584ad22c246ac07f836f0c86125416a8c3d1912315400c81e3097503fe0138375004e00748d5817101a330fc6458c5717ea0e545da4027803a00fc216836b06e214b4013409f8ba2174c04f4027803a0dc401f836b008e10b422083cb095a0344013815a81a310b42a690a304b214f45fb8105187d011e2e08669008d00fe00e867d0b821524334822b100600fc01186e5109e2b7c13f82e11f8a433c33e82e1001e0e3c0fe849501a20b5420f8599199a322462a8bf31766006421a81e3081a08b4004882a807f08ac401801d04fe08ec054816d02c600fc864884f021e1a6c14d8771001e0e3c22983e8807f003c1c7801d0456200c13f80a91296058c0b6823b1282107c33e82e1007e328c0f280fe807f10fc01f8cac815308ec05480d1a2c2059c8d58495001e0e3c0688971195a0c5c2468b47146509fe115801d047609fc0b6843084ff0dc42e485c10c8a096418590c884b3336c007838f0cfa15245b982e709de29a2115c01d047205bc2e4867d0b8208ac172823b06de0fda11dc54915be45f2115c36b003903468798c10808f0dc4372401d803a0344011816d02de058c287825904561104217823b0272111c224800f007615343b88047021a06ec460904101b908ee3348449004646f44958451097a3f14223810917aa1ce45d9422b900617042248023001e00ec1c785c90a9a192413f82cb1e5206ec15e810d02721d543b891bb12e210fc084845304562d6c11d8c6c859717042e486490cfa24ac2cc82e1083a12f479c810915c509fe2e085c90c92003c8de892b0b3212f40848caf199a2ecc2b48c1c84b300740b780d10cd215247e2859a844f12f4084c54910ea461449989c881a30344084837283e3111c3b84109803a03440b6810903e211248de80dd125631642208c17085e02741d4812c83e317042e486490ce245f495c870c821315242cd8109023f25ac31e410986e615242e085d302da092c2a68fb702c6174416d83e1182e047c084856d0259047e2a68fb7023e308c0f08c1e823f11a40f0853b18e904262178449001e00ec38f872512e210fc5d783d0813f0c0c223809e81bb174c2e08247001e0e3c16540d182de0072056c67d0a9a16dc0dd40a9888a05ca00ec1f1001e19f42a4854d0cd20d040548023003a0b8c0dd8495083a3f142cd80d105aa00645f983d309362274468401d8152008c1a081f106da003c01d85c90ba619a40568433003a11042178c171f8a111c06882750032268c820401d83e202a4011836d015a143c2e485c1085e1924068801d086617242e985490a9a05cc860827524ea268c8dc810481a3108c2b88c3c815b17242a4809b1072166a054c1f106e602b41a081f1001e0e3c2e485d30cfa17042a4854d01a2059c4a78445049611242028441088e10cc60b82e712561144961827524ea268c054827f12360b543a7833b10e90346056834103e20db40b980dd088210a42178c17089603442199171044202ac15e8c01236e04146158bdb067a3042068c61f0ba6170412390c10b86268c0828c23182230b40688bbc820b0d04007803b0032410206ec36d0b8217240568649015f14ac38640ad86820db40f8800f071e19f404d842f01ba111405682e32316125420e8109020a473c23485c721e6089c0778be1113a1bba056c30b03e205cc2a4859b06da) (ReplayFast.packedGroup 6 0x2994540816107da17ac404804714ba3bd44f34161828605840d881810e122a020c0c0b914ca0604289814309f63e6c7848fc913ce06160e98a728303050c05c8a65116605840d887091502145c78481c113cd058605c8a6509f61b3c30f832f0e1a21047d491830a4e297205cc15101723bc452e40b989420452054c3870151016e02d8d41017236c40c08e8b0a66378a05cc05b1a8206147428de302c2342c06980b91b3604a407984431d02116487441858a76378a0b0c1e11bc6061402d8d4102c21d4c3e581bb088607c473e41618172366c6f18813144605846b741e18172366c02d88fb1a81061629d8e848173378c02d8d41030614cc745405b80b636c46f181e102ce342c04581370175016e02d8143017239dc0c2825d1cb60bb41bc405b9bc61b7402d8d9b02521cdc3ad911080b7016c6f186dd0e6e1d6c06682ed03f9016e6f186dd0e6e1d6c1138de3019a1b7472d822b1c6e1cec11787370eb61b7c11a8217057a429402d816d03c108d60a180b905ae3ce40c2422f8e6e1d6c1178de28457378c36e87370eb60334115822f93a235ba115cde30dba1cdc3ad80cd042e0b64113d24b1cd9085e6f18f390612366a0fece6d026a06420b0c1611b6107ce09b903083e309a474041e587ce07ca0a4c1490149078629c8e8883a347d401791888377109c95e41b79a3614cc67e41538576054c7fe41758ffe1fb43ee9393058e1bda0adc5eb02d61b6a09dc5810af22aca09cc5ed01fe493c117405180a23faa096d0eb0bf24812095c127098a2b3a02ad2a100aa074208fc5410b06122a084c65d04f104162c1913481ff17b436a40eb8d6647da018c3fb1e9600c206ed2f1031103460e98b0880e31b340a7834906563c44196837506ee19d433f82bb115e01c40b940af8c022312056c68f0d1a2c5a003c00705bd0086003802080cb001c03240a9800e0b4a03ac00700e9029e0038216813f001c1c24097800e025a04ec0070469026e0038f1480ff001c1364079800e47ba038c00705a101be00385d880db001c340406b9e9e1f32033c6850d1e2cb202fd03b0511017634f86bc80a70c2c067404f91260fe2001c3370005011e3048284808b1824186403f89ee201200cc0850031009e2808f571f6a19441f6865925b21382011c6930a49006e00d92d2803b01b4414401b8b6216ba00cc07f081100461e688b4801f17b41a2400983c620fa003c007001e0e3c2a4854d001201bc02980550fd6004461a8f5d187a24b464081b70046251c283894511ad004629c801d00130044095800f071e001c004803f111a15c2008c00f071e001c0048405007e45e45cf80270a9a30d400c81370a6633442208cbf009a004424d8bef128a3e043b6830301d604340dd80788023001c00785710b9e190c0f48c768013152401f801b008a002428184f9008e0044583857b1611004600d885b00890026003800f0a92002427b80470fd20042023c85b16cd011600386f88037001c01f9179001e19c433d85c1186a14cc6688441003601140118047097e126c264839917de2cf402f84b8808f003c0039179186a14cc6688441197e0df4026813700322e7c1ea803b071e15342b8864318ee07a403487b7073e2d7c0dd8433057a467c2694045800e30d4299800f008a13241cc8b75205e1fa45aa4045801e001c01f9179186a14cc6688441197e0df4026813700322e7c1ea803b0ae2190c63b81e900d21f443db839f008a12843f2857b0765011601f800f000e45e461a853319a2110465f837d07aa013400c813700762e7c2b8864318ee07a403487b7073e15440b291911dce1fa409d401b800e15248bc8c350a6633442208cbf009a04dc00c8b9f001e0f5401d86710cf6006c00483a702aa190c24d84c9097231dc5f7859703d23ce462882bd237a134a01fc027000e115c61e4027800e003c1c785490b362234003802701361b8a013c00722f100764ab87eb00aa014c02880070a92334c6338cbf14e2100a00dc549074e2b948c28aea80232ce42bd8ad8801315248d34007800e014c3f5806f0a9a002401181b717ee01541e5805100ba01b4035804500e2003c01d812d004e1b84287801b008d002600380110012009c00e8643015d007600e800700a204b43f5805507960174029804500de003c01d85d30b8215348db803f02da092c0db8047a082107a01fc007002214ac00e8027000e00440048051025a1c3401f894d129d00fe00380530fd646dc02a83cb00a20174036806b008a01bc038800f00760e3c2e885d302e610a4820801b04420eda013c00712ae1fac02a805300a215246078b851196331200ec00700de05c4033801d06de014c3f58bf700a204b402a83cb00ba0114007803b071e174c2e08249208215fa00ec00700a61fac037806700aa14da004c5c10b92001c3f580090c9245f41b88f5a80130074003917d00221fac02a83cb00d6014c022804f00a201bc2e9867d0012454c194802706e20a941cd80a9044205b4053402780a204b43f58055079601740298045001e00ec8db904106850076003917d0fd60dbc23640118fd6015402980510ce219ec2a486ff0946245c485890d0af647047ae400992ae1fac02a80510a922444498893f230a10ea003c67d003a001c004816f02c60044011884f008e0b8498d4011803a19c400485c9007e)))) (q (q (ReplayFast.packedGroup 6 0xac2171c603040e047a16ac70705a90b7e2a0839910da16f216ac365207a420a125c5290789042616f810904962abc54d81d50dda0b6c16a8a8a85b7145c7878ab28497042402382df03aa18041b285f905520b8c28b82db07da178427c846303fa3d9c407841926b22174050827b04960804403865d0cae006a16dc51705520b6c34b847d050e1bb4172836705aa2bb488789f685cb1bb4137814305ca06740aa42e586ca143c93442db8dda0b6a171c0d10dda12fc0ce8b348213042416fc6ed0255042626480d102121a1c0ea85830bba18041b285b30a2e215c29f8ee9101e0e3c2ab91350342003c28783228213132406881d50c021bb42d988570212203c89a82db801e0b5628782b0821313240688a9510ae1a7c0ea86010dda292c244868b0552443c28b8a01040e0ac427a850f00360424007424d84720b020f6ce0d03da09320eac1d506ca1c2c97f42c18d6a029a15ac4c90dea12fc59a41d5a2d6423c0cec2b112a2059c0ce8f5125e612dc48f867f056a0a648ab81d4833b053409186b5261e17e4335819d06e241fa158c365000211540f0c66b0cca0782095c3650a1a3bcc000400f801e45ac569400f801e27c49c4812a801f003c1588acf0b062b22007c2b10c020b0416a8a8506ce0b6c1ab835315a2003c4ce42db85820aac16a8a8506ce0ac430f8acf0d3e45a442a8ac924aa21ca16ac34d05832b3c1588a3d05b60b54542861f0d3e45a4345861b0502215c1608ee9159249542ab42d585620c844ce85e304fa104434f8ace85632b341588acb05aa4dbc3858a3d159e1a2c278835d264e27c47e280d10c0e199456492170af62b4c28b883506020dd216dc3671f322a1216acacf159a0b54569815505622b2c3028ad10d0a1a8497380d1101a145c2d990551dc6214c0a187190da2415c4ce8f11150a39bc19b8a3c85ab1c24356815485632b3416b8acf05b62b4c34f812b147a3e8c4f88f9905aa2a141588199133a0cdc980870b15a10b6e99b812a85af39bc0aa42d58a260f12168c143262104e619c820502710416091908881a30b5c1ae82d5002f03447cc80171525034606881051621034606886fc820b03449868b0b161a2c1c2c185dd0d0e3e6454986c511d61a7c1708a4905520b4442b88551dd2203c19891290aae44d49ab837f034e119c23284d11199034606889a9020a2c2c14e82d70e160dda082c2d705be2c44586850f158e0b4442b880f020a2c1a168cf99152645a440c836705b508f62ee82e081a30b5c16f8b11161a08f4585860105a229241718857101e143c563913526b2034413e89fe85c74e3c7378af885a31a7c7cc8a9305520cd486689ff05a2034440c850f10ae228456342e18b061a1c300869f05560ffc35781a1103214c415c423d84420b5c58682df16221a7c7cc8a9326de1c2c5248b0705520cd40d490cd1c8e27fc89e823c85bf4c1416bcf9905ae2a4a16dc9ff05a3146416842d7802e0b568b58b1081a315dc2c090ef1611005e58780d113fe005c16a8058802f2c3c06889ff115626a43768333066e005c52440d1961e034419c83371352292418592f281a3034416acb0f0bca2c1a068cb0f02f2034434c82d085a71a4434c40d18c0a0342168d38915f10b2e30493a285630cd40cc40518d460582010c051004100c60288030833b01440ce429b80a20eaa0e0c05103810a56028932a851b0144158400180a20002144c05108e90a160288a5884ff01445c8427980a210da0aec05102b909b6028881484d301441d7425980a21002127c0510f81092602887b4847701443d2423980a2121a11ac051052908be028829a845701442ed422780a23caa043c051010d085e6c9853b1b4901be306806e83f718044b941cd8bba1732028c1cd0a5201420f8c2a9008907360e688f7098a23a20e6c4c9097e245a030c5dd00c106ee1aa83fe827704ec0e4414180ee05020c2d1332346011a0c0c57903f5058627d82fe80cb1a5c82640218bea1b2c0108064817315540364047817229940c0816114fe011c05c8a6507da4dd4521418194a213dc23e818503762a0428b8833030106ee0238700830b294427b847d0a26138438d831b0303058453f80471f3228dc1a5836713ce13c49ba81b1148606ec536416182c202e4532416183023e6451b818513ce0d9c3048160830b07345218f99146e13ec28b9049130e0ce484f88411db23f240c241cd9f3228dc28b8047039a1cc40138f5706ce06c47e489e70c3229ca0ddc5171e1e2942023c1bb008e3be451b41bb9e8a011e02380b91f422992023c0b914ca06ec52183ed008e29fc383870b150206c40fe81f114d907f628b87ef10ae0e8427041f18a82011c53f870715021c2c0d8860108c6178405c8a6507da1b0c7b3880f20564d2489f8629040221bc4c341bb808e29fc459850f03760ccc81186650cd61c1c00081e182464c3a0ddc04714fe02e453281e10a2e06ea0f0c04714fe143c459870706ba00042948ea883771c1c5404047808e06068b58a80808f011c19c8987017229940c0906913ce0d9c0b0c51702c10606304906913cd058605c8a65118a2942023d16b0172299427d86cf15021c3428b8047148611ac1f9816113ce01641b380450b560d2c330883282c302e45328a810a2e073414b93a5228e22940df856f075a15ac53940478172) (q (ReplayFast.packedGroup 6 0x2265948f990186015405a83592092282492b808904f601f602b808500fa09fa044cf99153e295419b8b2d0b06235202ac023014a028c1908a9e804702940118153069e084400380d709fa0fb423e80890aee489c1598ffd0286055c93b87ef025a3fe42fa805516de2e2a011c0a5000e035c0518ac30ab2035c913847d09fa029400380a3158604b493b814306b20e6434a849f00461f547b387c51092041c828402389fa008a096c3990d2a1fbc3f6871b1dd21f744259051093e041e163815a81af028c54783210149028e0528089244e1a5426a81070a9e04b442080a315a6001c57b92a5066e1b6a051c12d10821f6c3e98089020e154c91381a70a9e00e415480a504420fb412a819d09fa424c37b8133082a035c16383db02621c7c39291d90146023c18e4131800e25ba096c089020e154c91381a30a9e00e405282211f5204b41f68131120607140ce8501066e09541218edb109205140a38481048d07160988903244e02240528107025a3c6c2a981a30a9e00e415482210d2a15043618209038a1ca4240848309ba135c0ce83ed05520cdc12a83251092082c123cf670e26105420d872f01ae028a0e2c90307da3ea432c819d0a0209542738849028a051c7b3841508360f6406b81c523b108260988903244e02240528107025a0fb47d485530346153c01c82a904421a542a086c308fe0674394850104aa12a42738849070205140a38f670e26105420d872f01ae47620e2c72f0f721c4c1c08561076904c691380890552041c2a78553025a3ea43ff86950a821b0c23e8729026213f41f686b70a6210547b3884904aa2e32098c007014904b615486950a821b0c569847d0e521adc57a4107a44e0aa4052869509aa041c2d68207025a2b4c4fd800715ee4a9419b86db108e1e5497a82c8825b091c7d481070412082c2dd85ad244e0aa434a803f120623fc0ce8501066e095442488471dd21e542ad82cf05920e44098812d01e303c407784e6825b1c548ea4107a44e04b423e800f020e21041484107825a11f400785e707da23fc48184830902489c15480890d2a15043618f1b1f06067428083370e7a1b6c1928847028e1e5438282cf03d604c408387410ee61c3c393855f04be0712096d22705521a542a086c3048e04b43944247814a489c3fe8841048e4144148c19d04ab140419b815a848f2b4c0ca800715ed065615483371fa104b691380a5011204b434e80890a821b0c1f685e71f0615740ca803f033b075459741958bce1b0c2a083ed1f0617f49138fa9055202242bb86950a020cdc0ad84e70caa21244238145028e3ba43ca90510ab60b3c164890316460e4409881070ae61d040df81950e1d04b6154869509aa2b4c0038af70bca4a9419b86db108e1e5415640a58112489c34a85410d863e64061847d033a239c47189a5151e17a40d482a9066a081412382af1fda162c11981e904ee04b405281030e5e0b3c2d187770f2e1e4c0a28ee91e361ca42ad913307261c4c393825505210abe19a82a9035211f434a877f0f2a2184156c2c90d722bd213bc205066a0aa40d485e908fa1a54391872f04ee0a1c119877f0f2a218416486b913550a462b181c4850f04b40524277840a0cd415481a90bd21a542d18837028e0292123c58915e904b619a808d07e204b20cecf99018602249138577033a06e483d8b7e837312fc4de419d8bce06a401f408981122b4c0ce85dd244e1a540dc87fd108241e44d2800725922bda0dcc089244e06e47cc8a8e83732b4c23e86950a821b0c154872915ea1a843518aef04962b5a044c089033a489c0ea8b2f0a020f1c4d983ed0c3e0c848348a9f14120cdc92b82070e390676913819d1652003c13b8b2f0a020f1c4d981b9066e2a7c1488346837314041e389b306b20a742fa85e70d2a1b6c4248ee924ce06841238823268608040588a09055e2c8c0dc827e84ef06740eacf99000e030a0cec08909922bd2044d2270d2a0fb427e844d0a620222099c1330ded04b623e82050552168c19287a90f563ba438d8ee5093a139a095d1a313ed02ae344868b0d0e292a029c4fb0da100a64f784c913d9009623f851b050d001e09591a300520d942fc842b033a014c0b6820f0d8e0c2c0aa86b5058208e4012828f260e001c1e281ec80530d940ea812b0bf210ac16a805302c60ab427a92e50bc204b413b82e308c6068405584c9005109364108054825b075430086c10bc217e41b2812b0856014c0b6820f09ea4b9436382b901a20fb4231900d03fa203c314827b025a0094100902b049a2bea15cc2b9025617e4215805302c60ab40b692e503aa0d9425f904705be132416d86f506ce287216fce6f16610ae60ea86010bc204ac972861f06ca1a4c1cc8463097e0b8413b886b03420ae42bb803f2599083e1079278849318843ef86f680a704ac1b280528157034454f8b2d0d860fb416f4029807e2d92012c029004a02ac12442e385aa25a20cec12b11e204ac2fc842b03660d940b68299048904ae19081098256042416a819d05631324158412b85aa04240ce812b16c90ac6068850d165a3bcc2628b04833b0b5408482b1165a13140ce8b0485bf17842c182e314120a3c9a1906b0342028483842b18562143c27a84c90d860b5408481d515822bd42f083ed08c641a45158603040e0b7c5bb42b185aa) (ReplayFast.packedGroup 6 0xe45ff803717ca03b401a80550092110c5e380cb011601a201bc0550086323c01c8bff006e01f464c838319260f3402f87d118521d5c511806280fb14e4614403780aa00e45ff84a5094e32742208c92806b010c6478055006e2f9401a8ba301ca109c2a182cd07c600e45ff9233013203a489d8c93044e1ac465084a718fe1aec48940698a8e1514388405f8a8a150c25383b2808715142a0804307a6028c1ce8be500be010c0518be50a8a15041e9839f092e3264614803917fe058c60980f30a860044649844308822f1c64e84a52185018e0b18c1280bf3254206840b174605b464c404398521edc3a5803917fe010c5f280ed093648b2021c03b0f7a30a40218c131852058c29c8c9880871d3401c8bff0092151c2a28a2301e6045c253870f193a324c0488453178d00e601c8c5d013604f402181df03b63284637824f00ab325429d8c288087018c5f2803700be323c04d813d0072317402580550a8e15142a181c30ef61de43e8807d03ee02746378043192a0f5c39080c907ba01a2021c3e301ce010a04ec09b00fa07dc2a38543007231740e187730eb6018c5f2803700be323c0258055248232541f18043185203945128ba280fb151c2a1803918ba070c3ba876b00be323c04d813d0a82311c0d6822100fa0f5c1ed8c951942093c0ff8c6f0c2e08a45d1407d8a8e150c01c8c5d03861dd43b58541188e06b404d80630ef61fd43bc8be5006e017c647813d0096015439080c904da32842c8828300f9018e04d803918ba151c2a1854101ea3ce488382bd188e076486c405f813600e462e805f17ca03d404e81d9220e311a02fc3d3191a00e462e80550a8e150c24d805f0f861edc3bc874b038e09745e3817d00c5026e01c8c5d0a8e150c63f81dd03861dd43dd809f17ca026c64780a387a6017a04dcc7f007231740ee85470a86070c3ba876b013e2f940518c47019e1dec3fa809b03a23282051c5470a820b140d7409f98fe151c2a1803918ba07740e1877b0fea026c6508b8f013a323c79c83e50b3a02a40fc912e813b151c2a1803918ba070c3ba87bb0ee6012c02a85450a8200ec1e98717073e125c64c816d1852034c5d1409b8a86150435d81eb07b6164a034c3b1192500e61768c7f00aa150c2a0803919421aec0f583db0b261fd43d1830680bf15142a0849b073d00e61768c7f05e60bc45c785470a82026c02f82f305e22e3c335809d013e00e4637809b05da31fc61480d900d20e1c647409d807231bc04d82ed18fe01542a28543094212bc649804d079a0ecc3e787c70f423c8415e8f3917ca165461440398246026c1768c7f05e60bc45c785470a8200e402fc06d014e155479c8c4717ca0b1402f81ae80730bcc1788b8f0cd603f404e8039013f324c1f08388813b027464a80db18510276064811b03c900e61e6804d01360bb463f8055171e151c2a08069191e027c2ce8c471e7200e45f2871f058a2422034c3cd009a01542a285430a8200ec8e980690f3e1f443db83b3073e130424d830518162f9204dc2ed18fe2e3c04d81e303ce03f46238c6f032e09ac0918f29013a09641c5409b971e07740f18c5d188e0bc417980b880fb31bc1b88ca480c7438c60940558a8e150c0318c29025e04d40948be518fe2ffc1768f3918ba435c2a38541057a0b640d78c46803f3e6400f40318d9a026c10d821d029e11ac30785f30a5208e448280311aae0aec0908f8509324b0a00fc055003e4c9403e8b950a52028a03ec07d1271028e23583f30be624146ab925906b502260d485411fa20f1c39686b90e5101067cc8abc803f3e6400f808909922b0200fc089003e1324540401f8146022423e88890a821b0c154801f13aa2ae44ad85e9066a08140528b8b09fe1b6c1e3820d0e5a06544248847072e07ac39487810f2a1ae42c589ab059d007e05183150112222402a8405014a24e42ee82a909ee007c4ed86db10823c6c020814312a206e200fc4f7003e1dfc3c087c5109208547d88b8c803f035c78d9133040a06a42ee8363003e162c0d5828681af08140d485dd05521ff43be87931fa220f483c858b059e25bc2c28587020609da052c08900aa0aa4051847d1112150436180a50e521a74044805509ee143c051939506ba19ac33680d703520cd472182e922be0bda06bc9d90d461a844de9157139d02963fe877d0a1e17dc0528335040a3b941b1838f01424d4a052c4c913b1028e02a80890146029440780d70296001c5c59049145a180c1ac85dd177e09ec3138577049a2dba06bc00701ae14a45a884c11719035e05a835901b90296044800709ee0d6402a904915060aa405a85fb08fa22242a086c30fbe1fbc3b2869d014a05cc0808f39097e127c5a8838f0a524b040c3923a814b208400383590286052c8c184e316a2144c1e28123053600bc78c81ed04d1028e02a8089014629f4824835913d602944248666814b180c04484ff00aa02d44448ee9014a499c9598f60814b160c02340a3811213fc2f28055016a222415483370db6210478d80410286028c1ac81731e7212fc9888b4a814702242f282a9066e222427f86db10823c6c0208143108e1e543ee8849101e015405a847d06b205cc08080a280834a1402040a38bf6127c167838f0aa60684960824508c20c62044c19d1f32030c02a808900fb02d414e835900f9))) (q (q (ReplayFast.packedGroup 6 0x2a544c780290bce0bf2051c6c1007e179c05189750c123b7c1a840a3866a0bf44ef409f80ca3c14068409b802e001c34f8fb510ae3ba454a8017042a263a047c08f1cde468c003815508c6178400b8357047a3c14185869f0dda0dcc13d84cd03f5023e78291a326de005c003808f0992003c27c83ed1cde2bfc80686050c22074c58e408fa6de005c06884c11cde2cca034c4c91531006e32e865f0035008e10282a90a821a2c34f86c1125e451440884dd1ec9001e00393051f32008c03280c280ab25445a54023a60a005c9b7802309922ca2011d36f06ae4c140118f99002e001c04784c909aa0154231901707da1b0c2f08a9f13662c6c102811f0bfa01a2047c017260a0ac2034c30b0aea1672032c4c9002d01562f085430b0217fc2648863153e26cc068881f0d8a081457e403f90ea0cd4525403b9532293c19a89ac80473e64011803b152e0d84383800706ba290405c8a888077008c4b280168047005c9828023234613240ea40239e0a4c14570800f06ba008c73780690001007e1658a0e802f005c96e8017007e1c1c0514017807e1c2c0d887072172005c00f803b00aa001c1ae8367137e285c2f1808f15ba118c9c48b350a321a9c9c781fb10ae215413d880f06e644d41858577008e43bc1548b5900ca0342047c03b002e007c02a8367142e001c4df835d1242249401f87070a1e468c8118001008e2d547d18f791ee640245ac403b803e005c7cc803b011e2a2c0aa8367271227da047c03f06ba1c1c287902303c2000201dc03f0e1606c400f8601002e1c1c85c85e108c60fb427c81fd1ece203c89f913526b207a401d808f04a6088c8a5403b89f20fb40fe85e10c0240ac4038b170cae3d3200fc03f0e1606c43838b65003e2bd4596803b16ed024e0a1895080772d9427c83ed08c63c3c0c0818e802f00fc38390b91f321c2c0d8801715822d9400389d9003e2bd45968b9507da08142f1803b1706150c2ff9229144220740a193591dea21c201dd07b1f1a15dc0df87851f4628aa00fc03f0e0e468c00f8b76802f3e6401f870b036200ec049805515ba001c1ae91a3137e005c0238b55066a21f44e384930191024e003803f0e1606c428b87cd10ae203c774834b0e361804049847d09ee13842d5809b0c4e1894230809f1516468c41d409f807e09bc0a1870b0362145c3e688530f4e027c02391330165027e01f870b0362468c4d0815504fa3bd4095409b813600fc049870b03621c1c1ae80bd1516027c28784a1000102f601f870b0362180427b851706961c6c23e84e10b561f3442b880f0c5200fc38581b108ce11843e688530f4e14ec6ed80b32266011c8d188db11be055445e85291bd502ce4d090f90a1e14a423d409b807e024c27b870b0362145c3e688530f4e18040f486230fee12fc1ed84cb01b2027c04d819110ee21ec7dd409f8aee2a9c83d813a813744cc023819123461d7c46d88df03e5024e01f870b0362145c3e689af10a61e9c54d8185001d00ee01f870b036218042f084630126145c1a5809b07da1bd427c84ab0e361f6401d83d5201a07f420c84e10fee203c050865d01a604dc9ac880704f607a410082230fca3c2c43d4093807e1c2c0d884630bc2001c1ae80930f9a12ac42b8577101e005c15a907b16b207345aa40938a26146459a80931eaa0f1411f40938c02215c407935927120f0203bcf550f9a1ba49c7823f0a260f1459a40559f322aba01fd375000e0d7403b803f207e011c0598055036217c47e2860f0cca4b5c04f80bd066a26844d78875012605d428b8022813f034456e89bf09222d5202ac00706ba40fc023803f00ee015404f89be80ab40fc023803f06ba027c1ae903f00ee4dd45b38f99000e26844d7887507da118c7878181006e144c28b90f9139618544218054819315dc96640bd86ba00da059c85122be0dea01fcf9915360d7455993751516001c4cb85ef073201dc55784fd07da1b3c01f81a9006e011c19f8225045a3ffc3d7909303621d143e982491f5203c4059407786ba3e6428690130dce171433584ed017a2a6c28e8076817b143480985c506ba1b9c33584ed000e02f44d7851d21ed02f6286835d209600da05cc09f10e902a6062829a814f172c99d40a5824218740ae82750962086411d40a38a1a0d74000409f866a00da04ec3130622021a04dc3ed09f2118c95581fc81331a942d24091827e4a02037c6c900dd022e386803680fb17a45bd4079866e00da026c9672081012e026804b1cc501a62878154807f179c01f40638156217202fc173129e05ea02ac04715820cd44ec4049a1de2732021c0b5048a1f8416e83e3045d00e634f836704ae4b2a01bc039006e37ea01ccff500aa351401c8d9f009235e402f804302323a7a021c4410085017e0248d790072367c26184c70335015602184471fe901266fd8043009236cc29c8eab02da34347fa80391b3e015425384411d3d01560698039124e367a024cdfb02c614e47554043808637ea01ccdfb0072010e2998eac806f034c01b8d0c807337ec7fa837502fe36cc74b8447026e351404880bd04ba0bb472f40379952036c06c80cd1d4e39cc6a28037218208dc1208078806f03346a280db1d4e10a4755852f088e3ab201ac4252201004601c8bff006e2f940768043191e01542a18011192600d49198ba2806b) (ReplayFast.packedGroup 6 0x2ec1b7836b003203141178008803300640c540e786de08ac071c46f01ed00660638018817702ec0b48ef681770dbc4a9407b8192264419b898080d70484064833501ad014e19c8b5c809b0a141bc40178c02005c9c7403d932e01f402340358fe62134029400d80d64eca005c50509f60342004d16b027a01ec4408375001a07bc00582c30c9e039c07b895d112e148c067840506aa05bc0b489c1036a229c08988991726002469c400da2d604f41ba82f5001a03dc4ae852302fe060c0678113080a05bc0b880e3114e270405d853b1a9d003617a916b027a0dd444092312202039c0758405054a075c0fa800d21fe00d443f803d036e05bc0b488a70316110c02583bb26aa38b46f78dd11aca4e14085403d888e11046a589c1077605bc4ac804c801b45ac09e837512a6111c291817f178200f41aa8f3913c2052c092800d0b02008a03ec31f10a60cdc85b8fd51dd9019e778801e804745ac03e8f9900ce1b04301827d0c3e04ac023818f032208c40ca8367226616e43d480230f1247fc85341959f3204a454d81950826007a0cac27d0c063e640948eef1092210476c8789031e064411886c10406092c09186b50392150c7e480230a2647fc9c3933f04c602a40df92868323063c3be878101f621247778128831f0cec19a8128825704f481f4067a2d601f413e81011f322b040958067037504ae8b5810100fa011c9288b7680cf019c0d0813880fb01f47cc802880fb45ac51581030c020ce4102812b10921e042f1818f008e1a4400181430d32007c091807d0311063e18583551dfa06ea095c1031dde011c1a68a05215a00a203ed16b145618040818f9900520ce42948523003e285c353882e80f30d54023401f82563e64553916b169e007c4558a0f03a62d0459e916b169e1a947cc8aa7003e04ac02c81b10c0222ac50785ed031e3f3c589918500fa21241f58513101e123c7d740598256007c8b58b4f1f322a9c4558a0f031e2cf47e7884910823ba476c805916823f2428981c080b30044877938b008d007e4dc916b003e016409e807880b33e64553916b169e04ac0c78b3d0bca01641398a0e831f3e64553812b066e0ce40c740799f322a9c09589b9003e0d6403c8046831f007c02340fb840e0d9c30488ac803f26e407d801e806706847a9401f83622c0409585df06a6064488b88491ece063c0198461167a0654093863f03423d041c79265166a45ac00f40338256177c580911710923d9c0cb8b3d0066049c0cac3991ea6105c0d092ba806702d47d6863f006606840ca41978256118c09385fb016a18fc96081a1167a06561c78f40831f04ac0d885df1602445c424880f03221a3c13d828f141e180c7b0862926b215dc23081270bf602d48168b3d25822cd48c28d57003e184c5a040fb937203ec0c78b0081f726e40c88b01053a17d41a9812b167a03ec0ca80b50aee049c3248f53034248d20cac0fb09b602d4093418f967a0d4c23081910256063c4248f67032a11ac093419587323d4c20b81a126b9064609585051601007e5a7851710823b647e48b411f32074c00f8aa6831f04ac9db8b00819b3dfc38c8052818b08d41bc407f819a01fc093851f031d01fe2628a8a8027458c009837302a21b2c3eb818b0c1e0084487934700fe03140cf80dc831f3b84066ca8722d62a3c28b8a87001e11f406684ff22d62a3c8138a8a830f145c27d859e830b0a5414e878e81170f0c3584007800e022a024c0070091017e003805e8303001c145417d800e09c20b2c00702c90496003812482eb001c5924173800e2efa0b6c007144d058e003893882bb001c193415b800e27a20abc00724bd054e003880c8297001c88a4147800e3fa20a2c00712bd04fe0038962827b001c386413b800e23f209ac007143104ce0038a108263001c5ba412f800e275a096c00715e504ae0038b4c8253001c55f4121800e2aa208fc007147104660038b62822f001c59b4109800e29ea083c007165d04160038a068207001c5144101800e2e3207ec007168503d60038b5081e7001c5a440f1800e2bda076c00713b503a60038aba81cb001c5b040db800e2df206bc00714bd034e0038988819f001c28840cd800e2a32065c00712f9032600389ba8187001c4cc40bd800e274a05cc007143d02ce0038ab48147001c595409f800e2c6204dc007164d023e0038b2080d3001c5294065800e26c2031c0071539018600388f8807f001c149403b85521afc42a88530f5a1c642d4402384061e04203823080371b0476c90370e51005e42b85e3223d004618582ab0d664a0a006c251000f3e641ae808f001a001c0328a2e800f003400d801700d200340478109000e027c28b80170992026a006c017000e027c264808f0212006c28b800d0022018c011803b00c2292a01dc36910a61e9c42a88570c021a7c36082a905021eb401d89752712223a01dc20509be0c92011c08f013e006c0848017000e1a7c264800d00c600443768a4f135a2c541408a030046003c9ca850f0cda00047c98f51020a06fc18088271639008e34f8281140617a415483ed0ece008c57f86051f462c72006c109000e145c00b803b06d2215c774860100c600fc4b685830ea242f400685568037001c04f8517011e005c34f870b1f8a4c3401b868309ea006c084932509b2132400783ed0146)) (q (ReplayFast.packedGroup 6 0xd6402140118022149c8474011a11e004459480131f322a62009c011002a004c19b8e6f149d004e009851700220054066885327120b2c501401786b20dd2009d08f25ce0344008d16b097e004497380111cde3e64009801500521a3c018833714c611f428b84eb0132214c78182cb002d00c6008801500521a3c556847d0132092c781401180260054014868f00621fec599847d09d602644298f030022296c19b8f99154900467cc8011154a0b2c5064031802600540188a5b066e0564552403180260ccc185813d06e9004e01892e70062001c1ac801302a21f5c0be4031800e00a400a90c510823b6428280350ff62ccc1a48030806b00a400a90c510823ea401c80fb006a4e2450a4035824600a401a80148073048c7cc8015218a21047d48aad006b145c168906080633f243748aa51e060d9c0184029808200a453e8015066e00d41ac8006806b00a453e82a9002a1a3c4ea8053028612fc02a4029897e39bc5a54017802a005c88780288063074c5064017932a0cdc19c8984802b06c4264809a802704f40384005a2d63e64009829708d60054002814117820d9c5ca40059f32002414e804900090056009801505420a8c235850b0be61ad429483bf12a2007448283dd006900560048015248e000200ac013002a4cf4151801704560474142804e802f0a5c15083bd00620dc400b403188e6257200ac013267a00542f9829d052e0a84151802f07460fd410f822b00de000408e86b5050a03e47de8260802b004c1a4924700620002009cf990026005401c8009053a0a8c028851f019e054c4ae81770c620112028c0b300270054004829d031643040bb80dd0026033a00ac039002a00240a8814d019e25741b8847b0dda00dc14b82a102fe1ad47a8838d032619fc04540458c72014201cc03908de08aa01cc0090c86458c1518083030a033c36580a10071004e185801280730dd40718284806f033c0004015806e4cdc01c86430c6218e402280cf00120a740ba82a308f62db400a817700a3116c04b4015853a053c0bf801502c5011601c837100124b8428f8012807300e40288ef300120dd499b829d01ee3fd42748eff008900e602884850d9600241ba82a300ea016402f828507be00e202cc2a10519014600483750546014201bc0370012016400080cf013a0dc4291815f0025027600480590002033c14e82a306ea02cc071815f013a058a059c00900b2000429180ce81430024150828d00ea017a02cc00905461c247cf83750a420146067895d08de0612024d0f902ca0ce40a040458616058a01bc009006e190c3848001019e148c1ad403d8d3e1a9c02c4039896a0bbc259402993ca00a201ac1672582033a015c37500120de2012c2b700561ad41e282128033187c09e4009807200d41a4802500120a5c00c8513066600f4081835503e2011a01ec297053a144c022897b06aa0d9c01e4045852e09ec4558355008e031450e403986aa009434f80350692002414b829d01760064289836b04f60ccc01c8049040a01140ad82a90a521a2c34f86c1052e09ec0998523017204d423f80ea808b1a7c1408045054e3d4426280d68093034c0cc80ca80731a7c024805105024d4401c40518d0a14a44bb915b0a4625e2024c6850a2603fc4208ed91e3642dc29488ab0d0a148c02480c513c6456c3a440499416456c509403586920094004801906660d5429482970052182428982670de2215c3c08035052e00a4304851304ce1bc44298719053a05ac86280ff131d00d614b8029053a09ec061811f04063fb40594025869200940048297053a02ec00c827b06660d540c081bd10921e0401a8051009227644de898b0d460aa40b085231385012605d8355006a0284024804681430ccc13d80bb00120a7414b802506aa06040de88490f02014401a8019055203145bb8b3f0d4605842918b5680a3266c51d8ab724b600a201ac5290031009605d80250031005e35a8890801302ec00c8009002e00960808529098a03d200bc3590012006405d8529002e276426289bc802f006429185290176002400b80e70a260dbc1b5827b0666009400f8b6500460d241aa84fb019a00d440480c71582060402387f90f06081409c926d07de069405091ff138224a46a14025803214a400480bb004a13141a48aaa804b02ec0048017003214a413d8355004a0aa4024c4c514c100963428529066640642918025018a131459f40258d0a29840288a66802f006405d81b10a52419a004c019001214a400c8359017606c400b85230d0a1a7c28983330692049484b88411db23f243788f030c12074c0be915b1429005e1ac80190a2603cc05e834906aa03a408482a913f21a2c0b6852303a6039401280da801300641b5833306b20d241aa80c90a52180428980090bbe486c08540098a2609ec0768017001204bc06180d30b020a0402480ca8013180428980ed0de200240948047028a04fc7b981308013144c13d80170b02002487784c501f90326289827b066615dc294811b002f005c40c8857101e0afc2f184c50191005e0978017003d046e30085df11aa042e02382d3003d03b632d86a7028e0484022815c81d715047f687830cc5031634680c481cf177c2f1835901d903160d4813881770dbc8314019803206241b780ba80330dbc00c80bb82d2254a00cc11b01ce) (ReplayFast.packedGroup 6 0x10012001c7cc800502ca02b40a0803d013a04540b5807d05520d9c5e0800b10823b6400d86f108f216d42d380c7228e000c053814326b60bcc178803f00d9002e00381651f32050404e8115066e05ac04b80ff00a243e2004c009000e02b2004c001000e003c04e800900860d640058011006d00267cc809d0a32001c035800900023e6404e85170a32001c01e800d01ae0484140813280133e6404e85170a32001c00980d1134e17b40044013800e1464264801e802300e40008005016a0ff402c40078002048c35a80050a52001c0129387018202a40178f19003a0ee4043400f8002003c0028379002a0004002800f002e004c9af817112b9003e0008017000a0124007804500760044018895d006a0f941f0816902e2139408988ef0306085c3c58866802f00040028376802b0104142401380020014026400b80020082003c0c70a52001c0c6400982a2144c0c580c7148e27f43998a90800f073c05240018012132400480191f32002c000800700560c0404e80ab00c60d9c08292fd01a2145c85e85770b0243bc047400da5fa4e2408b400b801600247cc8001013a1324016400b8012001c8b488570f1200647cc860100020d6400b8fa506021324031813b00c2041404e830f009e380c055822f04f6186c09b83c9214e163c885400980323e6400081290012040c103800706ce01c41ac80230146013c13d800b001e3c1c00980b5023201dc687826f10ae1e248708264801700040048f990252001c0818367014612fc37a801f25ce0462004c001014612fc02b400780a60006004801906ee003413d80090016001c34f860100321a142ef800109ea0a7c2cf88490a26203c7a380f68013002c00c800700560c0430086850bbe0ccc00484772436016c423851310020174264858d0b1e134429980b712a605a40b8816f01be06240c580751aca03bc176844300961bba006c00700161a1434f818709924b9c06840078032001c00493190016001c1998477108e2004342928f098a0064004805b06b20034058807f1f4601ea006c4c90015001e00c800b000e0034264806f011a0cdc044400d803240fa005c00d001602b2006d38900163e640508023012a0d6400383371cde011a005c00d02a2019c005800f0a0e022c284400d8016003c2838019019e389c4a985330a52009c02a801e801700cc00592fb1016142c00f847900021a9c9c7801500f1002e01985df0016003428b809b02f21b4c4208ed900ee0d9c9c48a16801b002c019802902f20344284859f001a007c11f83671f46285a014c0331546050c01480652092281416588530e32017c9964065806618044d78099004620c477a926a8053050c0198413015e007c1b38317000e0d6477a8028806700cc7cc899700462a6c2098057a712007a019c32100ae2a6c032800f037600cc559406580a20c8402b825b1e0e2abc77d8e6f003d015e028832102d6142400f8057001e3c1c557851701262a8a02bc0510032177c0418849101e0d64300935904f60dda028c0130a0e003a016c0a3013e018c034930300c9004e05a805109ea02040428013053200b40888072805b17ec05a8359127600b421c4051816a0d6427a805102ee05ec0028013012202ea028c0b500ae004e05984f502a60d7c05a85fb041e02e4087810d002609e416c81b300a202ee00c8374817302d403940b389ea0d7c7798000813b45ac04e409ba2d6026a058d16b05f500e68b58038800f45ac003404fa2d6013a00cd16b003100de8b58036815b45ac5ca4001a2d60002050d16b1581027e8b58106812b45ac4ec408da2d62952044d16b153d01fe8b58b0480f745ac591402182a2148c010406b80d601ec19d83391461017e0ab808b013d015620980d080a745ac08384c90201003e007805322d603c2029d16b05ae3e6403f8055001e291434882a901120d644d280530286023402f800f00aa3e64522807f243a02241ac89a5011a0aa4348805302861f5c57081610d52074c577408d801e0d644d2800913f609f400c805a81133e6403f800f148a0cdc003805580aa3e6403f4055801e001402a82a92736291202ac00f00aa0274522405f9dea049a02ac00f15ea0cdc15e80050112269448f830106b200140078ae900aa3f3c0588847050a200402f92ae8113003c57a8691066e239c35f82050bda03fc0298849108e1e043ca8ae903520384046850508fa0222046c2cf0466162c077808d0291003e7cc8155271201fc04a815502460d9c00785130a2e06240a889f2801f028403f809506ce1bb404e89dd066e055400788531f92092c4fa400f8e324314007409d861640fc1aa80190139025616b80a100fe025403e80470992003a04ac513012a049c03f80a10a2e0f140568f8f10a60c7c9738e6f147d02b69738ada8143003c264812c813b00141b9409b803e146442f4099867226ba04bc16b0dad022e34280ac810705ac369407581aa036467e4071804604ba01cc019007100460718010807b00f40084005800a0042003c61f000d0086010801080df187c038405f8396004202cc0bf0021015642c801080a30a24008404f8c3e05ca024cfe1002101163078010808717d4008404188e2004201dc46f002100e62358010806b192c00840318c9a0042014c02312f50056348803a8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27039 : (runProg 6 (evenMask 217) (s27039,get4 s27039 0) p27039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h48 h64 h78 h79 h91 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5271 u106 106) u114 114),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6194,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R (R Z7458 u80 80) u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4190,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,(R Z5416 u124 124),Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z6494,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),(R Z7672 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,(R Z4586 u106 106),Z440,Z440⟩,⟨Z1394,(R (R Z5758 u106 106) u124 124),Z1394,Z1394⟩,⟨Z2356,Z6798,Z2356,Z2356⟩,(R Z3261 u95 95)⟩,⟨⟨(R u79 Z746 79),Z5079,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1680,(R Z5866 u124 124),Z1680,Z1680⟩,⟨Z2671,(R Z7188 u80 80),Z2671,Z2671⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R Z5304 u124 124),Z1076,Z1076⟩,⟨Z1954,(R Z6298 u80 80),Z1954,Z1954⟩,⟨Z2865,(R (R Z7478 u64 64) u80 80),Z2865,Z2865⟩⟩,⟨⟨Z228,Z4278,Z228,Z228⟩,⟨(R u96 Z1226 96),Z5551,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,Z6561,Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z7755,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4637 u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1470,(R Z5781 u106 106),Z1470,Z1470⟩,⟨(R u103 Z2441 103),Z6910,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3352⟩,⟨⟨Z864,(R Z5135 u124 124),Z864,Z864⟩,⟨Z1738,Z5986,Z1738,Z1738⟩,⟨(R (R Z2716 u114 114) u124 124),Z7268,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R Z5357 u114 114),Z1118,Z1118⟩,⟨(R u103 Z2008 103),Z6350,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2904,Z7523,Z2904,Z2904⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4390,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1299,(R Z5585 u124 124),Z1299,Z1299⟩,⟨(R u44 Z2245 44),Z6642,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7819,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4697 u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5808 u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩,⟨⟨(R Z938 u27 27),Z5170,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z1803 103),Z6050,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2738 117),(R Z7400 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4126,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5389,Z1151,Z1151⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R u57 Z2928 57),(R Z7601 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4506,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,Z5686,Z1336,Z1336⟩,⟨Z2316,Z6727,Z2316,Z2316⟩,Z3200⟩,⟨⟨(R u78 Z683 78),(R Z4722 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1544,Z5833,Z1544,Z1544⟩,⟨Z2621,(R Z7076 u80 80),Z2621,Z2621⟩,Z3472⟩,⟨⟨(R u4 Z982 4),Z5199,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6122,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R Z7431 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1041 53),(R Z5276 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1931,Z6218,Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R Z7464 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,Z4218,Z175,Z175⟩,⟨(R Z1206 u32 32),(R Z5526 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),Z6526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),(R Z7684 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z464,(R Z4598 u114 114),Z464,Z464⟩,⟨(R Z1420 u32 32),(R Z5763 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2365,Z6823,Z2365,Z2365⟩,(R u96 Z3299 96)⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z5086,(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u65 Z1700 65),(R Z5870 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z7195 u80 80),Z2680,Z2680⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5310 u124 124),Z1088,Z1088⟩,⟨Z1965,(R Z6309 u80 80),Z1965,Z1965⟩,⟨(R Z2883 u64 64),(R Z7486 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4294,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),Z5557,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,(R Z6568 u64 64),Z2206,Z2206⟩,⟨(R u57 Z3013 57),Z7763,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4673 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u95 95),(R Z5785 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6936 u80 80),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3359⟩,⟨⟨Z882,(R Z5149 u106 106),Z882,Z882⟩,⟨(R (R Z1763 u106 106) u114 114),Z5998,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2722 53),Z7288,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z5374 u106 106),Z1125,Z1125⟩,⟨(R u103 Z2013 103),Z6362,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2908,(R (R Z7538 u64 64) u95 95),Z2908,Z2908⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1310,(R (R Z5666 u106 106) u114 114),Z1310,Z1310⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6660,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7838,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4705,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5812,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7018,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3418⟩,⟨⟨(R u91 Z945 91),Z5183,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R Z7405 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4153,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R Z5403 u114 114),Z1161,Z1161⟩,⟨(R u103 Z2057 103),Z6442,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2932 121),(R Z7632 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4556 u106 106),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1340,(R Z5697 u114 114),Z1340,Z1340⟩,⟨Z2325,Z6750,Z2325,Z2325⟩,Z3208⟩,⟨⟨(R u78 Z688 78),(R Z4727 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5854 u114 114) u124 124),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2637,Z7087,Z2637,Z2637⟩,Z3488⟩,⟨⟨(R u4 Z989 4),Z5206,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1865 u108 108),Z6138,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2760 53),(R Z7440 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),Z5283,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,(R Z6234 u80 80),Z1942,Z1942⟩,⟨(R u117 Z2836 117),(R Z7468 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4242 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1212,(R Z5542 u106 106),Z1212,Z1212⟩,⟨(R u44 Z2138 44),Z6538,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 Z2953 57),Z7728,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4608,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1431 96),(R Z5767 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6865,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3319⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5106,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1718,Z5954,Z1718,Z1718⟩,⟨Z2689,(R Z7200 u80 80),Z2689,Z2689⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5331,Z1100,Z1100⟩,⟨Z1971,(R Z6322 u80 80),Z1971,Z1971⟩,⟨Z2894,Z7501,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z268 78),(R Z4303 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1271 121),Z5565,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6602,Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z7783 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4680 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1499 u95 95),(R Z5790 u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z6943 u80 80),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3376⟩,⟨⟨Z895,(R Z5155 u106 106),Z895,Z895⟩,⟨(R Z1788 u39 39),Z6018,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2727 53),(R Z7342 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R Z5379 u106 106) u124 124),Z1129,Z1129⟩,⟨(R u103 Z2020 103),Z6386,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2914 57),Z7562,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4474 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z5670 u106 106),Z1317,Z1317⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6690,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3175,Z7849,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4711 u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u78 Z1536 78),Z5816,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2574,Z7031,Z2574,Z2574⟩,Z3425⟩,⟨⟨(R u91 Z958 91),(R Z5187 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),Z6086,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z7410 u64 64) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4169,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1176 u95 95),Z5408,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u103 Z2066 103),Z6454,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2936 121),Z7650,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4570 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1381 91),(R Z5702 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2346,(R Z6785 u80 80),Z2346,Z2346⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z698 78),Z4732,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1650 96),(R Z5858 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2660,Z7126,Z2660,Z2660⟩,Z3495⟩,⟨⟨(R u68 Z1004 68),(R Z5248 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1891 53),Z6158,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2781 117),(R (R Z7444 u80 80) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),Z5290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,Z6270,Z1948,Z1948⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7473 u64 64) u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4266,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),(R Z5547 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u44 Z2149 44),Z6553,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u121 Z2979 121),Z7744,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4618,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1459,(R (R Z5777 u106 106) u114 114),Z1459,Z1459⟩,⟨(R u48 Z2407 48),(R Z6880 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3331⟩,⟨⟨(R u65 Z843 65),Z5113,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5970 u80 80),Z1729,Z1729⟩,⟨Z2698,(R Z7214 u64 64),Z2698,Z2698⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3860,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z5338,Z1113,Z1113⟩,⟨Z1975,(R Z6338 u80 80),Z1975,Z1975⟩,⟨Z2900,Z7512,Z2900,Z2900⟩⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5581 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u108 108),Z6622,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3061,(R Z7802 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R Z4692 u114 114),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1509,(R Z5802 u114 114),Z1509,Z1509⟩,⟨(R u48 (R u44 Z2467 44) 48),(R Z6958 u64 64),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3384⟩,⟨⟨(R Z914 u114 114),(R Z5162 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z1796 103),Z6034,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2732 53),(R Z7387 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1137,Z5385,Z1137,Z1137⟩,⟨(R u103 Z2024 103),Z6402,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2921 57),Z7576,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4498,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z5681 u114 114),Z1328,Z1328⟩,⟨Z2299,(R Z6706 u64 64),Z2299,Z2299⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z635 78),Z4718,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5829 u124 124),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2584,(R Z7036 u64 64),Z2584,Z2584⟩,Z3441⟩,⟨⟨(R u4 Z973 4),(R Z5191 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6102,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),(R Z7421 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4178 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1181 u95 95),(R Z5412 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2083,Z6482,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z7660,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4581 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5753 u106 106),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u48 Z2350 48),(R Z6790 u80 80),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3237⟩,⟨⟨(R u78 Z703 78),Z5065,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z5862 u114 114),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2667,(R Z7136 u64 64),Z2667,Z2667⟩,Z3505⟩,⟨⟨(R u68 Z1012 68),Z5256,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R Z6174 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),(R Z7450 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1027 53),(R Z5273 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),Z6202,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R (R (R Z7460 u64 64) u80 80) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4198,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1198,Z5417,Z1198,Z1198⟩,⟨(R u57 Z2102 57),Z6502,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,Z7674,Z2946,Z2946⟩⟩,⟨⟨Z456,(R Z4587 u106 106),Z456,Z456⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5759 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u48 Z2359 48),Z6799,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u79 Z749 79),Z5080,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1689 65),(R Z5867 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R Z7189 u80 80),Z2677,Z2677⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨Z1957,(R Z6302 u80 80),Z1957,Z1957⟩,⟨Z2878,(R Z7483 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z249 u14 14),Z4282,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),Z5554,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u44 Z2194 44),Z6562,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3002 57),Z7756,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4638 u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1471,(R Z5782 u106 106),Z1471,Z1471⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6932 u80 80),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3353⟩,⟨⟨Z873,Z5136,Z873,Z873⟩,⟨Z1739,Z5989,Z1739,Z1739⟩,⟨(R Z2717 u124 124),Z7279,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,(R Z5360 u124 124),Z1119,Z1119⟩,⟨(R u103 Z2010 103),Z6354,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2905,Z7527,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z321 79),(R Z4398 u114 114),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1300,Z5586,Z1300,Z1300⟩,⟨(R u48 (R u44 Z2247 44) 48),Z6646,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7827,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,(R Z4698 u124 124),Z599,Z599⟩,⟨(R (R Z1526 u14 14) u32 32),Z5809,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨(R Z941 u27 27),Z5171,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,Z6054,Z1805,Z1805⟩,⟨(R u117 Z2739 117),(R Z7401 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4134,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1152,Z5393,Z1152,Z1152⟩,⟨(R u48 Z2044 48),Z6422,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2929 57),(R Z7617 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4509,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R Z5693 u114 114),Z1337,Z1337⟩,⟨Z2318,(R Z6730 u64 64),Z2318,Z2318⟩,Z3205⟩,⟨⟨(R u78 Z685 78),(R Z4723 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1545 78),(R Z5835 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2622,(R Z7079 u80 80),Z2622,Z2622⟩,Z3473⟩,⟨⟨(R u4 Z984 4),Z5200,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6126,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R (R Z7433 u64 64) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1043 53),(R Z5279 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1935,Z6222,Z1935,Z1935⟩,⟨(R u117 Z2833 117),(R Z7465 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4222,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R Z5529 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R Z6530 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),(R Z7686 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4600 u114 114),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5764 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u78 Z2383 78),(R Z6828 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u96 Z3305 96)⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z5087,(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u65 Z1703 65),Z5871,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,(R Z7196 u80 80),Z2681,Z2681⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,(R Z5311 u124 124),Z1090,Z1090⟩,⟨Z1966,(R Z6310 u80 80),Z1966,Z1966⟩,⟨(R Z2884 u64 64),(R (R Z7487 u64 64) u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z4298,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5558,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2207,(R Z6570 u95 95),Z2207,Z2207⟩,⟨(R u121 Z3036 121),(R Z7765 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4674 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u95 95),(R (R Z5786 u106 106) u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6939 u80 80),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,Z3372⟩,⟨⟨Z885,(R (R Z5151 u106 106) u114 114),Z885,Z885⟩,⟨(R (R Z1764 u106 106) u114 114),Z6002,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2724 53),(R Z7289 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R (R Z5376 u106 106) u114 114),Z1126,Z1126⟩,⟨(R u103 Z2014 103),Z6370,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2909,(R Z7545 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z335 4),(R Z4410 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z5667 u106 106),Z1311,Z1311⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6662,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7839 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4708,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1530 96),Z5813,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3420⟩,⟨⟨(R u91 Z948 91),(R Z5184 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z6070,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z7407 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4154,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1162,(R Z5404 u114 114),Z1162,Z1162⟩,⟨(R u103 Z2059 103),(R Z6446 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2933 121),Z7641,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4559 u106 106),Z387,Z387⟩,⟨(R u91 Z1369 91),Z5698,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2328,(R Z6781 u80 80),Z2328,Z2328⟩,Z3209⟩,⟨⟨(R u78 Z695 78),Z4729,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1643 96),(R Z5855 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,Z7093,Z2639,Z2639⟩,Z3489⟩,⟨⟨(R u4 Z990 4),Z5207,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7441 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R Z5286 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1943,Z6253,Z1943,Z1943⟩,⟨(R u117 Z2843 117),(R Z7470 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4243 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),(R Z5543 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u44 Z2140 44),Z6541,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 Z2954 57),(R Z7729 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,(R Z4609 u124 124),Z493,Z493⟩,⟨(R u96 Z1432 96),(R (R Z5774 u106 106) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,Z3321⟩,⟨⟨(R u1 Z814 1),Z5107,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5958,Z1720,Z1720⟩,⟨Z2690,(R (R Z7201 u64 64) u80 80),Z2690,Z2690⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1101,(R Z5334 u114 114),Z1101,Z1101⟩,⟨Z1972,(R Z6326 u80 80),Z1972,Z1972⟩,⟨Z2895,Z7502,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z269 78),(R Z4304 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5574 u114 114) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2236 u108 108),Z6606,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7791 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z4682 u114 114) u124 124),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1500,Z5792,Z1500,Z1500⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z6944 u80 80),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3378⟩,⟨⟨Z901,(R Z5156 u106 106),Z901,Z901⟩,⟨Z1789,Z6022,Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R Z7361 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,(R Z5380 u106 106),Z1131,Z1131⟩,⟨(R u103 Z2021 103),Z6390,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2917 57),(R Z7563 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4491 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R Z5671 u106 106),Z1322,Z1322⟩,⟨(R u44 Z2266 44),Z6694,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R Z3179 u64 64),(R Z7850 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4712 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1537 96),(R Z5823 u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2576,Z7032,Z2576,Z2576⟩,Z3427⟩,⟨⟨(R u91 Z961 91),Z5188,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z6090,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u117 Z2748 117),(R Z7412 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4174,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1177 u95 95),(R Z5409 u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2068,Z6462,Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z7651 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4574 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1387 91),(R Z5705 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2347,(R Z6786 u80 80),Z2347,Z2347⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5061,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z5859 u114 114),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2661,(R Z7127 u64 64),Z2661,Z2661⟩,Z3498⟩,⟨⟨(R u68 Z1006 68),Z5250,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6162,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2782 117),(R Z7446 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5298 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z6278,Z1949,Z1949⟩,⟨(R u117 Z2847 117),(R Z7475 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4274 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R Z5548 u106 106) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u44 Z2151 44),Z6554,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z7746,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4626 u114 114),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1461,(R (R Z5778 u106 106) u114 114),Z1461,Z1461⟩,⟨Z2413,(R Z6882 u64 64),Z2413,Z2413⟩,Z3337⟩,⟨⟨(R u65 Z845 65),Z5114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7237 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5339,Z1114,Z1114⟩,⟨Z1976,(R Z6340 u80 80),Z1976,Z1976⟩,⟨Z2901,Z7518,Z2901,Z2901⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4382 u106 106),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1280 121),Z5582,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u108 108),(R Z6626 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3072 44),Z7812,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u68 Z574 68),Z4693,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1518,(R Z5803 u114 114),Z1518,Z1518⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6967,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3385⟩,⟨⟨(R Z915 u114 114),Z5163,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1797 103),Z6038,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2735 53),(R Z7394 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3886,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1138,Z5386,Z1138,Z1138⟩,⟨(R u103 Z2026 103),Z6406,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2922 57),(R Z7577 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4501 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,Z5682,Z1330,Z1330⟩,⟨Z2300,(R Z6710 u64 64),Z2300,Z2300⟩,Z3183⟩,⟨⟨(R u79 Z638 79),Z4719,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1541 96),Z5830,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2585,(R Z7068 u80 80),Z2585,Z2585⟩,Z3469⟩,⟨⟨(R u4 Z976 4),Z5192,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z6110 u80 80),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2753,(R (R Z7425 u80 80) u95 95),Z2753,Z2753⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4179 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z5413,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6486,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z7665,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4582 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R (R Z5755 u106 106) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 Z2351 48),(R Z6791 u80 80),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3258⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5070 u124 124),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z5863 u124 124),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2668,(R Z7162 u64 64),Z2668,Z2668⟩,Z3506⟩,⟨⟨(R u68 Z1013 68),Z5257,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6186,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2789 117),(R (R Z7452 u64 64) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1032 53),(R (R Z5274 u106 106) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6206,Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z7461 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4206,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5522 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z6510,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7677 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4588 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1418 u27 27),(R Z5760 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u48 Z2360 48),(R Z6805 u64 64),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3292⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z5084,(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u65 Z1692 65),Z5868,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z7191 u80 80),Z2678,Z2678⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R Z5307 u124 124),Z1081,Z1081⟩,⟨Z1961,(R Z6304 u80 80),Z1961,Z1961⟩,⟨(R Z2880 u64 64),(R Z7484 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4290 u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1231,Z5555,Z1231,Z1231⟩,⟨(R u44 Z2196 44),(R Z6565 u64 64),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3010 57),Z7757,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4639 u124 124),Z546,Z546⟩,⟨Z1472,(R (R Z5783 u106 106) u124 124),Z1472,Z1472⟩,⟨(R u79 Z2443 79),(R Z6934 u80 80),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3355⟩,⟨⟨Z875,Z5137,Z875,Z875⟩,⟨(R Z1760 u106 106),Z5990,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7282 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1123,Z5362,Z1123,Z1123⟩,⟨(R u103 Z2011 103),Z6358,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2906,Z7528,Z2906,Z2906⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4402,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1302,(R Z5663 u106 106),Z1302,Z1302⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6650 u64 64),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7829 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z618,Z4701,Z618,Z618⟩,⟨(R u96 Z1527 96),Z5810,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩,⟨⟨(R Z942 u27 27),(R (R Z5180 u114 114) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z1808 103),Z6058,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2740 117),(R Z7403 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4142,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1153,(R Z5394 u124 124),Z1153,Z1153⟩,⟨(R u48 Z2047 48),Z6426,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2930 121),Z7619,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4510,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R Z5694 u114 114),Z1338,Z1338⟩,⟨Z2319,(R Z6747 u64 64),Z2319,Z2319⟩,Z3206⟩,⟨⟨(R u78 Z686 78),(R Z4725 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1546 78),(R Z5836 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2623,(R (R Z7081 u64 64) u80 80),Z2623,Z2623⟩,Z3477⟩,⟨⟨(R u4 Z986 4),Z5204,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6129,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7434 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1053 117),Z5281,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R Z7466 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4230 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),Z5530,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6533 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),Z7695,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4604,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5765 u106 106) u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u78 Z2384 78),(R Z6847 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z5103,(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1706,(R Z5872 u124 124),Z1706,Z1706⟩,⟨Z2683,(R Z7198 u80 80),Z2683,Z2683⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5312,Z1093,Z1093⟩,⟨Z1968,(R (R Z6314 u80 80) u95 95),Z1968,Z1968⟩,⟨(R Z2885 u64 64),(R (R Z7488 u64 64) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4301 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1268 121),Z5562,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R Z6578 u95 95),Z2228,Z2228⟩,⟨(R u121 Z3037 121),(R Z7767 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z4676 u114 114),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨(R Z1497 u95 95),(R (R Z5787 u106 106) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 (R u44 Z2455 44) 48),(R Z6940 u80 80),(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,Z3373⟩,⟨⟨Z887,(R Z5153 u106 106),Z887,Z887⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z7303 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,(R Z5377 u106 106),Z1127,Z1127⟩,⟨(R u103 Z2016 103),Z6374,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2910,Z7553,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z339 4),Z4414,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1312,(R Z5668 u106 106),Z1312,Z1312⟩,⟨(R u44 Z2258 44),Z6666,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7841 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4709 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u78 Z1532 78),(R Z5814 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7023,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩,⟨⟨(R u91 Z952 91),Z5185,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z6074,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u117 Z2744 117),(R Z7408 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4158,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,(R (R Z5405 u114 114) u124 124),Z1165,Z1165⟩,⟨(R u103 Z2060 103),Z6450,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2934 121),(R Z7642 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4566 u106 106) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R Z5699 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2342,(R Z6782 u80 80),Z2342,Z2342⟩,Z3211⟩,⟨⟨(R u78 Z696 78),Z4730,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1645 96),(R Z5856 u114 114),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2646,(R Z7094 u64 64),Z2646,Z2646⟩,Z3491⟩,⟨⟨(R u68 Z999 68),(R Z5225 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6146,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z7442 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z5288,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6254,Z1945,Z1945⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7471 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4250,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),(R (R Z5545 u106 106) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2145,Z6545,Z2145,Z2145⟩,⟨(R u57 Z2955 57),(R Z7735 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4610 u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1447,(R (R Z5775 u106 106) u114 114),Z1447,Z1447⟩,⟨(R u48 Z2402 48),Z6878,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3323⟩,⟨⟨Z833,Z5111,Z833,Z833⟩,⟨Z1724,Z5962,Z1724,Z1724⟩,⟨Z2691,Z7205,Z2691,Z2691⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,Z5336,Z1103,Z1103⟩,⟨Z1973,(R Z6334 u80 80),Z1973,Z1973⟩,⟨Z2896,Z7510,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z274 78),Z4306,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5575 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2237 u108 108),Z6614,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7793 u64 64) u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4686 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,(R Z5793 u124 124),Z1505,Z1505⟩,⟨(R u48 Z2463 48),(R (R Z6945 u64 64) u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3380⟩,⟨⟨Z911,Z5157,Z911,Z911⟩,⟨(R Z1790 u39 39),(R Z6026 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2729 53),(R Z7376 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3611⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R Z5381 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2022 103),Z6394,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2918 57),Z7567,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4493,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R Z5677 u124 124),Z1325,Z1325⟩,⟨Z2295,(R Z6698 u64 64),Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R Z7851 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4714,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5825 u114 114) u124 124),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2581,(R Z7033 u64 64),Z2581,Z2581⟩,Z3428⟩,⟨⟨Z966,Z5189,Z966,Z966⟩,⟨(R u4 Z1834 4),Z6094,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),(R Z7417 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4175,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1179 u95 95),Z5410,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2072,Z6470,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z7656 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4578 u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5706 u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2348,(R Z6787 u80 80),Z2348,Z2348⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5063 u106 106),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z5860 u114 114) u124 124),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2665,Z7133,Z2665,Z2665⟩,Z3500⟩,⟨⟨(R u68 Z1008 68),Z5253,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),(R Z6166 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),(R Z7447 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z5300 u114 114) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,Z6286,Z1950,Z1950⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7476 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4275 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R Z5549 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2154,Z6557,Z2154,Z2154⟩,⟨Z2999,(R Z7747 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z526 79),Z4629,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1464,(R Z5779 u106 106),Z1464,Z1464⟩,⟨(R u103 Z2438 103),(R Z6883 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3341⟩,⟨⟨(R u65 Z849 65),(R Z5128 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R (R Z2714 u114 114) u124 124),Z7244,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R Z5353 u106 106),Z1115,Z1115⟩,⟨(R u103 Z2005 103),(R Z6342 u80 80),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2902,Z7520,Z2902,Z2902⟩⟩,⟨⟨(R Z304 u39 39),Z4385,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1288,Z5583,Z1288,Z1288⟩,⟨Z2241,Z6630,Z2241,Z2241⟩,⟨(R Z3074 u64 64),(R Z7814 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4694,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5804 u114 114) u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6976,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3386⟩,⟨⟨(R Z916 u114 114),Z5164,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1799,(R Z6042 u80 80),Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R Z7396 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3907,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1146,(R Z5387 u124 124),Z1146,Z1146⟩,⟨(R u103 Z2027 103),Z6409,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2926 57),Z7586,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4502 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1334,(R Z5684 u124 124),Z1334,Z1334⟩,⟨Z2308,(R Z6716 u80 80),Z2308,Z2308⟩,Z3198⟩,⟨⟨(R u79 Z640 79),Z4720,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5831,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2618,(R Z7071 u80 80),Z2618,Z2618⟩,Z3470⟩,⟨⟨(R u4 Z978 4),Z5196,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6114,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),(R Z7428 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4182,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,Z5414,Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z6490 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),(R Z7666 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4583 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5756 u106 106),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2353,(R (R Z6792 u64 64) u80 80),Z2353,Z2353⟩,(R Z3259 u95 95)⟩,⟨⟨(R u79 Z742 79),Z5071,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),Z5864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z7167,Z2669,Z2669⟩,Z3527⟩,⟨⟨(R u68 Z1015 68),(R Z5268 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6190,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2806,(R (R Z7455 u80 80) u95 95),Z2806,Z2806⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),(R Z5275 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,Z6210,Z1928,Z1928⟩,⟨(R u53 Z2819 53),(R Z7462 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4214 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1205,Z5524,Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6518,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z7682,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4590,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5762 u106 106) u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u48 Z2362 48),Z6814,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u96 Z3294 96)⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5085 u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5869 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z7192 u80 80),Z2679,Z2679⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z5308,Z1087,Z1087⟩,⟨Z1963,(R Z6306 u80 80),Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R (R Z7485 u64 64) u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z251,Z4293,Z251,Z251⟩,⟨Z1235,(R Z5556 u124 124),Z1235,Z1235⟩,⟨(R u44 Z2198 44),(R Z6566 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3011 57),(R Z7758 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4646,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,(R Z5784 u106 106),Z1473,Z1473⟩,⟨(R u103 Z2444 103),(R Z6935 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3357⟩,⟨⟨Z879,(R Z5148 u106 106),Z879,Z879⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5994 u95 95),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2721 53),Z7287,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R Z5373 u106 106),Z1124,Z1124⟩,⟨(R u103 Z2012 103),Z6361,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2907,(R Z7530 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4404,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1305,(R Z5664 u106 106),Z1305,Z1305⟩,⟨(R u48 (R u44 Z2253 44) 48),Z6658,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7837,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z619,Z4704,Z619,Z619⟩,⟨(R u96 Z1528 96),(R Z5811 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7005 u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩,⟨⟨(R Z943 u27 27),(R Z5182 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1815,Z6061,Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R Z7404 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4150 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,Z5396,Z1158,Z1158⟩,⟨(R u48 Z2050 48),Z6434,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2931 121),(R Z7629 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4511,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R (R Z5695 u114 114) u124 124),Z1339,Z1339⟩,⟨Z2320,(R Z6749 u80 80),Z2320,Z2320⟩,Z3207⟩,⟨⟨(R u78 Z687 78),(R Z4726 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1568,Z5837,Z1568,Z1568⟩,⟨Z2635,Z7085,Z2635,Z2635⟩,Z3483⟩,⟨⟨(R u4 Z987 4),(R Z5205 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6130,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7437 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R Z5282 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,(R Z6230 u64 64),Z1939,Z1939⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7467 u64 64) u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4238,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1210 96),Z5531,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u106 106),Z6537,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2952 57),(R Z7722 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4606,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5766 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u78 Z2394 78),(R (R Z6855 u64 64) u95 95),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3317⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5105 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1712,Z5914,Z1712,Z1712⟩,⟨Z2684,(R Z7199 u80 80),Z2684,Z2684⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R Z5330 u106 106),Z1098,Z1098⟩,⟨Z1969,(R Z6318 u80 80),Z1969,Z1969⟩,⟨Z2893,(R Z7500 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z264,(R Z4302 u124 124),Z264,Z264⟩,⟨(R u121 Z1270 121),(R Z5563 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z6594 u95 95),Z2230,Z2230⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7768 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4678 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,(R Z5788 u106 106),Z1498,Z1498⟩,⟨(R u48 Z2458 48),(R Z6942 u80 80),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3375⟩,⟨⟨Z888,(R (R Z5154 u106 106) u124 124),Z888,Z888⟩,⟨(R Z1787 u39 39),Z6014,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2726 53),(R (R Z7306 u64 64) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,(R Z5378 u106 106),Z1128,Z1128⟩,⟨(R u103 Z2018 103),Z6378,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2911,Z7561,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R (R Z5669 u106 106) u124 124),Z1313,Z1313⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z6670 u64 64),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3158,(R Z7842 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4710 u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u78 Z1534 78),(R Z5815 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2573,(R Z7026 u64 64),Z2573,Z2573⟩,Z3424⟩,⟨⟨(R u91 Z954 91),Z5186,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),Z6078,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7409 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4166 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1167,(R Z5407 u114 114),Z1167,Z1167⟩,⟨(R u103 Z2062 103),Z6453,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2935 121),Z7646,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4569 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),Z5701,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2345,(R Z6783 u80 80),Z2345,Z2345⟩,Z3230⟩,⟨⟨(R u78 Z697 78),Z4731,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1647 96),(R (R Z5857 u114 114) u124 124),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2649,(R Z7117 u64 64),Z2649,Z2649⟩,Z3493⟩,⟨⟨(R u68 Z1002 68),(R Z5232 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1888 53),Z6154,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R (R Z7443 u64 64) u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),(R Z5289 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1946,Z6262,Z1946,Z1946⟩,⟨(R u117 Z2845 117),(R Z7472 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),(R Z5546 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u44 Z2147 44),Z6546,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u57 Z2956 57),(R (R Z7740 u64 64) u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4612 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1450,(R (R (R Z5776 u106 106) u114 114) u124 124),Z1450,Z1450⟩,⟨(R u48 Z2404 48),Z6879,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3327⟩,⟨⟨(R u65 Z840 65),(R Z5112 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5966,Z1726,Z1726⟩,⟨Z2692,Z7211,Z2692,Z2692⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3859,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R Z5337 u124 124),Z1105,Z1105⟩,⟨Z1974,(R Z6336 u80 80),Z1974,Z1974⟩,⟨Z2899,(R Z7511 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z277,Z4310,Z277,Z277⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5576 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2238 u108 108),Z6618,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3060 44),(R (R Z7796 u64 64) u95 95),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R Z4690 u114 114),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1507,Z5794,Z1507,Z1507⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6955,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3382⟩,⟨⟨(R Z913 u114 114),Z5161,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1792 103),Z6030,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u53 Z2731 53),Z7384,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3884,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1135,Z5382,Z1135,Z1135⟩,⟨(R u103 Z2023 103),(R Z6398 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2920 57),Z7574,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4496,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,Z5679,Z1326,Z1326⟩,⟨Z2296,Z6702,Z2296,Z2296⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4717,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1539 96),(R Z5827 u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2582,(R Z7035 u64 64),Z2582,Z2582⟩,Z3430⟩,⟨⟨Z970,(R Z5190 u124 124),Z970,Z970⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z6098 u64 64),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u117 Z2751 117),(R Z7419 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4177 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1180 u95 95),Z5411,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2082 u112 112),Z6478,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2939 121),(R (R Z7659 u64 64) u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4580 u106 106) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5707,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u48 Z2349 48),(R Z6789 u80 80),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5064,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R (R Z5861 u114 114) u124 124),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨Z2666,Z7135,Z2666,Z2666⟩,Z3501⟩,⟨⟨(R u68 Z1010 68),(R Z5255 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6170,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),(R Z7449 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5301 u114 114),Z1070,Z1070⟩,⟨Z1951,(R Z6294 u80 80),Z1951,Z1951⟩,⟨Z2859,(R Z7477 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z225,Z4277,Z225,Z225⟩,⟨Z1224,(R Z5550 u106 106),Z1224,Z1224⟩,⟨Z2161,Z6558,Z2161,Z2161⟩,⟨(R u57 Z3000 57),(R Z7753 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4634,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1469,(R (R Z5780 u106 106) u124 124),Z1469,Z1469⟩,⟨(R u79 Z2440 79),(R Z6902 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3351⟩,⟨⟨(R u65 Z854 65),Z5130,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨(R Z2715 u114 114),(R Z7256 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,Z5355,Z1116,Z1116⟩,⟨(R u103 Z2007 103),(R (R Z6346 u64 64) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2903,(R Z7521 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4386,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1296,(R Z5584 u124 124),Z1296,Z1296⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6638,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7817 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4696,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5806 u114 114),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2507,Z6978,Z2507,Z2507⟩,Z3388⟩,⟨⟨Z917,(R Z5169 u124 124),Z917,Z917⟩,⟨(R u103 Z1802 103),Z6046,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2737 117),(R Z7398 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4122,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1147,Z5388,Z1147,Z1147⟩,⟨(R u103 Z2029 103),Z6410,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2927 57),(R Z7596 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4503 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,Z5685,Z1335,Z1335⟩,⟨Z2313,Z6725,Z2313,Z2313⟩,Z3199⟩,⟨⟨(R u79 Z641 79),(R Z4721 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1543 78),(R Z5832 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2620,(R Z7072 u80 80),Z2620,Z2620⟩,Z3471⟩,⟨⟨(R u4 Z980 4),(R Z5198 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6118,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z7430 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4186,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R Z5415 u124 124),Z1192,Z1192⟩,⟨(R u57 Z2095 57),Z6493,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7671,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,(R Z4585 u106 106),Z436,Z436⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5757 u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2354,Z6796,Z2354,Z2354⟩,(R Z3260 u95 95)⟩,⟨⟨(R u79 Z744 79),(R Z5078 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u1 Z1668 1),Z5865,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2670,(R Z7169 u64 64),Z2670,Z2670⟩,Z3530⟩,⟨⟨(R u68 Z1016 68),(R Z5269 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6193,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2807 53),(R (R Z7457 u80 80) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27039 ok27039)
