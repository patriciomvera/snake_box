import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s11021 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 100949364644900102929465358) (lf 100060658843692) (lf 77978150488493595035746308)) (node (lf 10134659219) (lf 66527500755045) (lf 139646433361972) (lf 10134659219)) (node (lf 3288670247) (lf 3227913) (lf 139646433361996) (lf 3288670247)) (node (lf 1532058) (lf 3408215) (lf 1532058) (lf 1532058))) (node (node (lf 581639) (lf 1761367) (lf 8053751852) (lf 581639)) (node (lf 3825410069) (lf 7584211023) (lf 981884781036519478) (lf 3825410069)) (node (lf 15637815465) (lf 3359011) (lf 139646433263700) (lf 15637815465)) (node (lf 12819308721) (lf 3375461) (lf 12819308721) (lf 12819308721))) (node (node (lf 1646761) (lf 104576584825607806998102042) (lf 139646433361964) (lf 1646761)) (node (lf 1261716) (lf 8523817079) (lf 1144016568389845050) (lf 1261716)) (node (lf 1450033) (lf 3473717) (lf 139646433427568) (lf 1450033)) (node (lf 98531217821732469624815622) (lf 3285391) (lf 98531217821732469624815622) (lf 98531217821732469624815622))) (node (node (lf 1187857) (lf 14899937488) (lf 119852807913524) (lf 1187857)) (node (lf 87650737709102135901454371) (lf 8523735103) (lf 139646433083468) (lf 87650737709102135901454371)) (node (lf 105015777091735) (lf 3293509) (lf 114355853721660) (lf 105015777091735)) (node (lf 14564335817) (lf 3408255) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1204363) (lf 12396716465226540187664) (lf 102262098051116) (lf 1204363)) (node (lf 46732801155093) (lf 108807751456828358694338600) (lf 837769593765707830) (lf 46732801155093)) (node (lf 7046766629) (lf 3195149) (lf 119854821228622) (lf 7046766629)) (node (lf 4228341815) (lf 3211609) (lf 4228341815) (lf 4228341815))) (node (node (lf 1630343) (lf 119311441649815) (lf 117655261069356) (lf 1630343)) (node (lf 10268893333) (lf 8523735119) (lf 100063612010550) (lf 10268893333)) (node (lf 483371) (lf 3162407) (lf 981902373222563926) (lf 483371)) (node (lf 1507504) (lf 3506533) (lf 1507504) (lf 1507504))) (node (node (lf 2885787659) (lf 1826911) (lf 100063074762804) (lf 2885787659)) (node (lf 2214813719) (lf 8523800631) (lf 1144016568389894202) (lf 2214813719)) (node (lf 3959857203) (lf 3522871) (lf 82470016352278) (lf 3959857203)) (node (lf 5436416071) (lf 3391859) (lf 5436416071) (lf 5436416071))) (node (node (lf 5435957261) (lf 827491) (lf 981902372551442484) (lf 5435957261)) (node (lf 88253503491431971867082756) (lf 2089150) (lf 139646433132620) (lf 88253503491431971867082756)) (node (lf 66524279136309) (lf 3260743) (lf 127550328954940) (lf 66524279136309)) (node (lf 6107537483) (lf 3539327) (lf 6107537483) (lf 6107537483)))) (node (node (node (lf 303109) (lf 6107603027) (lf 7516815404) (lf 303109)) (node (lf 5838921751) (lf 1007727) (lf 100063074943030) (lf 5838921751)) (node (lf 11342766245) (lf 3277077) (lf 8053981262) (lf 11342766245)) (node (lf 8523341883) (lf 3342681) (lf 8523341883) (lf 8523341883))) (node (node (lf 1187975) (lf 12691900403601495359512) (lf 119854284357676) (lf 1187975)) (node (lf 14563877013) (lf 62129856913489) (lf 102260219150394) (lf 14563877013)) (node (lf 11068316686594672508964) (lf 3375405) (lf 119854821310554) (lf 11068316686594672508964)) (node (lf 55531042086981) (lf 3260777) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10403045515) (lf 6376087631) (lf 1144016568389681204) (lf 10403045515)) (node (lf 2214780943) (lf 8121032793) (lf 9371927876426256826426) (lf 2214780943)) (node (lf 11363464596172608782372) (lf 3391803) (lf 91266109374502) (lf 11363464596172608782372)) (node (lf 5973352521) (lf 3252619) (lf 5973352521) (lf 5973352521))) (node (node (lf 9731956877) (lf 1603338648727339076) (lf 119853479051316) (lf 9731956877)) (node (lf 11275640964) (lf 3227907) (lf 119853479051340) (lf 11275640964)) (node (lf 101717040758936) (lf 3457357) (lf 90166127984676) (lf 101717040758936)) (node (lf 51132727140365) (lf 139646432870407) (lf 51132727140365) (lf 51132727140365)))) (node (node (node (lf 1351813) (lf 48933972254741) (lf 7516831788) (lf 1351813)) (node (lf 963870386017198214) (lf 811051) (lf 100062269702198) (lf 963870386017198214)) (node (lf 11879653541) (lf 3178785) (lf 119854821228628) (lf 11879653541)) (node (lf 1040447) (lf 3490139) (lf 1040447) (lf 1040447))) (node (node (lf 1384593) (lf 104576584825608357357961290) (lf 7517012012) (lf 1384593)) (node (lf 50031738707979) (lf 13577312605488242360368) (lf 102262098198586) (lf 50031738707979)) (node (lf 4228177935) (lf 3457327) (lf 1144034160576168026) (lf 4228177935)) (node (lf 1630279) (lf 3391851) (lf 1630279) (lf 1630279))) (node (node (lf 9887797121270329483268) (lf 8523604047) (lf 139646433067060) (lf 9887797121270329483268)) (node (lf 10551960982613844475918) (lf 13872496543862660726840) (lf 102262635364410) (lf 10551960982613844475918)) (node (lf 65425170178103) (lf 3522875) (lf 101161714286648) (lf 65425170178103)) (node (lf 15638012103) (lf 3219847) (lf 15638012103) (lf 15638012103))) (node (node (lf 14026940557) (lf 128108608413863) (lf 7517012020) (lf 14026940557)) (node (lf 819747502366670982) (lf 3547567) (lf 7517012044) (lf 819747502366670982)) (node (lf 94905178115550791936065562) (lf 3260753) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12249052440094493409292) (lf 139646433132551) (lf 12249052440094493409292) (lf 12249052440094493409292))))) (node (node (node (node (lf 1138821) (lf 100949364644899552838074382) (lf 100062269456428) (lf 1138821)) (node (lf 10403094675) (lf 66528037642341) (lf 139646433427508) (lf 10403094675)) (node (lf 3825541159) (lf 3260681) (lf 139646433427532) (lf 3825541159)) (node (lf 12752216218) (lf 3424599) (lf 12752216218) (lf 12752216218))) (node (node (lf 1171591) (lf 103367511432038939215151126) (lf 139646433132588) (lf 1171591)) (node (lf 5972893717) (lf 925807) (lf 981884781841825846) (lf 5972893717)) (node (lf 15637881001) (lf 3195173) (lf 8053981268) (lf 15637881001)) (node (lf 12752191664) (lf 3391845) (lf 12752191664) (lf 12752191664))) (node (node (lf 7379454317793767374980) (lf 1818843) (lf 139646433427500) (lf 7379454317793767374980)) (node (lf 1261708) (lf 8121147479) (lf 981886979388637242) (lf 1261708)) (node (lf 7583703085) (lf 3522869) (lf 76972458213388) (lf 7583703085)) (node (lf 98531217821735768159698950) (lf 3441009) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 5435957263) (lf 1818840) (lf 7516880948) (lf 5435957263)) (node (lf 11208532131) (lf 8523604031) (lf 117653516222540) (lf 11208532131)) (node (lf 101717107859607) (lf 3342661) (lf 118753900298300) (lf 101717107859607)) (node (lf 15638077641) (lf 3441023) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1597587) (lf 12396716465226405969936) (lf 102262634922028) (lf 1597587)) (node (lf 10182836929063844724740) (lf 108807751488355205487591464) (lf 100061195894838) (lf 10182836929063844724740)) (node (lf 3825606697) (lf 3244301) (lf 7517012046) (lf 3825606697)) (node (lf 4228341815) (lf 3227993) (lf 4228341815) (lf 4228341815))) (node (node (lf 335889) (lf 1777753) (lf 117655797940268) (lf 335889)) (node (lf 12416393367) (lf 1040495) (lf 1144014369366769718) (lf 12416393367)) (node (lf 24741897609229) (lf 3211559) (lf 1144031961552814166) (lf 24741897609229)) (node (lf 13356277955) (lf 3539301) (lf 13356277955) (lf 13356277955))) (node (node (lf 1812062219) (lf 52232909938767) (lf 102259682132020) (lf 1812062219)) (node (lf 2214813711) (lf 7986798647) (lf 963872582892437562) (lf 2214813711)) (node (lf 3959873587) (lf 3211577) (lf 84669039607834) (lf 3959873587)) (node (lf 5973286983) (lf 3424627) (lf 5973286983) (lf 5973286983))) (node (node (lf 3288604689) (lf 843875) (lf 117655261069364) (lf 3288604689)) (node (lf 88255274378863047984037892) (lf 17114579134) (lf 117655261069388) (lf 88255274378863047984037892)) (node (lf 11511025036863824265240) (lf 3293511) (lf 90163980304416) (lf 11511025036863824265240)) (node (lf 6107553867) (lf 6711246853) (lf 6107553867) (lf 6107553867)))) (node (node (node (lf 565253) (lf 6107619411) (lf 8053686316) (lf 565253)) (node (lf 819738705199775878) (lf 909387) (lf 100063611813942) (lf 819738705199775878)) (node (lf 11879653543) (lf 3293461) (lf 139646433427534) (lf 11879653543)) (node (lf 8523341883) (lf 3391835) (lf 8523341883) (lf 8523341883))) (node (node (lf 1253511) (lf 12691900403601361141784) (lf 119854821228588) (lf 1253511)) (node (lf 1269787) (lf 7584161873) (lf 963872580610654266) (lf 1269787)) (node (lf 11068316684945203691532) (lf 3440941) (lf 1144034160576069722) (lf 11068316684945203691532)) (node (lf 97926681115941660810297348) (lf 3309929) (lf 97926681115941660810297348) (lf 97926681115941660810297348))) (node (node (lf 1155085) (lf 8523604059) (lf 119852807847988) (lf 1155085)) (node (lf 4228128783) (lf 8121032761) (lf 102262098395194) (lf 4228128783)) (node (lf 11363446580124630417428) (lf 3440955) (lf 96763667513392) (lf 11363446580124630417428)) (node (lf 7047094345) (lf 3408249) (lf 7047094345) (lf 7047094345))) (node (node (lf 11879456911) (lf 1603338648727339044) (lf 119854284357684) (lf 11879456911)) (node (lf 1368103) (lf 3416479) (lf 119854284357708) (lf 1368103)) (node (lf 94905178124558541550665770) (lf 3490125) (lf 882795693092667428) (lf 94905178124558541550665770)) (node (lf 51132458639373) (lf 8053686279) (lf 51132458639373) (lf 51132458639373)))) (node (node (node (lf 1613957) (lf 51132995510293) (lf 119852807913516) (lf 1613957)) (node (lf 963870385950048390) (lf 614443) (lf 100063075008566) (lf 963870385950048390)) (node (lf 12416524453) (lf 3211553) (lf 1144034160575987796) (lf 12416524453)) (node (lf 12819325111) (lf 3539291) (lf 12819325111) (lf 12819325111))) (node (node (lf 1646737) (lf 104576584825608357357961242) (lf 8053882924) (lf 1646737)) (node (lf 14698111123) (lf 974931) (lf 102262635069498) (lf 14698111123)) (node (lf 11142112670088564097038) (lf 3522863) (lf 1144034160576233562) (lf 11142112670088564097038)) (node (lf 56630687948871) (lf 3441003) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 79174300680324) (lf 14967070935) (lf 7516831796) (lf 79174300680324)) (node (lf 158331889188880) (lf 1040507) (lf 1144016568390123578) (lf 158331889188880)) (node (lf 93696104730989123407855654) (lf 3350935) (lf 104460248924220) (lf 93696104730989123407855654)) (node (lf 14027399365) (lf 3416479) (lf 14027399365) (lf 14027399365))) (node (node (lf 14027202705) (lf 15571148998) (lf 8053882932) (lf 14027202705)) (node (lf 8486322021408760414342) (lf 3383707) (lf 8053882956) (lf 8486322021408760414342)) (node (lf 94905178124557991190806554) (lf 3424597) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232238784583) (lf 7516618796) (lf 52232238784583) (lf 52232238784583))))) (node (node (node (node (lf 1138823) (lf 1712209) (lf 100063611633708) (lf 1138823)) (node (lf 10403111059) (lf 62129454227529) (lf 837769591349788726) (lf 10403111059)) (node (lf 7046766631) (lf 3293449) (lf 8053751886) (lf 7046766631)) (node (lf 33539064504365) (lf 3490135) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 1237127) (lf 122610110881991) (lf 981902372551442476) (lf 1237127)) (node (lf 3825475609) (lf 7449927759) (lf 9371927874227233570870) (lf 3825475609)) (node (lf 368683) (lf 3227941) (lf 139646433362004) (lf 368683)) (node (lf 1556664) (lf 3424613) (lf 1556664) (lf 1556664))) (node (node (lf 1006739467) (lf 1794202) (lf 100060658843700) (lf 1006739467)) (node (lf 10335977612) (lf 8121147447) (lf 102262098264122) (lf 10335977612)) (node (lf 11879645328) (lf 3359031) (lf 78071969841166) (lf 11879645328)) (node (lf 963880284776317062) (lf 3482023) (lf 963880284776317062) (lf 963880284776317062))) (node (node (lf 2214731789) (lf 1818832) (lf 8053751860) (lf 2214731789)) (node (lf 11141415075) (lf 115457101795695841518534718) (lf 7516880972) (lf 11141415075)) (node (lf 105015642742935) (lf 3162439) (lf 6644531260) (lf 105015642742935)) (node (lf 15638143177) (lf 3473791) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 106501) (lf 14027391120) (lf 1144016568389681196) (lf 106501)) (node (lf 10182981044251920580612) (lf 15638003880) (lf 963870381587398710) (lf 10182981044251920580612)) (node (lf 7046832169) (lf 3260685) (lf 8053882958) (lf 7046832169)) (node (lf 69823216705591) (lf 3277145) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 598033) (lf 66526426882133) (lf 1144031961552699436) (lf 598033)) (node (lf 14563877015) (lf 909391) (lf 100063612108854) (lf 14563877015)) (node (lf 26941055082509) (lf 3309863) (lf 117655798153302) (lf 26941055082509)) (node (lf 55531042021443) (lf 3408231) (lf 55531042021443) (lf 55531042021443))) (node (node (lf 9597722763) (lf 69825364451415) (lf 102262098051124) (lf 9597722763)) (node (lf 4228128795) (lf 7986667575) (lf 981886980865081402) (lf 4228128795)) (node (lf 31339638464533) (lf 3277113) (lf 6644269088) (lf 31339638464533)) (node (lf 7047028807) (lf 3506547) (lf 7047028807) (lf 7047028807))) (node (node (lf 5436088337) (lf 811075) (lf 117655797940276) (lf 5436088337)) (node (lf 88255274414891845003001860) (lf 8523817073) (lf 117655797940300) (lf 88255274414891845003001860)) (node (lf 11511308765289750265880) (lf 3342663) (lf 792723698397610020) (lf 11511308765289750265880)) (node (lf 6107521035) (lf 6711246855) (lf 6107521035) (lf 6107521035)))) (node (node (node (lf 1155205) (lf 51133264076869) (lf 139646433067052) (lf 1155205)) (node (lf 963853893275631750) (lf 909355) (lf 1144014369366573110) (lf 963853893275631750)) (node (lf 12416524455) (lf 3326229) (lf 119853479051348) (lf 12416524455)) (node (lf 516151) (lf 3440987) (lf 516151) (lf 516151))) (node (node (lf 1253509) (lf 119311374549144) (lf 1144034160575987756) (lf 1253509)) (node (lf 6107389979) (lf 7584161841) (lf 981886979388571706) (lf 6107389979)) (node (lf 4228259879) (lf 3457325) (lf 1035947768579670106) (lf 4228259879)) (node (lf 109964384813188) (lf 3342697) (lf 109964384813188) (lf 109964384813188))) (node (node (lf 9887652990688889487364) (lf 69825364418639) (lf 7516815412) (lf 9887652990688889487364)) (node (lf 6375612431) (lf 8120901689) (lf 102262635266106) (lf 6375612431)) (node (lf 11363464594523139899412) (lf 3473723) (lf 96763667775536) (lf 11363464594523139899412)) (node (lf 7047159881) (lf 3449251) (lf 7047159881) (lf 7047159881))) (node (node (lf 14026940559) (lf 1603336999258325028) (lf 119854821228596) (lf 14026940559)) (node (lf 6912663591) (lf 3482023) (lf 119854821228620) (lf 6912663591)) (node (lf 94905178124558541550665754) (lf 3457359) (lf 107758314094652) (lf 94905178124558541550665754)) (node (lf 12249052440094493458500) (lf 139646433067013) (lf 12249052440094493458500) (lf 12249052440094493458500)))) (node (node (node (lf 122887) (lf 12544200349672429731908) (lf 6711574572) (lf 122887)) (node (lf 2214797335) (lf 13355992208999971373098) (lf 100063611879478) (lf 2214797335)) (node (lf 15637749925) (lf 3244321) (lf 7517012052) (lf 15637749925)) (node (lf 17114325179) (lf 3318163) (lf 17114325179) (lf 17114325179))) (node (node (lf 1384601) (lf 104576584825608357357895706) (lf 139646433263660) (lf 1384601)) (node (lf 14698373275) (lf 811059) (lf 1144016568389828666) (lf 14698373275)) (node (lf 11142328850567661961230) (lf 3375413) (lf 139646433362020) (lf 11142328850567661961230)) (node (lf 98530627489893313900199942) (lf 3457387) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 647183) (lf 17114587355) (lf 8053702708) (lf 647183)) (node (lf 2617548835) (lf 1007707) (lf 1144016568390189114) (lf 2617548835)) (node (lf 93696104730989123407855638) (lf 3547567) (lf 107758783856700) (lf 93696104730989123407855638)) (node (lf 14564270277) (lf 3359103) (lf 14564270277) (lf 14564270277))) (node (node (lf 1204243) (lf 15571148966) (lf 139646433263668) (lf 1204243)) (node (lf 1384489) (lf 3178761) (lf 139646433263692) (lf 1384489)) (node (lf 1556667) (lf 3473749) (lf 1556667) (lf 1556667)) (node (lf 44535523106831) (lf 8053489708) (lf 44535523106831) (lf 44535523106831))))) (node (node (node (node (lf 1204359) (lf 62127843434573) (lf 102261292744748) (lf 1204359)) (node (lf 1220629) (lf 66527500738633) (lf 837769592960401462) (lf 1220629)) (node (lf 3825541157) (lf 3326217) (lf 117655797940302) (lf 3825541157)) (node (lf 1564735) (lf 3178841) (lf 1564735) (lf 1564735))) (node (node (lf 1368199) (lf 122610110881943) (lf 117654455762988) (lf 1368199)) (node (lf 5973155865) (lf 909415) (lf 100063075139638) (lf 5973155865)) (node (lf 3959791659) (lf 3309861) (lf 139646433427540) (lf 3959791659)) (node (lf 1556656) (lf 3457381) (lf 1556656) (lf 1556656))) (node (node (lf 1812045835) (lf 51133398294605) (lf 100062269456436) (lf 1812045835)) (node (lf 1212556) (lf 8523800663) (lf 102262635135034) (lf 1212556)) (node (lf 3691421747) (lf 3424567) (lf 81370504724500) (lf 3691421747)) (node (lf 1646665) (lf 3359091) (lf 1646665) (lf 1646665))) (node (node (lf 3288473613) (lf 1769680) (lf 139646433132596) (lf 3288473613)) (node (lf 55528894341157) (lf 2089182) (lf 8053751884) (lf 55528894341157)) (node (lf 1515577) (lf 3227975) (lf 122052435230780) (lf 1515577)) (node (lf 5302231115) (lf 3506559) (lf 5302231115) (lf 5302231115)))) (node (node (node (lf 172037) (lf 5839167571) (lf 119852807847980) (lf 172037)) (node (lf 83572884127876) (lf 909411) (lf 100062269636662) (lf 83572884127876)) (node (lf 7046897705) (lf 3195157) (lf 139646433263694) (lf 7046897705)) (node (lf 516155) (lf 3293529) (lf 516155) (lf 516155))) (node (node (lf 79791760605869320014184452) (lf 12691760790363645214744) (lf 119853479051308) (lf 79791760605869320014184452)) (node (lf 12416393365) (lf 7584211049) (lf 1144014369366868022) (lf 12416393365)) (node (lf 33538124849165) (lf 3326247) (lf 119854284439642) (lf 33538124849165)) (node (lf 55530505183301) (lf 3211625) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 10403029131) (lf 6376087639) (lf 102262634922036) (lf 10403029131)) (node (lf 6375612443) (lf 66528440295481) (lf 981886981401952314) (lf 6375612443)) (node (lf 33538661720085) (lf 3359035) (lf 90166597746724) (lf 33538661720085)) (node (lf 5973286981) (lf 3539315) (lf 5973286981) (lf 5973286981))) (node (node (lf 5436219409) (lf 811043) (lf 1144031961552699444) (lf 5436219409)) (node (lf 92370051022980) (lf 3162371) (lf 1144031961552699468) (lf 92370051022980)) (node (lf 12416639129) (lf 3375437) (lf 882795691481989156) (lf 12416639129)) (node (lf 51132458688581) (lf 139646432870405) (lf 51132458688581) (lf 51132458688581)))) (node (node (node (lf 1220741) (lf 51133264076821) (lf 6711525420) (lf 1220741)) (node (lf 7896026202252887867526) (lf 811083) (lf 100063074959414) (lf 7896026202252887867526)) (node (lf 15637749927) (lf 3522847) (lf 119854284357716) (lf 15637749927)) (node (lf 8523341879) (lf 3473755) (lf 8523341879) (lf 8523341879))) (node (node (lf 1253521) (lf 1794139) (lf 126450683117612) (lf 1253521)) (node (lf 50031738707987) (lf 62129454063665) (lf 102261292892218) (lf 50031738707987)) (node (lf 3288653839) (lf 3522861) (lf 119854821408858) (lf 3288653839)) (node (lf 13423386756) (lf 3359083) (lf 13423386756) (lf 13423386756))) (node (node (lf 9887797105876965343236) (lf 8523604055) (lf 8053686324) (lf 9887797105876965343236)) (node (lf 6375858209) (lf 66527500640313) (lf 1144016568390025274) (lf 6375858209)) (node (lf 1499191) (lf 3506491) (lf 101161714024504) (lf 1499191)) (node (lf 13490512069) (lf 3187075) (lf 13490512069) (lf 13490512069))) (node (node (lf 11879456909) (lf 108203214782563847118798886) (lf 1144034160575987764) (lf 11879456909)) (node (lf 88859811120682653817520134) (lf 3514795) (lf 126450683117644) (lf 88859811120682653817520134)) (node (lf 94905178124558541550600218) (lf 3244369) (lf 1044942872669356092) (lf 94905178124558541550600218)) (node (lf 12249052438445024641036) (lf 139646433067015) (lf 12249052438445024641036) (lf 12249052438445024641036)))) (node (node (node (lf 319495) (lf 12544200348022960848916) (lf 7516880940) (lf 319495)) (node (lf 2214797333) (lf 8523751535) (lf 963870383332311094) (lf 2214797333)) (node (lf 12416589993) (lf 3277089) (lf 8053882964) (lf 12416589993)) (node (lf 17114325175) (lf 3514795) (lf 17114325175) (lf 17114325175))) (node (node (lf 1646745) (lf 104576584816600607743361050) (lf 8053981228) (lf 1646745)) (node (lf 10335977612) (lf 13651140118577370775602) (lf 102262635085882) (lf 10335977612)) (node (lf 11142328850567661928462) (lf 3424565) (lf 139646433427556) (lf 11142328850567661928462)) (node (lf 98531217785703672605851654) (lf 3539307) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 79174434898054) (lf 17114587351) (lf 139646433083444) (lf 79174434898054)) (node (lf 2885984291) (lf 1007675) (lf 8053702732) (lf 2885984291)) (node (lf 93696104730989123407757334) (lf 3195205) (lf 108858295500860) (lf 93696104730989123407757334)) (node (lf 15638012101) (lf 3383707) (lf 15638012101) (lf 15638012101))) (node (node (lf 1812111379) (lf 15503769766) (lf 8053981236) (lf 1812111379)) (node (lf 2751782949) (lf 3211529) (lf 8053981260) (lf 2751782949)) (node (lf 12752216218) (lf 3490133) (lf 12752216218) (lf 12752216218)) (node (lf 52232104501263) (lf 139646432870444) (lf 52232104501263) (lf 52232104501263))))))
set_option maxRecDepth 524288 in
private def p11021 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x75c07843ad80f6161a1cfc39f075916e61d2835502f116de1a7833c87a306c41e845b5841e15fa177c0a905dd161613f858504f516ce03d81a68b5f06c42d74019823600621c1c30107050f4e1e982728b630f2c1cb45af836607d41b983a88b5b047400c45ab828e0c1a2d4c12702e5169e14181b287a70e7c1e945a3801a01a4178423d8b460bf202ac23d061601522d2c07f0119168e187808c86270c9c18945a1809a01c6038805e8037006c2d0459f842e02322cec20f060d166e0cc859985560b92111c20f0445165e0f481f6812b021404a415d828e05722cac19b02f9164e07382728b07063c09483a28af3039c0a84349836209d215fc349057d0be617c829c895f0a5c11c44a387c6162224fc06d01b5126e1548588844702441168222892f02a40494489824a0bea09ec05d055a04f2224c091059a1672100c1eb00ba0ab410043bf815a02621bbc44905ce12bc1df844906ee090c251437785ce12bc2568579092d0d761ae83768893125c2c984af0552160c12484ad0582096c24f849b041e112425382690afe122405ec0bd0301164e12e858281e306ac0784591836208740fa837106f9160e12484a30b22127c2568213093608b42c14385870a0c822c8c25f095e128c24b8249095a15e615482c10af1161608b80f88b0712441e084a68aff0b6c0c9814905ca0ef41f043c183620f022bdc0850156024a2bcc49b07aa0bdc1f3847b83320b9223ac28107610f0612383c104e111961f0839304e10f7e0c381a487b7014415d43d980a2017a1ebc12702ed0f56138849087a306cc1e7c21d06fe0ea21e6c11900310f1e12f82e6878b07ac11c43c1843a0dec1ca43bf84b2125a1ddc08501250ed612d8242876306c40d9427183d209c20bbc2df02ed0e8e16f858286770b7c232418983121652138c2dd067506ce13482708117003c04540eb802203aa076c01101d903a600880e88027004c0d94055801a015202bc00d00ad0166006805881ef007c07b408d801e02320dfc021037d070601081c0837b00840de41c38042070a1cfc3db07450c1e1ef830681c30f7c070434587be0d12186c3c106190de61e083b086d30f041bc436787820da2000c3d100010d761e8836686930d741a4434386ba0d0a19bc35d066d0c5e1ae8316870b0e7c1c2437f873e0dfa1b9c39f06e50e961e2859a867f0f5419f437b87aa0dea1b1c3d507490d6e1ad836287670d6c1da439186b60e421b6c35b06d90e761ce83b2865b0e741964327873a0c9a1afc3d906bd0b2e1eb82ca86530f5c19442bf879e0afa190c3cd057d0c1e1e382be853b0efc14e430587760a72070c32101c100be183802e85ff0c1401742fd85fe00ba178c2fd005d0006178800082e70b7c0b9417b85be05ea0bac2df02e905e616f817885cb0b6c172424185ba090211cc2dd047108fe16e823e84e709a4139427584d209d2181c0250b250aee01182ba85df005c18141c5804a166207dc02701f503c601481c4812b009404a4097804a025a04dc02501350266012809880bf008c02f405b802a016a047c017011d024e01280928033006407841b5803606d20dbc01b036d0b2e1778000854f031c060804f00b509de073813081eb09ac15382cb01ea09da0b6c0a102d911b60a88131066b0d041e2833488cb04a42bf4375878a0dd222ec151074f0e9c1e28340889f0e941ea833287fb161415f43cb878a0e9a180c3d1060200ba179c20905e600ba1e4c0ab00850ef61ed83c9057d0ee603580da876f0e24187c3d9061d0e2e1c583d107070c7406d434787aa0d1a1acc3d507960afa192c3d107150c261ec830885e70c041e88376847b0f44192417782ee090411dc35906ba0e6a097c12f089e08ec241819d833a0ba20fcc3d5070504be11e812f05ce120a097c457025e07a41798474825f11fc14f823d07fa049c23d826908ae0b7c14e83b7077a0f7c1e2835505e611d40fc826508ca081412381b1025d0dbe03d804285e7090c11ec3fd024e11ec134845708fe0b7c124823d08ea0bcc241829f04b611b422e8193058e079c2bd82e485e70bcc11ec4570b4608f217ac35d06b108f622b81e904920ff4093847b04d211fc16f82f5053a0ef41e28397016a08f217ac2a108b90bce12e847483f3064c2bc412f84d20e841b78275025e07e215dc07300bd060e0cd8182847706042cb82ab05b608ec17983b90b3d08ee2d281810166066415582db0b220f8417282bb04760e5c17a83bd0b3d169622b85a3848e11922d0c1df0085167e22b83fd08f607a4092826905390446088802e8b3b084c111459b877a0a721ccc39907051666042809a8b2316442418249033a0baa2cbc0bd08e90e661ea83e282df05bc0d242fb85f60edc14e42f785ee0e621c9c3db07250dc61e2837086770844123823885f30be419d45958252052c0bd4593815a024a2c8c25908b90d360a081a886730f1419c43038102023a07cc02701f105b60b6802f069a04461e0830281df006408880ee8b1f009c08980f88b1b005c057804281df038c077458b804e0454021432387b20c8a1b2c3d706c9162616d82c9032e0b922c3c1e3008516161e583d506a50d3e1ef834e8afb09a42be4583816a05ea2c0c3e106a30f6c1a8457f829205ca2bec0e704e915ee14e83e107b60ee22bcc2dd016a05da1eec3df07b9) (ReplayFast.packedGroup 6 0x6de13885b1076106be11383be82d700340fd40a1814205340b5411582360a3203fc52101ce0fe40a48127030a04542c982f50bd205ec1d083ab0142042c1a7833702f204c4099807f0b4a08f418881c7061a06f40d781b70ade16b42bb4025802a00941e441f3802a16e40d341ef83de07cc14a829c802f051c1e24015802e005406343c584d20d621c2c213070a11221dbc0e7048e06c42b9431384d20bec198827685eb164c0c285ea81bb06c42be402d86260eda015c0dd005a00ac1968327073a03dc2c3816905110b960e4811083f707ec17e42a98246006a0cbc53d032e120214ac337026509562c984af0b51065e0738440822b149429382830a4103e608a80f88313020424b413f827e062426c8193032e095429b85230422094c27f812f087e07a40c283d6831306242ca84ac832f095429b80b509b202cc0c4818309590626291813f0a220aa4164819704aa14dc129817509fd04fe2888541027e0f1c296413f84aa14dc12881eb027e13642a08307095a02d4109824107360bd40c4413f833a150209dc13f052a04ea12ac5d90a82090c288825b0a5a02f426c819308fe095421f4257858e095c17243a5830a04ba12ac5a90b0209521ccc21106b10476077827f023a09f2175c19f05d50c1e0cf82e8826304cc0338130853709c415e839705a20f2c1d8412b853604aa10fc2110362091c10f42a580f608320fbc2110bc904760ec811d051904ae09581f6852f09c42d8834884e70b042f3424b8426092c1e2425983d20e9212ac2c704a9062e01c828c82f7164c073845c82e705040d34035806a05ec162814b05be0b9c2ec82e9078e0924139818703160a5c12c842f0a5206140b94259858a052c16f830704b2083c212429788e20a5c234418b89e2103c12c845282f7056c162814b05be05ec12183b50492062c152820f07f605ca152c15b0a5610b412c846e852f083c183417b83160a9201ac2c502f60924173821102b60b140a582df02ae0a5c1cc8419030e06940d3811f02e200d405785b888330614108815b058a052c16f85a904b20d4c27e8359048e15920b9c18b058a05ca1f4c03f07d10fee14b818507310fa601b820c84e70ba40c382728733110421e830708290a960ad8533086a096423b4297890211f4183845884e714bc218847304b3052c0b480e70b5206142f6835284470b7c09383a482eb1194172415b82b60bb40ba8463030a107a0bac15b05da05d40c284390822088c152843084470bb41da84290832088c1cc825882eb0bb422a83fb08f209a414b845a82b7056c0ba82ed083e10c421c82a50821056e0ba82ed031a0b140a582df0ba60d4c19f827307d2118c0b4815b02a10fa6108835904d2159412384f884e714bc2f1847282eb0634162814b048a090c059824902ea0bd41f4846b05ca0aa4139446b85da0b14121825b08d5056e17680e70a3903960ad80f301c909ce176814b083209cc285446b88d6095422d427384e6174a12ac2a904aa0b922c7c039006e05c223ac58f0351020e04182f8869b059c1a6432184d206c4190439f8152025a0aec16902b90c1e134830681eb03d41cf8474852f0aa412c829707c917b619f815087fb047c2c643a3806e0512183c3070b4d088e12b8222852f0b7c09381e7074905ee0c5814b05be084405a817b04820a6c14b83fd074505ee0c5814b016a05ea2f5c44f04ed068e0a081a28bd3039c2c983a702a916de0a4812701ce05e42db81548bcf094c232859a854b07a413482db055604a415282fb05a20e841d8423986b20e5411c45e3829206142d4827381ce09ca062c0b3018916ae2d383930741160e0bc84af869e0e82244c0b505be160c0bd83530bc609021c9c2ad03ce0bea1c0c1e9091105ce0a58223041e05cc1c04351872612ba0b9c2df06a205cc1de43c183b606da182c2c50b550a960f48247042209a40d882a506090af610883c0854b0dec10e429984d60a940f583a482e70a6415e81728bcb06c42f2408b80fe022a2f2c21f018a165a158c1b104d207a412383cb06e20e941d882b103e90c8610e837f0641165e12385968b4f06c42d340c580a6021c062423b8476177a2f1c29706b11786041808e82f70b7c1ca839b06b20bd414c817a8bbf091c2ef4177816a05da2eec247036217742efc21103d208fa0d9c24703650c1e18383a08bbb16c413a41b3850608440d881e9036616c411f45b9818e01dc15342f98162023a09ec1eb05f204f2140c2df0b7103d614080f48bb70a8c15585248bb3097412145d784a6145a2d4c149030a16a2139c35506a60f2c19f827305a605420d1c1670345088e16682228ba7052c2e943b781420eda070c26f01c117560f181b483bf077c0da40fb822e03ea24dc0af011d096612c849a83130b7c0c445d3824e06340b9420184a2080211dc23b02f11746090828c8b9f074403782f081d7037407545cd80ea0f622cfc07f0146167a2e5c02d01b5172603c805a875b04841d645c780f2031a118c38d046107ee18481bc800b07ec00245c586da00ba2e1c2d1046109e604280be81f709e407d40998156088404c45c18356075c0da41bd808e015a002c1c90379000e0018005008516fe04f85a4847b003c11e45bd815a02521dbc07f029a022a046c07f0146085c04683b7045d16ee04283028b0f03fc06e80ec81e3)) (q (ReplayFast.packedGroup 6 0x6dc15e8297072e0e5408481d506e20dec0fa8597043e01a405182fd005e0c8c1d980df038e0bcc0d9829b0515037e06f812b01d103e6123826304ca08ac102819081eb0844093814903f605e41aa835707960bdc2be821b047d03960a980e5053e03d40f080f904d20bb42108253023a16242ca849c823b05140a540f982a603d407282ed0a3d03d60a980f5025e03e429884fb048e05c42ca84a881f303d40a980e501f210cc09284f5036209a416d812f0afa0e841c9850881f309a40a9829f01f2091c0d8825304e20a5c1cb82f706e209641f3812b0b12165420240f98826050c0a9841304d20664092813d09bd03d612e80e5831e054c09f817d0b2a0b040c38377033a13cc239852f086205a40a380dd01ea0e8429a8345023a039407c419d85820b6c108827309f21154158825307c2166a0c7c15303c2107c0a585d70a3a16541348377055616240a2c125028905c6129817081f3161407c827d050207642e881a8831b0fa4133414b831a13a40a583c70339052e0c681530962139c16184e90406067c245814b0bb2078c1278213031d080e0c682e909d1078e28c851703c6145c28c85150506078426182e9030e118412a841a83c3054c0f0851883c70bb428d41e185da145a047c0ad011d001e00383fc837f001c154408f800e0782021c00705e9006e003801a8067001c2c640318086001e0198031000e023a041c0c30106031a0c8c21103d216420b8c2110592051c0b8411783c6045a040c0810935053e138839506f60a5c0a7821e8303085c117417384d216aa06cc2e704be03640c08235054a099a0b8c1710405005e11880170b2a05cc0c88249049a090c27a4191858e04bc20984bb030a06420b9c2c705da13e422a8411097208e409381850bc60ccc0c3817304ed005e00b818d89ce0bb42724017802e124400b82ed0925005e1188017031a04fc116824d05b613e413481bf08a9063609f815b097202f427940178462005c176829f041e0b1c16d84f5017a12ec27d818d029609a41ac83e304ad005e14f8231041e0b6c12682ed025e13ec00b84a28473139411e84f8846313b4275819d05da13ba0cec19d096613b4174819f04a106fe0a381be8327064c2f1415d858a0572105c445006a115a101c2030b1108261bc8230840f130410384bc8393074c10541bf859a0e120b8c291047101060e481bf06ba082201fc03f008205c2140c123051a00fc0b8420b856e082a13fc0e702650976176815282f705ec12a4017859a005a0c1c183050605ee0c3817a84a3138c01a848c84830b0416384ca847b083c0fc420387c60f841a8829c836b0a0c2c94191832206d419d40f981f211d2100c1490225062e14f820f058e09a42bf403b8076062a027c079009d07e616f8292811f023c15341b58b020c42033c14308190166033805883670b7414c40a1820e02820b5c1db036903ae07f80ea827b0ab409e406580ca05aa0b6c00f02d902c6058805b8366023a027c04f00b5075e040839e837701040dd4037807600dc11a41bb807a08d20d1c0ad034504ee09080228227049c1404027804e044c0214023804604ea0dcc1db000701e400140298052075c0214059825a01620d9c00900b5000e00185c88347021404b4183850609520bdc149030a0a540d1817a82ef07a40bb41298252060a0cac07b03c608320b4c37702d204fa0c0c03d0745057e0738277089e0d220a2c25907c904ee0398042822f009c08b804281e715e41d3857c81b300ec020814480ff119c211807f0991029e24281470895017602e843d08760bb421c405d814e017412e842e814f029c1758402814f10ec0ce8407006a107202ec05d078e109a02ec41700ba0ab40f5825107d60fb40c08397072a0e6c19c8375068e07e418b8201040607240dc81bb086e09fc07983070806065404882cd047a04ec06c815f014e01bc0cdc10b07050606109841703d6094412080b5033a101a0a9c19d02a6119c22c847d0902066c0598180833702f40ce815308ee06cc241418385460bea0bfc1b1079e0d220a9c19d02a610f40c0819d08861054059819d088202f421a81b30845054e05e819d02a614cc29e853f09fa0604059817d0a42066c2ef824709560e540a1814702d20b1414e8559034215520a9c19d01ce05fc05981530306149c2ee85028307054c0bf80b301ce06740c185250bba14020c1c5950506164c1d082dd01ce09a40ce818304220c142ee849483070b7427485db0701054e07380bd033a14e429d82830b260eac1a18595094a051c0b482c502a60b64043822b054e171c133417f82fe061c13480bd033a060c29d813f024a0a8c0a1813d0a25060e0c180bd033a0cd429c8377028e0b141b782dd05a214942808211048e0c821b7c2dd04d2164c1d083050422149219ac18301ce09a405e819d0506164c1d083ab06860cd425282dd024a0a8c17d81e909290cd60a3816902a6021c060429382920f12147c20504c108e6149828f04710bc6007809f00d60bc2188c1910b310b661e982d884b30b7412c430d82aa0cd40994015802a16e217ac01507590a9e00a82a685cb00542c54043802a010a158c269028e0ef20f0c01503c20dba0dec02103790a7616e8398852b049c17a423d849e11220fdc1850b6d04f616e813c831f063c24441c785ba0ac20dec06d05c9) (ReplayFast.packedGroup 6 0x2642ab4009800615842b181d10012004c0c4800b044203c2005c5630a8e152c04685648013004c0c48547001e001c2a980030ac201bc023857b0b7607142a685570ac6088408581d100460e3c1c68327073a06f408880a1013e157c00f854f0ad2154407180fa8007000c2b180130606002c0b5400383b6001c2a980470a9a0024001800d0156155c00885c10abd004603580210396066a006c013031200c41dd8079017d000e007800d0a8e150c0548002801303f401e80390a9a076c0038553002609bc13683bb012606242a5800900fa151c008800f0aae06fc17285690aa2075400f805f05e2151402582ca802300240088569022e154409b805f0a8900462a3854b013e0ebc187859f0ac9001e2a680110036155c009800703ae151c00e8563011e068c07e81190a9600ac2a74025838a152a00ec0110036155c009800703ae151c2b28217008e0b54078855f039608cc1c7839d013e06542b440078022006c2ab81db003a001c2b1401d80f602b40478043004e03f408c85690aa200a42a7401b823e0092003c01103b6001c2a382210036008c0ea801d0ad1008e02381810ac9007600881cb0abe06ac2ea401b8442011c1c78387064a0e741b2831d013e15a42e5826d04d607042af81ab03bd001e110807b008e02a400380430062009c2ab856901fa04642a8854f0052158c16b81d50412027a008c011003608842a685610ac6074403680130312158c2a680470a8e15941c581808037153400d8545003a0214065854a803b004c04d401b8036150c02682ba8037004c0eb809b00a609e2008c54d0036155c2b080ad03ba00442b4813b0a8a08d4113808a802302b40368013008e09bc136810f03a600442a781190062008c03b85450a86007400685a3008a0224165807d012d00460878013002202240d181d70a96151c015c02d014100a6008826b04d20124044802b06d5006e055811f003606fc01485690abe153400980410312151a020c56100da09b413580570a8616842a281fd0566010202bc08700a602ac00983bb017d006e03985450a9a034c0d0855a8027019c2a88013015605842ad80570aba018407e8105020215a42a9801b00e602042a6406185de151c00780570aba004c0338551003e01a42b18157008e09bc13580f706520cb4030811b00ea154c012856103a2168c17f854300c60252012c1db00f6009203ac01300c2046c0ab826f04d6019c2a880f706520bbc2a3800f00ae15740b0855b003e01a42b180470b9e15840ed80250a9a01d4040c0d30a8901860ab826f04d6019c2a880f706560c8c02b855d002602ac034856304d2153c075806103a207542b085690086048c2a981b9025a150a030c15704de09ac033855101ee09a400982ef065e0ecc1968547001e015c2ae80ab003e01a42b1804705fe01840df856905a20a2202bc01300ae02042a3405780d2158c0e7801302c2156c033855102ae011c137826b043202741b0835b065a0c5407b81010272154c2a2807307b2015a009c55700ce1544081815704de09ac07b832b0646004c2a380a10a9e01a42b1832f0766027c051c5ad0ad102861378269029a03b2009c0690ac6155c0ab826f04d6019c2a8810301ee0cbc1d9809f0ad20ca418c80a9002615742a680470772036c2a980610242006a009c15704de09ac033855101ee0cac1af80690ac609b413481cf002608542b2409f84d609a416b810f03aa0a2204ec26d04d20864009406782c6155c0ab826f04d2019c07782ef0a9e151c0a680ed06460d2c05040958b421512034c069012a1544033c16300ce155a04ac069020603fc08285570a9e15a40f28114811703542b3406980d20bbc2de80c080d3055c137826b00d2154407b832f06da0bbc1368221044e08a42b3855f000a070c2b081ff0a8a16842e680be80d301a42a640898452157c0108047009207342e24069815a05942ad8069019a02542a54069844e035c2b340678206041c2a880ef0a9d015e2d2854a809309b413582210452157c0e681c0808f153404e8549013e151c05280810aad00be03384da80030124017815300fe01a41fb83f5082a12f40738149030a049c04580b904ee04c4099810d0146011c02b8089061605540fd8341067a02dc1e5834f04ea16a40d68001026a038205cc1850292039c1088333067e07e40a882cf0a05028e09381850292039c10883010616028c05c813306660cc419f81f9069e05442d482cf02b205b205cc04700ad028e09381850292039c0fd830d0172015a045c2870a05011e0c2804703da03d2034c15300fe084401781e90362091c03480e701ba0a5c0bf83a9049208ac1b9828f03e901a602484430506110202ac0e7048e03742ee83a901660dcc1bf81f68093012401780550742164c20a40558092015403481eb09c101a613482dd00d208dc0724069825212f2024c04900d1015602a8069846e039403f40558a0201261238211036e0f440f485af040a08ac1248260805f116423381e9048e0844017824900920f442d7822b051d012622c845f08ce01241cb85df06fa087c051808b062a0e440d88211048e08740ea824b0b8501262338247036207a41e58371069207d42cb810900d203a4024812b00aa037a074c467038e1202051c211048e06c410f80a3043900be2338247036207a41f783f104e2))) (q (q (ReplayFast.packedGroup 5 0x5e4287835503ce0a84003401f8036054c03f80050042005c20683ff00ba007c16f814904d2169c1d0824304b610b4161859c8043006c00b815309b612042208185024e0524292853d032e03741d083ab069e0cdc1a1817904fe03140aa4001800206c423b84d102920614079816707be178a00fc05d000210d200dc2e9033e036417381a904be00fc2c782a7041a00cc0dd8266802f054c00b801f000a052c25b8035060e006a00fc4fd002f054c00b84bd060e176425a800505d2112c24282c5014e0b741348187078e08c40488213057e057200bc017000a052c01a82e9003e067c1418376803f00140a5803505d2061c0cf801104aa100200bc005082a14040c18458802b05240da8127030a160a003c1850006088a002c00705be0014097813f0032005400b81e30a3e10840f48127074a007c0a08295055e0c4a00ac019000e04bc0a4813f07e6104c27d8127074a039c2b5801f028200542368295010e043c052828503f60194186401f81ce069c2b68187056a095200cc3cd003206a200bc007025e0524002801700ba14c409383a5003b02d411d4017825e00140d880170866091c07c8249057a053c11585750782099a00bc1b1000e04bc0a48127074a057c1a680f2800f001400384cf098e102c25d84d500aa04ba002c007000a12fc0028243049204bc09f85d904b6144c283850503161432002c3b5000a04fc1508243049204bc0038017003a131c20584d5048203741d083dd08f5007600e826900060e9402e401d825e0524002801703ce04fc15082450166090c124801d084210ac16385b4803b0e940894005827e0a8412280b3025e001c2ec853f0a06110c26e800504d2079c100401b894e123c00d84ab0bb212840a98487088e0b9c24c805d05d209241088127030a061c0bb401b85da12a2009c015015e1782008c4550296001c225820b05da0c1c22c400f84d209ac27b400d85da14ba005c2ed08c6107c28e8193098900261238190800f02f40724005825e13740c284428007001c2b2800300120f6c2a980050a9a150c2b081f100da011c24f831b063e0c241b480590392028c2a740058012000c02880708007153400180050a9100262a680030a9203242a540078a9a000c2a480c901a2152c2e68544800b03442a240038a9a004c00185630b7606bc2a580cf0acd000e00981890a8e000c2ae8047039e086404e835f06b60e2418a822f0b7e08840124003800e154c023854d00060c7c1dc400380061584009826d06ce00241df81af044208a42b380050abd00261b380130312151c2a6800f000615840038553008e09b4135856303a200242af80110382) (ReplayFast.packedGroup 3 0x1c208800983d2091c00482d10b5d0056176841e8027004c0f980c302de16cc02d400d802e001407280010032003417684cd08e6005421840178486091412d80bb0036031c153804f002d006e2f082f90319004e0d380130349005e01b8266802b0b6c00a82e10bc500561348149024e039c0bd8185030615c427981ef05a603ca003c00505da000600b80210036054c002807f003e000422884d7050603741b183c3040e1304150802f0571000600f801b02a601fc00b8005024e001c000853308fa05240c2801c800f007c09382df0036054c03f80170042001412280b3000e11f40b9845e800f049c0a48185002a)) (q (ReplayFast.packedGroup 2 0xec11281a704f6061c1558175002212e4007857e801302c41534003801a08dc0728001000e000c1e084b90006001c204800d0032131422683b709a5000e0038015000a002c002815b05820814006800902920614001829d06a60e542d4818705c6004c1ea400988aa002423c4015800a0174102800d002a) (ReplayFast.packedGroup 1 0xe0004001800d046e001407282c104ce0994005808304920844004803700ee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11021 : (runProg 5 (evenMask 217) (s11021,get4 s11021 0) p11021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  intro h15 h23 h62 h64 h78 h87 h94 h96 h103 h112 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u126 (R u112 (R u78 Z2390 78) 112) 126)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u126 (R u118 (R u117 Z2781 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2784 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2787 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2788 117) 118) 126)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s11021 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2001,(R (R Z5090 u86 86) u102 102),(R u1 Z18 1)⟩,⟨(R u65 Z415 65),Z2668,(R (R Z5414 u90 90) u120 120),(R u65 Z415 65)⟩,⟨(R u4 Z976 4),Z3353,(R (R Z5704 u102 102) u120 120),(R u4 Z976 4)⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z3718,(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z2189,(R (R (R Z5154 u86 86) u106 106) u124 124),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z560 4),(R u53 Z2809 53),(R Z5482 u114 114),(R u4 Z560 4)⟩,⟨(R u68 Z1015 68),Z3477,(R (R Z5778 u106 106) u114 114),(R u68 Z1015 68)⟩,⟨(R u96 Z1637 96),Z3775,(R u96 Z1637 96),(R u96 Z1637 96)⟩⟩,⟨⟨(R u68 Z173 68),Z2321,(R (R Z5189 u86 86) u120 120),(R u68 Z173 68)⟩,⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R u57 Z3000 57),(R Z5541 u103 103),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1182,Z3568,(R (R Z5870 u120 120) u124 124),Z1182⟩,⟨Z1789,Z3823,Z1789,Z1789⟩⟩,⟨⟨Z334,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R Z5374 u90 90) u106 106),Z334⟩,⟨Z833,(R u64 Z3220 64),(R (R Z5662 u102 102) u103 103),Z833⟩,⟨Z1373,Z3639,(R Z6545 u94 94),Z1373⟩,⟨(R u68 Z1862 68),Z3882,(R u68 Z1862 68),(R u68 Z1862 68)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2055 u48 48),(R (R Z5111 u86 86) u120 120),(R u65 Z28 65)⟩,⟨Z456,Z2690,(R Z5427 u120 120),Z456⟩,⟨(R u4 Z986 4),Z3373,(R (R Z5729 u103 103) u124 124),(R u4 Z986 4)⟩,⟨(R u23 Z1564 23),Z3726,(R u23 Z1564 23),(R u23 Z1564 23)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2224,(R (R Z5161 u86 86) u120 120),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z574 68),(R u53 Z2820 53),(R (R Z5496 u114 114) u124 124),(R u68 Z574 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z3498,(R Z5790 u114 114),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z3782,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z2401,(R (R Z5323 u90 90) u120 120),(R u1 Z181 1)⟩,⟨(R u15 Z706 15),(R u57 Z3012 57),(R Z5550 u106 106),(R u15 Z706 15)⟩,⟨(R u57 Z1242 57),Z3579,(R Z6193 u94 94),(R u57 Z1242 57)⟩,⟨(R u4 Z1825 4),Z3835,(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩,⟨⟨(R u4 Z347 4),(R u57 (R u53 Z2512 53) 57),(R Z5382 u90 90),(R u4 Z347 4)⟩,⟨Z885,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),(R (R Z5671 u102 102) u106 106),Z885⟩,⟨Z1398,Z3647,(R Z6561 u94 94),Z1398⟩,⟨(R u53 Z1879 53),Z3886,(R u53 Z1879 53),(R u53 Z1879 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z2089 57),(R (R (R Z5134 u86 86) u102 102) u120 120),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u15 Z512 15),(R u53 Z2727 53),(R (R Z5450 u102 102) u120 120),(R u15 Z512 15)⟩,⟨(R u68 Z999 68),Z3417,(R (R (R Z5747 u103 103) u120 120) u124 124),(R u68 Z999 68)⟩,⟨(R u23 Z1568 23),Z3732,(R u23 Z1568 23),(R u23 Z1568 23)⟩⟩,⟨⟨(R u68 Z160 68),(R Z2267 u48 48),(R (R Z5168 u86 86) u120 120),(R u68 Z160 68)⟩,⟨(R u68 Z587 68),Z2865,(R (R Z5522 u102 102) u106 106),(R u68 Z587 68)⟩,⟨(R Z1098 u54 54),Z3527,(R (R Z5825 u114 114) u124 124),(R Z1098 u54 54)⟩,⟨Z1729,Z3797,Z1729,Z1729⟩⟩,⟨⟨(R u65 Z212 65),(R u15 Z2416 15),(R Z5339 u90 90),(R u65 Z212 65)⟩,⟨(R u15 Z710 15),(R u64 Z3069 64),Z5565,(R u15 Z710 15)⟩,⟨(R Z1310 u58 58),Z3591,(R Z6409 u94 94),(R Z1310 u58 58)⟩,⟨(R u4 Z1836 4),Z3854,(R u4 Z1836 4),(R u4 Z1836 4)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z2581 u54 54) u58 58),(R (R Z5391 u90 90) u114 114),(R u68 Z361 68)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z3321,(R (R Z5681 u102 102) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1444 u90 90) u124 124),Z3675,(R (R Z7527 u94 94) u110 110),(R (R Z1444 u90 90) u124 124)⟩,⟨Z1939,(R Z4311 u90 90),Z1939,Z1939⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z2151,(R (R (R Z5144 u86 86) u103 103) u120 120),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z544 u79 79),(R u53 Z2732 53),(R (R Z5467 u106 106) u114 114),(R Z544 u79 79)⟩,⟨(R u68 Z1008 68),Z3469,(R (R Z5765 u106 106) u124 124),(R u68 Z1008 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z3739,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩⟩,⟨⟨(R u68 Z169 68),Z2316,(R (R (R Z5179 u86 86) u114 114) u120 120),(R u68 Z169 68)⟩,⟨Z619,(R Z2882 u54 54),(R (R Z5528 u102 102) u120 120),Z619⟩,⟨(R u23 Z1146 23),Z3540,(R Z5834 u120 120),(R u23 Z1146 23)⟩,⟨Z1765,Z3803,Z1765,Z1765⟩⟩,⟨⟨(R Z254 u14 14),(R u15 Z2421 15),(R (R Z5362 u90 90) u102 102),(R Z254 u14 14)⟩,⟨(R u15 Z730 15),(R Z3076 u58 58),(R (R Z5581 u120 120) u124 124),(R u15 Z730 15)⟩,⟨Z1348,Z3596,(R Z6517 u110 110),Z1348⟩,⟨(R u68 Z1854 68),Z3868,(R u68 Z1854 68),(R u68 Z1854 68)⟩⟩,⟨⟨(R u68 Z373 68),Z2649,(R (R (R Z5404 u90 90) u114 114) u120 120),(R u68 Z373 68)⟩,⟨(R Z964 u87 87),Z3339,(R (R (R Z5694 u102 102) u114 114) u120 120),(R Z964 u87 87)⟩,⟨Z1472,Z3692,Z1472,Z1472⟩,⟨(R Z1950 u54 54),(R Z4587 u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2003,(R (R Z5096 u86 86) u114 114),(R u65 Z20 65)⟩,⟨(R u65 Z418 65),Z2677,(R (R Z5416 u90 90) u124 124),(R u65 Z418 65)⟩,⟨(R u4 Z978 4),Z3355,(R (R Z5706 u102 102) u124 124),(R u4 Z978 4)⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),Z3719,(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z2212,(R (R Z5156 u86 86) u106 106),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z561 4),(R u53 (R u23 Z2810 23) 53),(R Z5484 u120 120),(R u4 Z561 4)⟩,⟨(R u68 Z1016 68),Z3489,(R (R (R Z5783 u106 106) u120 120) u124 124),(R u68 Z1016 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z3776,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R (R Z2342 u101 101) u105 105) u110 110) u125 125),(R (R Z5191 u86 86) u124 124),(R u68 Z174 68)⟩,⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R u57 Z3002 57),(R Z5543 u106 106),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u23 Z1186 23),Z3570,(R Z5989 u94 94),(R u23 Z1186 23)⟩,⟨Z1791,Z3828,Z1791,Z1791⟩⟩,⟨⟨(R u4 Z341 4),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R (R Z5378 u90 90) u106 106) u120 120),(R u4 Z341 4)⟩,⟨(R u65 Z840 65),(R u64 Z3221 64),(R (R Z5663 u102 102) u106 106),(R u65 Z840 65)⟩,⟨Z1375,Z3641,(R Z6549 u94 94),Z1375⟩,⟨(R u68 Z1863 68),Z3883,(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2056 u48 48),(R (R Z5112 u86 86) u124 124),(R u65 Z32 65)⟩,⟨(R Z461 u14 14),Z2691,(R (R Z5444 u102 102) u106 106),(R Z461 u14 14)⟩,⟨(R u4 Z987 4),Z3375,(R (R (R Z5739 u103 103) u114 114) u120 120),(R u4 Z987 4)⟩,⟨(R u15 Z1565 15),Z3727,(R u15 Z1565 15),(R u15 Z1565 15)⟩⟩,⟨⟨(R u4 Z153 4),Z2242,(R (R Z5162 u86 86) u124 124),(R u4 Z153 4)⟩,⟨(R u68 Z580 68),(R u53 (R u23 Z2821 23) 53),(R Z5498 u114 114),(R u68 Z580 68)⟩,⟨Z1082,Z3500,(R Z5806 u114 114),Z1082⟩,⟨(R u65 Z1689 65),Z3783,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u1 Z186 1),Z2412,(R (R Z5328 u90 90) u102 102),(R u1 Z186 1)⟩,⟨(R u15 Z707 15),(R u57 Z3014 57),(R Z5556 u124 124),(R u15 Z707 15)⟩,⟨(R u57 Z1248 57),Z3582,(R Z6253 u94 94),(R u57 Z1248 57)⟩,⟨(R u4 Z1827 4),Z3837,(R u4 Z1827 4),(R u4 Z1827 4)⟩⟩,⟨⟨(R u4 Z351 4),(R u57 (R u53 Z2518 53) 57),(R (R Z5386 u90 90) u120 120),(R u4 Z351 4)⟩,⟨Z887,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z5676 u102 102) u120 120),Z887⟩,⟨(R Z1415 u32 32),Z3649,(R (R Z7401 u80 80) u94 94),(R Z1415 u32 32)⟩,⟨(R u53 Z1885 53),(R (R Z4165 u86 86) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z2095 57),(R (R (R Z5135 u86 86) u102 102) u124 124),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z540 u79 79),(R u53 Z2728 53),(R (R Z5451 u102 102) u124 124),(R Z540 u79 79)⟩,⟨(R u68 Z1002 68),Z3418,(R (R Z5751 u103 103) u124 124),(R u68 Z1002 68)⟩,⟨(R u15 Z1569 15),Z3735,(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨(R u68 Z161 68),(R Z2268 u48 48),(R (R Z5169 u86 86) u124 124),(R u68 Z161 68)⟩,⟨Z599,(R u64 Z2876 64),(R Z5523 u102 102),Z599⟩,⟨(R Z1101 u54 54),Z3530,(R Z5827 u114 114),(R Z1101 u54 54)⟩,⟨Z1736,Z3799,Z1736,Z1736⟩⟩,⟨⟨Z228,(R u15 Z2417 15),(R (R Z5355 u90 90) u102 102),Z228⟩,⟨(R u15 Z713 15),(R u64 Z3070 64),(R (R Z5573 u114 114) u120 120),(R u15 Z713 15)⟩,⟨(R Z1312 u58 58),Z3593,(R Z6453 u94 94),(R Z1312 u58 58)⟩,⟨(R u4 Z1837 4),Z3859,(R u4 Z1837 4),(R u4 Z1837 4)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z2582 u54 54) u58 58),(R (R Z5393 u90 90) u120 120),(R u68 Z366 68)⟩,⟨Z917,Z3331,(R (R Z5683 u102 102) u120 120),Z917⟩,⟨Z1469,Z3677,(R Z7542 u110 110),Z1469⟩,⟨Z1942,(R (R Z4503 u102 102) u124 124),Z1942,Z1942⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2154,(R (R Z5149 u86 86) u106 106),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z545 u79 79),(R u53 Z2735 53),(R (R Z5469 u106 106) u120 120),(R Z545 u79 79)⟩,⟨(R u68 Z1010 68),Z3470,(R Z5767 u106 106),(R u68 Z1010 68)⟩,⟨(R u96 Z1580 96),Z3741,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨(R u68 Z170 68),Z2318,(R (R (R Z5180 u86 86) u114 114) u124 124),(R u68 Z170 68)⟩,⟨(R u78 Z632 78),(R u57 Z2921 57),(R (R Z5529 u102 102) u124 124),(R u78 Z632 78)⟩,⟨(R u23 Z1150 23),Z3543,(R Z5836 u124 124),(R u23 Z1150 23)⟩,⟨Z1782,Z3805,Z1782,Z1782⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R u112 Z2428 112),(R (R (R Z5369 u90 90) u103 103) u120 120),(R (R Z277 u86 86) u102 102)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R u57 (R u53 Z3116 53) 57),(R Z5583 u120 120),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1363,Z3613,(R Z6533 u94 94),Z1363⟩,⟨(R u68 Z1857 68),Z3875,(R u68 Z1857 68),(R u68 Z1857 68)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z2660 u113 113) u119 119) u123 123),(R (R (R Z5405 u90 90) u114 114) u124 124),(R u68 Z379 68)⟩,⟨Z967,Z3341,(R (R (R Z5695 u102 102) u114 114) u124 124),Z967⟩,⟨Z1473,Z3710,Z1473,Z1473⟩,⟨Z1982,(R (R (R Z5084 u86 86) u90 90) u120 120),Z1982,Z1982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2030,(R (R Z5099 u86 86) u124 124),(R u65 Z24 65)⟩,⟨(R u65 Z424 65),Z2678,(R Z5419 u102 102),(R u65 Z424 65)⟩,⟨(R u4 Z980 4),Z3357,(R (R (R Z5714 u103 103) u106 106) u124 124),(R u4 Z980 4)⟩,⟨Z1505,Z3722,Z1505,Z1505⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z2220,(R Z5157 u86 86),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z563 4),(R u53 Z2818 53),Z5487,(R u4 Z563 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z3491,(R (R Z5785 u106 106) u120 120),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z3778,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R (R Z2346 u101 101) u105 105) u110 110) u125 125),(R (R Z5315 u90 90) u102 102),(R u1 Z176 1)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R u57 Z3003 57),(R (R Z5547 u106 106) u120 120),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),Z3572,(R Z6061 u94 94),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R Z1813 u103 103),Z3830,(R Z1813 u103 103),(R Z1813 u103 103)⟩⟩,⟨⟨(R u4 Z345 4),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u4 Z345 4)⟩,⟨(R (R (R Z859 u85 85) u89 89) u113 113),Z3237,(R (R (R Z5668 u102 102) u106 106) u120 120),(R (R (R Z859 u85 85) u89 89) u113 113)⟩,⟨Z1384,Z3642,(R (R Z6553 u94 94) u110 110),Z1384⟩,⟨(R u68 Z1864 68),Z3884,(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5114 u86 86),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z462 u14 14),(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z5445 u102 102),(R Z462 u14 14)⟩,⟨(R u4 Z989 4),Z3376,(R (R (R Z5740 u103 103) u114 114) u124 124),(R u4 Z989 4)⟩,⟨Z1566,Z3729,Z1566,Z1566⟩⟩,⟨⟨(R u4 Z154 4),Z2245,(R Z5164 u86 86),(R u4 Z154 4)⟩,⟨(R u68 Z581 68),(R u53 (R u23 Z2822 23) 53),(R (R Z5503 u120 120) u124 124),(R u68 Z581 68)⟩,⟨Z1088,Z3505,(R (R Z5811 u120 120) u124 124),Z1088⟩,⟨Z1720,Z3786,Z1720,Z1720⟩⟩,⟨⟨(R u65 Z202 65),Z2413,(R (R Z5336 u90 90) u120 120),(R u65 Z202 65)⟩,⟨(R u15 Z708 15),(R u57 Z3015 57),(R Z5562 u120 120),(R u15 Z708 15)⟩,⟨Z1302,Z3585,(R (R Z6309 u80 80) u94 94),Z1302⟩,⟨(R u4 Z1828 4),Z3840,(R u4 Z1828 4),(R u4 Z1828 4)⟩⟩,⟨⟨(R u4 Z352 4),(R u57 (R u53 Z2524 53) 57),(R (R Z5387 u90 90) u124 124),(R u4 Z352 4)⟩,⟨Z888,(R u64 Z3269 64),(R (R Z5677 u102 102) u124 124),Z888⟩,⟨(R Z1419 u32 32),Z3651,(R Z7502 u94 94),(R Z1419 u32 32)⟩,⟨(R u53 Z1891 53),(R (R Z4167 u86 86) u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z2147,(R (R Z5137 u86 86) u102 102),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z541 u79 79),(R u53 Z2729 53),(R Z5453 u102 102),(R Z541 u79 79)⟩,⟨(R u68 Z1004 68),Z3420,(R (R Z5762 u106 106) u114 114),(R u68 Z1004 68)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z3737,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩⟩,⟨⟨(R u68 Z165 68),(R (R Z2292 u106 106) u124 124),(R Z5171 u86 86),(R u68 Z165 68)⟩,⟨(R u15 Z615 15),(R u64 Z2877 64),(R Z5524 u102 102),(R u15 Z615 15)⟩,⟨(R u23 Z1134 23),Z3531,(R Z5828 u120 120),(R u23 Z1134 23)⟩,⟨(R (R Z1760 u102 102) u106 106),Z3800,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩⟩,⟨⟨(R Z249 u14 14),Z2418,(R (R (R Z5359 u90 90) u102 102) u120 120),(R Z249 u14 14)⟩,⟨(R u15 Z714 15),(R u64 Z3071 64),(R (R Z5574 u114 114) u124 124),(R u15 Z714 15)⟩,⟨(R Z1313 u58 58),Z3594,(R Z6477 u110 110),(R Z1313 u58 58)⟩,⟨(R u4 Z1838 4),Z3861,(R u4 Z1838 4),(R u4 Z1838 4)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z2585 u54 54) u58 58),(R (R Z5394 u90 90) u124 124),(R u68 Z367 68)⟩,⟨(R u23 Z935 23),Z3335,(R (R Z5684 u102 102) u124 124),(R u23 Z935 23)⟩,⟨Z1470,Z3684,(R (R Z7744 u94 94) u110 110),Z1470⟩,⟨(R Z1945 u54 54),(R Z4509 u102 102),(R Z1945 u54 54),(R Z1945 u54 54)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z2157 u58 58),(R (R (R Z5151 u86 86) u106 106) u114 114),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z551 4),(R (R u53 Z2736 53) u54 54),(R (R Z5470 u106 106) u124 124),(R u4 Z551 4)⟩,⟨(R u68 Z1012 68),Z3471,(R (R (R Z5775 u106 106) u114 114) u120 120),(R u68 Z1012 68)⟩,⟨(R u96 Z1583 96),Z3756,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u68 Z171 68),Z2319,(R (R Z5182 u86 86) u114 114),(R u68 Z171 68)⟩,⟨(R u78 Z635 78),(R u57 Z2927 57),(R Z5531 u102 102),(R u78 Z635 78)⟩,⟨(R u23 Z1153 23),Z3563,(R (R Z5859 u114 114) u120 120),(R u23 Z1153 23)⟩,⟨Z1787,Z3806,Z1787,Z1787⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),(R u112 Z2430 112),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u23 (R u15 Z301 15) 23)⟩,⟨(R u1 Z814 1),(R u57 (R u53 Z3122 53) 57),(R Z5585 u124 124),(R u1 Z814 1)⟩,⟨Z1364,Z3620,(R Z6537 u94 94),Z1364⟩,⟨(R u68 Z1859 68),Z3880,(R u68 Z1859 68),(R u68 Z1859 68)⟩⟩,⟨⟨Z387,(R (R (R Z2661 u113 113) u119 119) u123 123),(R (R Z5407 u90 90) u114 114),Z387⟩,⟨Z970,Z3351,(R (R Z5697 u102 102) u114 114),Z970⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z3712,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩,⟨Z1984,(R (R (R Z5085 u86 86) u90 90) u124 124),Z1984,Z1984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2033,(R (R Z5109 u86 86) u114 114),(R u65 Z25 65)⟩,⟨Z440,Z2680,(R Z5425 u114 114),Z440⟩,⟨(R u4 Z984 4),Z3359,(R (R Z5722 u103 103) u124 124),(R u4 Z984 4)⟩,⟨Z1553,Z3725,Z1553,Z1553⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2222,(R (R Z5159 u86 86) u114 114),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z566 4),(R u53 (R u23 Z2819 23) 53),(R (R Z5495 u114 114) u120 120),(R u4 Z566 4)⟩,⟨(R u53 Z1032 53),Z3495,(R (R Z5787 u106 106) u124 124),(R u53 Z1032 53)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z3780,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z2353,(R (R Z5321 u90 90) u114 114),(R u1 Z180 1)⟩,⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R u57 Z3011 57),(R (R Z5548 u106 106) u124 124),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u57 Z1239 57),Z3575,(R Z6129 u94 94),(R u57 Z1239 57)⟩,⟨Z1818,Z3833,Z1818,Z1818⟩⟩,⟨⟨(R u4 Z346 4),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R Z5381 u90 90) u106 106),(R u4 Z346 4)⟩,⟨Z882,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),(R (R (R Z5669 u102 102) u106 106) u124 124),Z882⟩,⟨Z1394,Z3645,(R Z6557 u94 94),Z1394⟩,⟨(R u53 Z1874 53),Z3885,(R u53 Z1874 53),(R u53 Z1874 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z2086 57),(R (R Z5130 u86 86) u102 102),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z490 u90 90) u106 106),(R u53 Z2726 53),(R (R Z5448 u102 102) u114 114),(R (R Z490 u90 90) u106 106)⟩,⟨(R u4 Z990 4),Z3413,(R (R Z5742 u103 103) u114 114),(R u4 Z990 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z3730,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩⟩,⟨⟨(R u4 Z158 4),(R Z2264 u48 48),(R (R Z5166 u86 86) u114 114),(R u4 Z158 4)⟩,⟨(R u68 Z586 68),(R u64 Z2864 64),(R Z5505 u120 120),(R u68 Z586 68)⟩,⟨Z1093,Z3506,(R (R Z5824 u114 114) u120 120),Z1093⟩,⟨Z1724,Z3794,Z1724,Z1724⟩⟩,⟨⟨(R u65 Z206 65),(R u15 Z2414 15),(R (R Z5337 u90 90) u124 124),(R u65 Z206 65)⟩,⟨(R u15 Z709 15),Z3061,(R Z5563 u124 124),(R u15 Z709 15)⟩,⟨Z1305,Z3589,(R Z6361 u94 94),Z1305⟩,⟨(R u4 Z1833 4),Z3841,(R u4 Z1833 4),(R u4 Z1833 4)⟩⟩,⟨⟨(R u4 Z353 4),(R u57 (R u53 Z2525 53) 57),(R Z5389 u90 90),(R u4 Z353 4)⟩,⟨(R (R Z913 u86 86) u114 114),Z3317,(R Z5679 u102 102),(R (R Z913 u86 86) u114 114)⟩,⟨(R u96 Z1426 96),Z3671,(R Z7523 u94 94),(R u96 Z1426 96)⟩,⟨Z1929,(R Z4309 u90 90),Z1929,Z1929⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2149,(R (R (R Z5142 u86 86) u103 103) u114 114),(R u68 (R u65 Z63 65) 68)⟩,⟨Z543,(R u53 Z2731 53),(R (R Z5460 u103 103) u120 120),Z543⟩,⟨(R u68 Z1006 68),Z3467,(R (R Z5764 u106 106) u120 120),(R u68 Z1006 68)⟩,⟨(R u15 Z1572 15),Z3738,(R u15 Z1572 15),(R u15 Z1572 15)⟩⟩,⟨⟨(R u68 Z168 68),Z2295,(R (R Z5178 u86 86) u114 114),(R u68 Z168 68)⟩,⟨Z618,Z2878,(R (R Z5526 u102 102) u114 114),Z618⟩,⟨(R u23 Z1135 23),Z3534,(R (R Z5832 u120 120) u124 124),(R u23 Z1135 23)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z3801,(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩⟩,⟨⟨(R Z250 u14 14),(R u15 Z2420 15),(R (R (R Z5360 u90 90) u102 102) u124 124),(R Z250 u14 14)⟩,⟨(R u15 Z715 15),Z3072,(R Z5576 u114 114),(R u15 Z715 15)⟩,⟨Z1341,Z3595,(R Z6493 u94 94),Z1341⟩,⟨(R u68 Z1848 68),Z3866,(R u68 Z1848 68),(R u68 Z1848 68)⟩⟩,⟨⟨(R u68 Z372 68),Z2635,(R Z5396 u90 90),(R u68 Z372 68)⟩,⟨Z941,Z3337,(R (R Z5693 u102 102) u114 114),Z941⟩,⟨Z1471,Z3691,(R Z7746 u94 94),Z1471⟩,⟨(R Z1949 u54 54),(R Z4511 u102 102),(R Z1949 u54 54),(R Z1949 u54 54)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z2161 u58 58),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z557 4),(R u53 Z2808 53),(R Z5477 u120 120),(R u4 Z557 4)⟩,⟨(R u68 Z1013 68),Z3472,(R (R (R Z5776 u106 106) u114 114) u124 124),(R u68 Z1013 68)⟩,⟨(R u96 Z1586 96),Z3763,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨(R u68 Z172 68),Z2320,(R (R (R Z5187 u86 86) u120 120) u124 124),(R u68 Z172 68)⟩,⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R u57 Z2929 57) u58 58),(R (R Z5539 u103 103) u124 124),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u23 Z1154 23),Z3566,(R (R Z5861 u114 114) u124 124),(R u23 Z1154 23)⟩,⟨Z1788,Z3809,Z1788,Z1788⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R u112 Z2433 112),(R (R Z5372 u90 90) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u1 Z817 1),(R u57 (R u53 Z3123 53) 57),(R (R (R Z5660 u102 102) u103 103) u124 124),(R u1 Z817 1)⟩,⟨Z1366,Z3633,(R Z6541 u94 94),Z1366⟩,⟨(R u68 Z1860 68),Z3881,(R u68 Z1860 68),(R u68 Z1860 68)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z2665 u113 113) u119 119) u123 123),(R (R (R Z5412 u90 90) u120 120) u124 124),(R u1 Z392 1)⟩,⟨(R u4 Z973 4),Z3352,(R (R (R Z5702 u102 102) u120 120) u124 124),(R u4 Z973 4)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3713,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z1995,(R (R Z5087 u86 86) u90 90),Z1995,Z1995⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11021 ok11021)
