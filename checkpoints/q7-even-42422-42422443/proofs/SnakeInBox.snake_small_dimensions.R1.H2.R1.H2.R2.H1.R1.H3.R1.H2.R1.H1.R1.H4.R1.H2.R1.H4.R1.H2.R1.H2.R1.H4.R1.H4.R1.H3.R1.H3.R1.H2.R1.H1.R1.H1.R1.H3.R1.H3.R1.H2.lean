import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 138550143057966) (lf 127005875298467) (lf 127005875298467)) (node (lf 954873085387358340) (lf 1022431475763118118) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 892971) (lf 999907975236206624) (lf 892971) (lf 892971))) (node (node (lf 1646737) (lf 3408241) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 13691027532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 127558584352862) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419347121) (lf 999903577189875774) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5570224147) (lf 12482723847) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1144030862041055310) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1153012773601722382) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577650871)) (node (node (lf 12550627467) (lf 116557159006292) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 124804099964942) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718556749) (lf 1153043560330412052) (lf 68725718556749) (lf 68725718556749)) (lf 3162383))) (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 12214632502) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1022424879901212728) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1044931881713664038) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 119860995244116) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 6493929530858903093260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 1044957172628963398) (lf 974947) (lf 974947))) (node (node (lf 1243039678253408260) (lf 14362001413) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443220117) (lf 8043744303011894837332) (lf 16443220117) (lf 16443220117)) (node (lf 122610110881943) (lf 999877188910809102) (lf 122610110881943) (lf 122610110881943)) (lf 68726792364093)) (node (node (lf 12819062935) (lf 1135026961791287386) (lf 12819062935) (lf 12819062935)) (node (lf 12685107373) (lf 138004279754772) (lf 12685107373) (lf 12685107373)) (node (lf 2089183) (lf 7674638250666331865110) (lf 2089183) (lf 2089183)) (lf 3293463))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 9298122883533751631926) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 127558584074300) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1153022671488221232) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 783720902088310828) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 131956025983066) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916739) (lf 1153018271025725452) (lf 14295916739) (lf 14295916739)) (lf 2056403)) (node (node (lf 118209782145171) (lf 16912449541) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 981902374564741206) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 936830091722489876) (lf 66526426882133) (lf 66526426882133)) (lf 141304358953183)) (node (node (lf 158331889188880) (lf 100067101294636) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819325111) (lf 1022424877887946778) (lf 12819325111) (lf 12819325111)) (node (lf 811075) (lf 1153035863883120662) (lf 811075) (lf 811075)) (lf 3309861))) (node (node (node (lf 335889) (lf 3391845) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 7896161328929044070458) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625501773) (lf 1022431477910601798) (lf 59929625501773) (lf 59929625501773)) (node (lf 8523735087) (lf 7010609525898806263864) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 1035923580867362862) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 16912449656) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632900) (lf 666610816350584846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543)) (node (node (lf 14563877015) (lf 112159112495180) (lf 14563877015) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 124807724097604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 7969786154746709934100) (lf 52232909905947) (lf 52232909905947)) (lf 3195139)) (node (node (lf 11342749859) (lf 94564711514156) (lf 11342749859) (lf 11342749859)) (node (lf 14161600707) (lf 122052435230752) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 891809487940616224) (lf 128108608413863) (lf 128108608413863)) (lf 3522871)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 1135002771931119662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 846773493613166640) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 127557845057568) (lf 811083) (lf 811083))) (node (node (lf 7379454317793767374980) (lf 3359091) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 138552156323916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 6493893502061884063756) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789224625) (lf 1153035866970128452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 963872583764852794) (lf 12013707411) (lf 12013707411)) (node (lf 12416606373) (lf 119853479051342) (lf 12416606373) (lf 12416606373)) (node (lf 48934106587159) (lf 1153024868229808142) (lf 48934106587159) (lf 48934106587159)) (lf 1693419988264353848)) (node (node (lf 14698373275) (lf 1144030862645379156) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 124804502126612) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 828744798566613014) (lf 52232909938767) (lf 52232909938767)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 138550679928886) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1022439173552586808) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 1044936279760240678) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458762415) (lf 14228062292) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579145) (lf 972854491231813644) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 999913472794525776) (lf 811059) (lf 811059))) (node (node (lf 1253525) (lf 14630838362) (lf 1253525) (lf 1253525)) (node (lf 1098981675520901268) (lf 981901275053113428) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 118211661586583) (lf 140753058775054) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050138345532)) (node (node (lf 14966841499) (lf 138547525812324) (lf 14966841499) (lf 14966841499)) (node (lf 16980091067) (lf 1022418280549646358) (lf 16980091067) (lf 16980091067)) (node (lf 14967054545) (lf 7674674279463350894614) (lf 14967054545) (lf 14967054545)) (lf 3244315))) (node (node (node (lf 122887) (lf 3473755) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 12482887738) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 1022424880303865918) (lf 6107521091) (lf 6107521091)) (node (lf 16980484269) (lf 882802290162434096) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745239183) (lf 963864887183458348) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 15435874404) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 1044942875085275148) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 1677910037) (lf 17046683653) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1144031961552978006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601495359512) (lf 140747420729364) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358756543)) (node (node (lf 158331889188880) (lf 112161729380396) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819292335) (lf 127558583795738) (lf 12819292335) (lf 12819292335)) (node (lf 1859747) (lf 792718200034033690) (lf 1859747) (lf 1859747)) (lf 3227943))) (node (node (node (lf 598057) (lf 3359079) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 8043744288718243676218) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625468941) (lf 140750776721478) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 1153025970828460092) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940559) (lf 918834388467810358) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 981896874993238092) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726246480931749908) (lf 7305586271203111387150) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147447)) (node (node (lf 1269787) (lf 117656804573262) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 846753702403866636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1153018271562596372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3383707)) (node (node (lf 1368103) (lf 1135001672419835948) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 1022408385884373028) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 999895880608120864) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 1144009971320258606) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 124806381666352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 127558247759904) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3506547) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 14630469710) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 6051198665889813790732) (lf 52232104501263) (lf 52232104501263)) (node (lf 8892402629997261095088) (lf 1044957172494745668) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 12013838485) (lf 1135026961187029070) (lf 12013838485) (lf 12013838485)) (node (lf 52232641372183) (lf 1044943974731137038) (lf 52232641372183) (lf 52232641372183)) (lf 1007707)) (node (node (lf 12684796045) (lf 1035945570965700694) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 1022418280415428628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576312102422495310) (lf 999881586956828694) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1135007169977630774) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1022424880169648188) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 7674701309857208188966) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940491) (lf 3383707) (lf 9731940491) (lf 9731940491)) (node (lf 105015105872015) (lf 14362116182) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 7674584201973245181964) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 140753059315792) (lf 2056437) (lf 2056437))) (node (node (lf 10256632912558071889926) (lf 15435874309) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 1135023662652227668) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 6789077440436839301140) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606910140)) (node (node (lf 14966841487) (lf 1144040758115811430) (lf 14966841487) (lf 14966841487)) (node (lf 16980091053) (lf 1022431474689376278) (lf 16980091053) (lf 16980091053)) (node (lf 140752388292816) (lf 7674701301061115166742) (lf 140752388292816) (lf 140752388292816)) (lf 3244321))) (node (node (node (lf 1171591) (lf 3342685) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 12483067962) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 127558584090686) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 8191291214212866113584) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 819750798618968110) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795126800) (lf 17046683748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 999876089399181324) (lf 1744981) (lf 1744981)) (lf 8121131109)) (node (node (lf 2214797333) (lf 112159112151116) (lf 2214797333) (lf 2214797333)) (node (lf 135802505339063) (lf 1035947769116541018) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384921) (lf 1044925283435839508) (lf 14564384921) (lf 14564384921)) (lf 9445881521099197104318)) (node (node (lf 11476967587) (lf 119858310889516) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298414) (lf 124806918242336) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076771388835266596) (lf 1153024869035114522) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522861))) (node (node (node (lf 1384583) (lf 3539303) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 9298140900131284402234) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 124809066020952) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1153040264479834172) (lf 1974385) (lf 1974385))) (node (node (lf 936845489248256140) (lf 100062269456389) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691405347) (lf 8486457149184428113996) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 1153006176531857422) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 1270064574753816586) (lf 8926462030) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 66524279136281) (lf 127558583681036) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 1153025968144105492) (lf 122610245066907) (lf 122610245066907)) (lf 3260681)) (node (node (lf 88858040197222780681601030) (lf 11677581358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 124805576359972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131957033582760) (lf 999900278654697504) (lf 131957033582760) (lf 131957033582760)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 12214452278) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 140749300523056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 7674692301558441803812) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 983118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1153035867104346182) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 14227767301) (lf 1220629) (lf 1220629)) (node (lf 12416491669) (lf 1144046255204073550) (lf 12416491669) (lf 12416491669)) (node (lf 122610110882003) (lf 1044949472289357838) (lf 122610110882003) (lf 122610110882003)) (lf 2056411)) (node (node (lf 12617728140) (lf 1144031962022789206) (lf 12617728140) (lf 12617728140)) (node (lf 9224218816401005428890) (lf 1022431474555158548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587355) (lf 6936723451720333836310) (lf 17114587355) (lf 17114587355)) (lf 3162391))) (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 8043744286519220420662) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 103360737542204) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 1044949473899970598) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758505101) (lf 3506559) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 7674638245168773726220) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 140753059430494) (lf 2023651) (lf 2023651))) (node (node (lf 12282175639) (lf 16107217008) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930791) (lf 1144030862041350228) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1044919785877618708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902529086)) (node (node (lf 122058542629006) (lf 139646903238776) (lf 122058542629006) (lf 122058542629006)) (node (lf 69823216705583) (lf 127553416159254) (lf 69823216705583) (lf 69823216705583)) (node (lf 17181638864) (lf 1153030366324899862) (lf 17181638864) (lf 17181638864)) (lf 3178789))) (node (node (node (lf 139269) (lf 3277151) (lf 139269) (lf 139269)) (node (lf 26941055082509) (lf 138550948364346) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140427) (lf 124807723843652) (lf 51132727140427) (lf 51132727140427)) (node (lf 8523735143) (lf 127555160735792) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 11677319175) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076869) (lf 666610812324053006) (lf 51133264076869) (lf 51133264076869)) (lf 7852564565)) (node (node (lf 5972959257) (lf 963882479503720524) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 138546787582052) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7010555462912068419604) (lf 1794139) (lf 1794139)) (lf 17249067249)) (node (node (lf 1351717) (lf 11543707692) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 124808529051680) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 127554354970656) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244337))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 13690847308) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 15571116124) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792527724592) (lf 140753059151932) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3422724115) (lf 1080963975053443126) (lf 3422724115) (lf 3422724115)) (node (lf 1466531) (lf 1135019264605716556) (lf 1466531) (lf 1466531)) (node (lf 1098997070630109380) (lf 127552878542862) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114783959)) (node (node (lf 1269899) (lf 963886877416013908) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 1022413881966198798) (lf 12416639145) (lf 12416639145)) (node (lf 1126020317460381850) (lf 1044949472692011028) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244301)) (node (node (lf 88859811120685952352403462) (lf 11677761582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 846767996055027750) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957033337000) (lf 140750105313312) (lf 131957033337000) (lf 131957033337000)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 139649654702126) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 1022435873809694758) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909411) (lf 127556636950560) (lf 909411) (lf 909411))) (node (node (lf 1384601) (lf 3441009) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 126457528238156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 17181769955) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057660081) (lf 127556100259902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570256915) (lf 12483354682) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 1080981565829988430) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 7674638246268285353998) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1693419988264583256)) (node (node (lf 14698373275) (lf 116557293224020) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487963) (lf 127558583697422) (lf 33539064487963) (lf 33539064487963)) (node (lf 1567303803656110156) (lf 140753058824212) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3211535))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 126456051843126) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1022425979412856888) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1153018272770555942) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 14227898452) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226540187664) (lf 792710503452639244) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974931) (lf 1153043563685855302) (lf 974931) (lf 974931))) (node (node (lf 1220755) (lf 14362386518) (lf 1220755) (lf 1220755)) (node (lf 16443023509) (lf 963886876543598676) (lf 16443023509) (lf 16443023509)) (node (lf 119311441649815) (lf 140747018567694) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347548)) (node (node (lf 14966546583) (lf 1144034161046044762) (lf 14966546583) (lf 14966546583)) (node (lf 1548475) (lf 1022401787874983958) (lf 1548475) (lf 1548475)) (node (lf 14967070935) (lf 1044931880639922198) (lf 14967070935) (lf 14967070935)) (lf 3326231))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 1144014369366769718) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 140750105632828) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 1153024870511509552) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961448974183116652550) (lf 11543814188) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 14630715482) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7674692288364302270476) (lf 14295916691) (lf 14295916691)) (lf 2056371)) (node (node (lf 14429905047) (lf 16912523388) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 9298140915524447191126) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 81370034733076) (lf 66526426865737) (lf 66526426865737)) (lf 141304358953151)) (node (node (lf 19327623192) (lf 9297978762848117375020) (lf 19327623192) (lf 19327623192)) (node (lf 12819325103) (lf 1022431474957811738) (lf 12819325103) (lf 12819325103)) (node (lf 811043) (lf 1153040261929697302) (lf 811043) (lf 811043)) (lf 3326245))) (node (node (node (lf 598033) (lf 3424613) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 954865382295502906) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 124807858061382) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 1153024871048380472) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 837769595174993974) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 17046683768) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762089264516544363790356) (lf 1044916486940033038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523817079)) (node (node (lf 12416393365) (lf 1144026464464650316) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1022398488668962828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 792714904452071444) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 11611185315) (lf 981879283478380588) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 124809468690464) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 936845484885409824) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211577)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 8486322024707362447494) (lf 9371900848231422787630) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98530627489893313900199942) (lf 1022424879364341808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 122052099670048) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 7674485122781442850828) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419117745) (lf 1044953873959813188) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 981886982274367546) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 1035947767908483150) (lf 12416606357) (lf 12416606357)) (node (lf 52232775721031) (lf 1153025967741452302) (lf 52232775721031) (lf 52232775721031)) (lf 1693419988130136120)) (node (node (lf 10403094669) (lf 981902375437156438) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 1022407285298987028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 936831191234117654) (lf 69825364451415) (lf 69825364451415)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 139650191573046) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 127558584041528) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1153022670817132582) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 138552693194836) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 999876089398689804) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 140751447752784) (lf 679987) (lf 679987))) (node (node (lf 14295441557) (lf 819205) (lf 14295441557) (lf 14295441557)) (node (lf 1098979476094877844) (lf 9298140914424935563348) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135804653068487) (lf 675621310113693716) (lf 135804653068487) (lf 135804653068487)) (lf 114852565098911132447113276)) (node (node (lf 12819030159) (lf 139646903238756) (lf 12819030159) (lf 12819030159)) (node (lf 1548461) (lf 846759199962005526) (lf 1548461) (lf 1548461)) (node (lf 17248805081) (lf 1044936278686498838) (lf 17248805081) (lf 17248805081)) (lf 3277083))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 116560715481146) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1022425979815510078) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 1153029268558086192) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222795) (lf 94566926286892) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672361) (lf 16107044964) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1153029266142167052) (lf 14698569923) (lf 14698569923)) (lf 9224480056518695862450)) (node (node (lf 2214797335) (lf 17046741118) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957911) (lf 9372081014206750490710) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601361141784) (lf 6125057704176870785044) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 9445881521099734106334)) (node (node (lf 2617548835) (lf 11543363628) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 124805575901216) (lf 140200551833775) (lf 140200551833775)) (node (lf 64328745918533) (lf 127553683849242) (lf 64328745918533) (lf 64328745918533)) (lf 3260711))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 8855401027962940342330) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 124808529150032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 1153029269363392572) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 100064484245558) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 112156897558604) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726248130400518164) (lf 7969669057857863204878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800679)) (node (node (lf 50031738707987) (lf 119855693643854) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 1022424876948422668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1044936278552281108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178761)) (node (node (lf 56628003282983) (lf 100067235512366) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505183301) (lf 846766896543399972) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404873) (lf 127555160375328) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 102266795671606) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1022439173015715888) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 140752387293216) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 819278) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 6493920523659648335884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107209818288) (lf 140753059217476) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 12685090981) (lf 131948912345166) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038939215151174) (lf 1153030365788028942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007675)) (node (node (lf 103364428988556) (lf 1080981567239487574) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227824150620029098) (lf 846758100450377748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576329145188302926) (lf 127553415413782) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 7896161326730020814902) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 891816086956720188) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 882796792604295206) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 3408255) (lf 11610988683) (lf 11610988683)) (node (lf 131403384938639) (lf 126458199326806) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823225868432) (lf 1153011673955860492) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 999917870841036888) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 15436128358) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930803) (lf 9298194957620464107604) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002144061571270) (lf 7969669061156398088212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804)) (node (node (lf 104463940632718) (lf 1144046255673950320) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564735) (lf 124804636835862) (lf 1564735) (lf 1564735)) (node (lf 14899937488) (lf 882787996511272982) (lf 14899937488) (lf 14899937488)) (lf 3277089))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 126456320278586) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 1044949474571059248) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 837765197128482862) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 131956831289446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076883) (lf 140746884349964) (lf 51133264076883) (lf 51133264076883)) (lf 8121131093)) (node (node (lf 3825410069) (lf 112159246368844) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 1135026961187274842) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 6494001592850987663380) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 11476983971) (lf 11543543852) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 103360737280032) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1044949473094664218) (lf 1892455) (lf 1892455)) (lf 3359023))) (node (node (node (lf 1646727) (lf 3359083) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 1144016568390025274) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 127558584303704) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171728) (lf 999902477678247996) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1204243) (lf 100064484425782) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 8855392030659290234956) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771141) (lf 792711602964267022) (lf 134704738771141) (lf 134704738771141)) (lf 7986798647)) (node (node (lf 1270064576834265106) (lf 138547391594574) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1405154423445192728) (lf 1022398488803180558) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126021967331868874) (lf 1044942875622146068) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293449)) (node (node (lf 88859811084653856798556166) (lf 116559910174766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1022439172210409508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110232232) (lf 127555697311776) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 116560447045686) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575462789254) (lf 140754334122032) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 1153024869706203172) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 16912449614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 1044916486805815308) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 8191327255104513048646) (lf 958563) (lf 958563))) (node (node (lf 1243006692703223812) (lf 14228168788) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443187365) (lf 138546787582030) (lf 16443187365) (lf 16443187365)) (node (lf 119311441748119) (lf 1153035863346249742) (lf 119311441748119) (lf 119311441748119)) (lf 2056379)) (node (node (lf 103364428988556) (lf 119855693725786) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227823600260169882) (lf 1022435872601735188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 7305658333195195957270) (lf 1827035) (lf 1827035)) (lf 3211543))) (node (node (node (lf 303109) (lf 3178841) (lf 303109) (lf 303109)) (node (lf 3154468875) (lf 8486466144289054965814) (lf 3154468875) (lf 3154468875)) (node (lf 14564335817) (lf 124807186972732) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 1153035864956862502) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 139652339056726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 792710506405560332) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 14429659287) (lf 16107233392) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930775) (lf 9372081013107238862932) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 792714901499150356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544902398014)) (node (node (lf 122058542596238) (lf 1144052852877934716) (lf 122058542596238) (lf 122058542596238)) (node (lf 69823216672815) (lf 124804904779802) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 7969930271034297679894) (lf 1859683) (lf 1859683)) (lf 3195173))) (node (node (node (lf 335877) (lf 3318163) (lf 335877) (lf 335877)) (node (lf 33538393350157) (lf 139650460008506) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 1022439174357893188) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 140749300269104) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 11678048302) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849705) (lf 16107110512) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 6051198666989325418510) (lf 51133264076821) (lf 51133264076821)) (lf 16980549845)) (node (node (lf 5973155865) (lf 981896877879017548) (lf 5973155865) (lf 5973155865)) (node (lf 105015642742935) (lf 1135033558257041510) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 7231916391796985692180) (lf 52233044189211) (lf 52233044189211)) (lf 17249050865)) (node (node (lf 10773096719422698307588) (lf 138550008840236) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624713411) (lf 124809065988128) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 140748494503968) (lf 131407277777095) (lf 131407277777095)) (lf 3260721))) (node (node (node (lf 1646725) (lf 3506539) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 17180680284) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363537) (lf 1153030369009254462) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5570207763) (lf 1135007170716205110) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 981901273039798350) (lf 1466515) (lf 1466515)) (node (lf 972894631594852500) (lf 140747018076174) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114783927)) (node (node (lf 1532059) (lf 963886877550231636) (lf 1532059) (lf 1532059)) (node (lf 12416639129) (lf 846754801915494414) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 1044953870738587668) (lf 51133398294605) (lf 51133398294605)) (lf 3260685)) (node (node (lf 96218610196643) (lf 126455514972206) (lf 96218610196643) (lf 96218610196643)) (node (lf 117111747322053) (lf 1022421580158320678) (lf 117111747322053) (lf 117111747322053)) (node (lf 909421) (lf 127556100014112) (lf 909421) (lf 909421)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 6715398561535624495238) (lf 963865983540903982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 954875284611965060) (lf 124805710577702) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 909387) (lf 999913472794427424) (lf 909387) (lf 909387))) (node (node (lf 1646745) (lf 3457393) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 131955086458956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027648652) (lf 5460875833932270125068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419314385) (lf 1044943978355015748) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 918836587491065914) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 117655797940302) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1153018271159943182) (lf 1761367) (lf 1761367)) (lf 1693419988264583224)) (node (node (lf 14698111123) (lf 1135023663390621780) (lf 14698111123) (lf 14698111123)) (node (lf 33539064422427) (lf 140754333843470) (lf 33539064422427) (lf 33539064422427)) (node (lf 1567320846287667276) (lf 747680004065984534) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 131953610063926) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1022431476971077688) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 6936804525309719674918) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 126458065109076) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716465226405969936) (lf 891789696731185164) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974899) (lf 140753059233862) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 14362402902) (lf 14295408787) (lf 14295408787)) (node (lf 846777896962130068) (lf 9298122900026426048596) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 135804250415255) (lf 1044957168870866958) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516)) (node (node (lf 12819062927) (lf 126452897726564) (lf 12819062927) (lf 12819062927)) (node (lf 16980091067) (lf 124804636344342) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 1153018271696814102) (lf 17114587355) (lf 17114587355)) (lf 3162395))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 9372080996614564446262) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 140750105829436) (lf 6107537483) (lf 6107537483)) (node (lf 16175177901) (lf 1153025970023153712) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961593089371192508422) (lf 11543830572) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 138553095848026) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 1153024868095590412) (lf 14698602707) (lf 14698602707)) (lf 1859795)) (node (node (lf 7896026202252887867526) (lf 16912449543) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 9372026971011221946454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 999880487445200916) (lf 66526426865689) (lf 66526426865689)) (lf 141304358887647)) (node (node (lf 19327623184) (lf 102266124582956) (lf 19327623184) (lf 19327623184)) (node (lf 140200551866543) (lf 84669039869978) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 999881586957320214) (lf 1892579) (lf 1892579)) (lf 3162407))) (node (node (node (lf 335897) (lf 3457381) (lf 335897) (lf 335897)) (node (lf 90673421238059478307602444) (lf 9298113878533520130106) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 1022439174492110918) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 7674701319752812838968) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 12214902838) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328744) (lf 139654889193596) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974726248130400632852) (lf 1153002877996924942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147495)) (node (node (lf 14563877013) (lf 116557158711374) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925142) (lf 124803965255692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 8191147083631627206676) (lf 50033349713947) (lf 50033349713947)) (lf 3416479)) (node (node (lf 11611218085) (lf 981879284820557868) (lf 11611218085) (lf 11611218085)) (node (lf 8338874188302428700867) (lf 15571116064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 972874282441244704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227961)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 8855401021365870575662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 1022425978875985968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 15570010144) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 14227767374) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 1152999579327774732) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818464107210014928) (lf 999906875724759108) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 102263507681338) (lf 10403111059) (lf 10403111059)) (node (lf 12685041829) (lf 1080983764853276750) (lf 12685041829) (lf 12685041829)) (node (lf 52232775720983) (lf 1153029266276384782) (lf 52232775720983) (lf 52232775720983)) (lf 1024123)) (node (node (lf 12684845205) (lf 117656670470230) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 1022408384810631188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451407) (lf 972859988789952534) (lf 69825364451407) (lf 69825364451407)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 918834387595395126) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 855787289937690684) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 7010609516003201613862) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 139652204838996) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 127552744325132) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 1044957173300052048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1745045) (lf 1089636) (lf 1745045) (lf 1745045)) (node (lf 1098981675118133396) (lf 9371927890719907987540) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 122609976533143) (lf 6051207677487115059220) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609606975724)) (node (node (lf 14966513807) (lf 139647037456484) (lf 14966513807) (lf 14966513807)) (node (lf 16980091053) (lf 1022424877619511318) (lf 16980091053) (lf 16980091053)) (node (lf 17248805073) (lf 7010609507207108591638) (lf 17248805073) (lf 17248805073)) (lf 3178785))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 117660227125306) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 1022431477373730878) (lf 14698520779) (lf 14698520779)) (node (lf 1135039063399170220) (lf 1153030368069730352) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 783705509597364358) (lf 1035922481355735084) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 983140) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1044949472155140108) (lf 14698569875) (lf 14698569875)) (lf 2007157)) (node (node (lf 3825410071) (lf 17046683655) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091751) (lf 119854821310554) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 6493992585651732906004) (lf 14564384981) (lf 14564384981)) (lf 9445881521099734106302)) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 17114325175) (lf 124805710135328) (lf 17114325175) (lf 17114325175)) (node (lf 13134604257418382426180) (lf 7674638252865355120666) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309863))) (node (node (node (lf 1187975) (lf 3424615) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 9298122885732774887482) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 1022439175163199568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1153030368875036732) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 963870384875814966) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 7896161338824648720460) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 8191029986742780477454) (lf 119311307530437) (lf 119311307530437)) (lf 8523800663)) (node (node (lf 50031738707979) (lf 8926298190) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 1022431474018287628) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 1153024868632461332) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211529)) (node (node (lf 30239724199971) (lf 102266258800686) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042054213) (lf 1022424878559035428) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404841) (lf 140749299908640) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 7896044233139708969014) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 127558583975984) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 17181769760) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 15435874382) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 7305577262904345001996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464106941382832) (lf 936857580318883910) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 1089614) (lf 14161240211) (lf 14161240211)) (node (lf 12685090965) (lf 138546787418190) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038939215151126) (lf 936826793993306126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072827)) (node (node (lf 10335977612) (lf 117656670634070) (lf 10335977612) (lf 10335977612)) (node (lf 9224227824150620029082) (lf 1022424877485293588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576329145188270158) (lf 140747554947094) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3293461))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 9298113876334496874550) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 936852083230507068) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 8191237165519779430438) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 131404458745999) (lf 131955757547606) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 7231916387398939181068) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 140752387293276) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 15435874311) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 9371981933915436531796) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1044917586854330388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 122056126677134) (lf 138547391594616) (lf 122056126677134) (lf 122056126677134)) (node (lf 34638576148527) (lf 127553415962646) (lf 34638576148527) (lf 34638576148527)) (node (lf 17181688024) (lf 7969885235038023893014) (lf 17181688024) (lf 17181688024)) (lf 3293473))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 981896882577490058) (lf 1022431477776384068) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211023) (lf 1153035865627951152) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 11677319173) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 15436021862) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369477) (lf 1153043559793541132) (lf 48933972369477) (lf 48933972369477)) (lf 8389566565)) (node (node (lf 5972893717) (lf 954875276826345479) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669479) (lf 1144034160576233562) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 1044926382947483668) (lf 14564368537) (lf 14564368537)) (lf 141304359002353)) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 124807723647008) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 999883785980575770) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457327))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 1135009369001230394) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 124809468690524) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171696) (lf 140750105575484) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1543675923) (lf 100064618643510) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 954875279242330188) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 936826793187606542) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 1270064576834265098) (lf 138547525812302) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11511308765289750265880) (lf 1022399588314824718) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331868826) (lf 1044943975133790228) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326217)) (node (node (lf 88859811120682653817520134) (lf 117659421818926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 127558583877668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541313192) (lf 140749836845088) (lf 128108541313192) (lf 128108541313192)) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 117659958689846) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 846777891659677752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958091) (lf 1153025969217847332) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 17046683726) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434569) (lf 1153002877862707212) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 999907975236386886) (lf 958547) (lf 958547))) (node (node (lf 10182981044251920580612) (lf 14227767303) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 139646433427534) (lf 16443187349) (lf 16443187349)) (node (lf 122610110881991) (lf 8191327224318187470862) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 12617678988) (lf 1035947769988956250) (lf 12617678988) (lf 12617678988)) (node (lf 1548349) (lf 124804502618132) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7674593214670058078230) (lf 17114587351) (lf 17114587351)) (lf 3227927))) (node (node (node (lf 565253) (lf 3227993) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 8855401025763917086774) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 999902478013808700) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 140748629180454) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758734477) (lf 100064618266629) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651726) (lf 14630551642) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 8191147079233580695564) (lf 14430150867) (lf 14430150867)) (lf 2023603)) (node (node (lf 118209782161559) (lf 1089656) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 981902373222563926) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 828743699054985236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544365527102)) (node (node (lf 999903581216882830) (lf 95669054717996) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1432179320012849198) (lf 1022413882771505178) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 827491) (lf 8191291199919214952470) (lf 827491) (lf 827491)) (lf 3227941))) (node (node (node (lf 598021) (lf 3514795) (lf 598021) (lf 598021)) (node (lf 33538124849165) (lf 102261292908602) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 127558584139844) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 1153043562209460272) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 954858787440328750) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849681) (lf 138554572243056) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 6493920524759159963662) (lf 48933972254741) (lf 48933972254741)) (lf 2072821)) (node (node (lf 10268893333) (lf 112159112331340) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322647) (lf 1144052852273938552) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278171) (lf 7305703368091958116372) (lf 51133398278171) (lf 51133398278171)) (lf 141304291885296)) (node (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 6644531232) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 127554489204768) (lf 131407277777063) (lf 131407277777063)) (lf 3309873))) (node (node (node (lf 1253521) (lf 3285391) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 117661435084876) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 17181728860) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419363505) (lf 1044949475510583358) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812127763) (lf 12482723845) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 116556286296142) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109332) (lf 1153011674090078222) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577781975)) (node (node (lf 1794203) (lf 981901275925528660) (lf 1794203) (lf 1794203)) (node (lf 101717040758936) (lf 1022424877082640398) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725718605909) (lf 127553281687572) (lf 68725718605909) (lf 68725718605909)) (lf 3293453)) (node (node (lf 127005875314855) (lf 131953073193006) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 1022424878693253158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893027) (lf 140750239547424) (lf 893027) (lf 893027)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 1035923578652573742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 127558583894054) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 127557308121120) (lf 909355) (lf 909355))) (node (node (lf 1646761) (lf 3482023) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 13691191372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 639588115048153100) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419314353) (lf 1044949475913236548) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094675) (lf 954865384510095418) (lf 10403094675) (lf 10403094675)) (node (lf 12685090995) (lf 1135024762163740750) (lf 12685090995) (lf 12685090995)) (node (lf 48934106587207) (lf 1153022669206519822) (lf 48934106587207) (lf 48934106587207)) (lf 13872496543863466033208)) (node (node (lf 14698111115) (lf 1144030862511161428) (lf 14698111115) (lf 14698111115)) (node (lf 34638576115739) (lf 1022401787740766228) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 792716001010778134) (lf 1826911) (lf 1826911)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 12214796342) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 124806918537272) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 7674674288259443916838) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 131955623329876) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 936825693675978764) (lf 14027432137) (lf 14027432137)) (node (lf 811091) (lf 8191327260602071187536) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 14630821978) (lf 14295408787) (lf 14295408787)) (node (lf 1098981675520901284) (lf 9371909876321398472788) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 122609976631495) (lf 1153043559927758862) (lf 122609976631495) (lf 122609976631495)) (lf 14020088513050675216444)) (node (node (lf 14966546575) (lf 8926462052) (lf 14966546575) (lf 14966546575)) (node (lf 12685107373) (lf 1022413882503069718) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 6936804516513626652694) (lf 17114587351) (lf 17114587351)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 112162668904506) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 140754334220348) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 7674728336952530599984) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593105863934074886) (lf 954857687928700972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695688745) (lf 139652607492186) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 1153025967607234572) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1135024762164019286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 127553281196052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141304358887615)) (node (node (lf 158331889188880) (lf 8855274919476792344620) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325179) (lf 124804905271322) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 140747555438614) (lf 1859779) (lf 1859779)) (lf 3211559))) (node (node (node (lf 598041) (lf 3506533) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 9371900854828492554298) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 127558584156230) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 1153025970560024632) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 12214919222) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328720) (lf 963882476215320652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974708232082422267924) (lf 675618011578810382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147479)) (node (node (lf 14564139161) (lf 117656670355534) (lf 14564139161) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 1022413881831981068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 1044931880505704468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3514795)) (node (node (lf 774711505958748292) (lf 1080958476085919788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 17181728800) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 96763197653024) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 9298140893534214635566) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1022431476434206768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 17180622880) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3473779) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 14362001486) (lf 34637904994343) (lf 34637904994343)) (node (lf 43435743043599) (lf 666609712812425228) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014896) (lf 140750642446404) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 102263507845178) (lf 12013723795) (lf 12013723795)) (node (lf 12685041813) (lf 119854821228622) (lf 12685041813) (lf 12685041813)) (node (lf 48934106488855) (lf 891790797719519246) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 12684845197) (lf 117656804687958) (lf 12684845197) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 1022413882368851988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 82469546360854) (lf 69825364418639) (lf 69825364418639)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 981884780365332534) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 882808887701962812) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1153024869840420902) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 119861129461846) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 140746883858444) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 1153043564356943952) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1106020) (lf 1237015) (lf 1237015)) (node (lf 1098981675520786580) (lf 116556286427220) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135804653068439) (lf 6493929535256949604372) (lf 135804653068439) (lf 135804653068439)) (lf 1153060609606975676)) (node (node (lf 14966841495) (lf 1135033558995271782) (lf 14966841495) (lf 14966841495)) (node (lf 2072765) (lf 1022425977131155478) (lf 2072765) (lf 2072765)) (node (lf 17248755921) (lf 1153024868766679062) (lf 17248755921) (lf 17248755921)) (lf 3211553))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 119859250413626) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1022435875420307518) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 936845485690978352) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 94566926450732) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 16912449636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8043744303020015894674) (lf 1153035863212032012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389599349)) (node (node (lf 5972893719) (lf 17046757502) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091735) (lf 1135026961187111002) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 8191093040436098662420) (lf 14564384969) (lf 14564384969)) (lf 9445881521099733975230)) (node (node (lf 11208532131) (lf 117659287601196) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 124806381305888) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426148) (lf 1153018271965249562) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457325))) (node (node (node (lf 1253511) (lf 3457383) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 981886980059775034) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 127558584238160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 1153035866433257532) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 981884783251111990) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 954875277900152908) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 1153003977508569102) (lf 119311307530389) (lf 119311307530389)) (lf 8523800631)) (node (node (lf 1270046982567772170) (lf 126452763508814) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279136297) (lf 124803965747212) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 1044939577087213588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227913)) (node (node (lf 56628540203047) (lf 112161863598126) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 1022431475628900388) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957033582792) (lf 891813885987192864) (lf 131957033582792) (lf 131957033582792)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 112162400469046) (lf 3288670245) (lf 3288670245)) (node (lf 1035937878814244998) (lf 140749300326448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1153018272636338212) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 16107044942) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 7674512144379207122956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818463007429755056) (lf 1044949476047454278) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 1105998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220153) (lf 1135033558256894030) (lf 16443220153) (lf 16443220153)) (node (lf 103367511432038389123694614) (lf 8191291195521168441358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089211)) (node (node (lf 12617728148) (lf 1135024762902249558) (lf 12617728148) (lf 12617728148)) (node (lf 9224227824150619963546) (lf 1022425976996937748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070935) (lf 1044925283570057238) (lf 14967070935) (lf 14967070935)) (lf 3326229))) (node (node (node (lf 106501) (lf 3473751) (lf 106501) (lf 106501)) (node (lf 3154468899) (lf 9371900852629469298742) (lf 3154468899) (lf 3154468899)) (node (lf 14564270277) (lf 972880880249536572) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1153030367398641702) (lf 7315693645) (lf 7315693645))) (node (node (lf 11611021453) (lf 3473791) (lf 11611021453) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 14362280022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 7305703363693911605260) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 17181769820) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044238889312262) (lf 15436144742) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772796951) (lf 1135023662652391508) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 1153003977911222292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529118)) (node (node (lf 122058542629014) (lf 138547525812344) (lf 122058542629014) (lf 122058542629014)) (node (lf 69823216705591) (lf 127558583762966) (lf 69823216705591) (lf 69823216705591)) (node (lf 17181688016) (lf 8191246163922941165590) (lf 17181688016) (lf 17181688016)) (lf 3326241))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 12483231802) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1022435875822960708) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 1153040263674527792) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 11678031918) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 138553901154406) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995625029) (lf 140753058758668) (lf 51132995625029) (lf 51132995625029)) (lf 8389566549)) (node (node (lf 3825475609) (lf 963882479369502796) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 9372081016405773746266) (lf 135802102669463) (lf 135802102669463)) (node (lf 977398781112287384) (lf 6789194534027151147028) (lf 977398781112287384) (lf 977398781112287384)) (lf 17249067261)) (node (node (lf 8338730055520019054755) (lf 131952938975276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 124807857881120) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 140753058873370) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211569))) (node (node (node (lf 1253509) (lf 3441003) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 9372080998813587701818) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 138003608223836) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 1153043563014766652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 1035927978913873974) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 9298113888429124780108) (lf 1532083) (lf 1532083)) (node (lf 134704470204565) (lf 999877188910317582) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 1269907) (lf 139646903238734) (lf 1269907) (lf 1269907)) (node (lf 1405189058262794264) (lf 124804099473422) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1126021967331803290) (lf 1153030366190682132) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195149)) (node (node (lf 88859811120685952419553286) (lf 119858445107246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713432342723) (lf 1022418281623388198) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080992019110232232) (lf 103360267517984) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 119858981978166) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1022421581366280248) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 127554355429412) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 117661971955796) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 675616912067182604) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 127556637130822) (lf 958515) (lf 958515))) (node (node (lf 1243039678052057092) (lf 14228185172) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12684927125) (lf 1144052852273938510) (lf 12684927125) (lf 12684927125)) (node (lf 135804653084887) (lf 1153040261392826382) (lf 135804653084887) (lf 135804653084887)) (lf 68727329235005)) (node (node (lf 10403111055) (lf 119855693889626) (lf 10403111055) (lf 10403111055)) (node (lf 68723570860077) (lf 127558583746580) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 7231916392896497319958) (lf 1827031) (lf 1827031)) (lf 3277079))) (node (node (node (lf 1155205) (lf 3277145) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 963870383869182006) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 127555966099516) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 1044936280431329328) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 100064484048903) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 126458467762266) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 1044931879968833548) (lf 14698586323) (lf 14698586323)) (lf 2056419)) (node (node (lf 12282159251) (lf 1106040) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 8855419057754612645974) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 891794094777696276) (lf 1777753) (lf 1777753)) (lf 115457101795695841518534718)) (node (node (lf 158331889188880) (lf 9297942734051098345516) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911309487) (lf 846761398985261082) (lf 105015911309487) (lf 105015911309487)) (node (lf 843875) (lf 1044949472826228758) (lf 843875) (lf 843875)) (lf 3260709))) (node (node (node (lf 204817) (lf 3375461) (lf 204817) (lf 204817)) (node (lf 90671650296583557193433100) (lf 1135009369000886330) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 140752723673156) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 140753059053616) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 981880385204600878) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 139654083887216) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995510293) (lf 7674512145478718750734) (lf 51132995510293) (lf 51132995510293)) (lf 2007253)) (node (node (lf 12416393367) (lf 112159246549068) (lf 12416393367) (lf 12416393367)) (node (lf 135801968320663) (lf 138001326563388) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 7674638249566820237332) (lf 51133398212635) (lf 51133398212635)) (lf 3162371)) (node (node (lf 10773348921001831055364) (lf 9298077842039919706156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624729795) (lf 15234465824) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 140748628738080) (lf 135805324288167) (lf 135805324288167)) (lf 3424567))) (node (node (node (lf 1384593) (lf 3375473) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 119860458373196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 17181925468) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507191877809) (lf 1153035866567475262) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422740499) (lf 12483338298) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 1135023662652096590) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 7305658328797149446158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781943)) (node (node (lf 12550627475) (lf 116557158842452) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 1022431474152505358) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 1044957169273520148) (lf 68725718605901) (lf 68725718605901)) (lf 3326221)) (node (node (lf 100617059360931) (lf 11677925422) (lf 100617059360931) (lf 100617059360931)) (node (lf 918844288368394372) (lf 1022425978204897318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893003) (lf 127556502716448) (lf 893003) (lf 893003)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p31790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206e443881aa017162c39b47eb808200fc0ce47698ed21faa804c71304720ed41c550078082010c17b83a30659401601f804305b208f414150038c3e1a4a446c89b096a22323e9c8b10fa540061088c069fcf3f9c0354fff80d63f9c0574ffd8cce1d327fdc5a71f293fe625f850090db21b444d881890cb221c4324ff78cb217523b7c8930ede01aa7e5c82703821fdc3db44a389463f2c0354fcd80d63f340ed4ff58daa18d42de832b065207641ce85cf0e4a3fce431889b11513fc60af80889fdf0a841034fed8a3a148c0dd483b90761e6644f87989117229c44586ac8ee31dc40354feb83823f5e7eb879c8f1f22843c74fe98852152a7f3cfc10ed93f963d881c892d3144424889689e3303d409947779e321dda7f1c4b101113f8657283b914013f7e7ea8ae48fbf226c3ef4fdd9136223644686ac907b224c41e4fdb8f5a1e0644f87809fb3070441e8fd791261ec27eaca59076e28a27e9c86f0fe13cee37885131e7617527e8c8211f8322843bb4b439686162c7e04b439686163c5884fcf82860d9a7e6c7bb0ed91dc63b8811d10fa1e4a790c06b1e4220fa7e5c76f1126208a7e4c05105813f1e0a881c08f7b224c3de49ad935626b40444fc581d202227e1c16701113f062c68b069f7f18f44e94fbd8cd20af27ddcec70dae17fc3914ec38e2a3b0a281c4c507c2105227dc4fb0d6a140a7d8c7190aee15d430e8fb0860b0c141818f609ee31c5c3378f709efb1c4c1db8f7c9e571c647954fb98e2a3caa7cccf990e9920d644d88349f6f12fc2b9481d90ba20727dac6530b161bb47b54f3381de02223f9c7f90fe521be443886e915f1c4c1db8f328e7322bc3f5870f0e721a941c54fb39dca228a7d8c6bb0ea53ebe30a8611079a3aea2ecc5bf0bb13eb637586590e6d3eae31086c50af13ea620485d49f4f0fe40194f6388720222760c44d097e15e275fc71b1d7e0e647608303060a3d8a7d2c7ad0f4b227c3d24fa3838210947d0c7b31f3f3c840354ebf8e36189c125824d1d7d3e763d887e591261f923f4c85b0fd13e6e2f085f49f331af41c94f978ca61cda43cc8790c1d3e56333874a9f2719a415c4f918df21d2a452c71b0aea1b241cd47658eca22927c7c645095612027a5c711088a18ec7a547698ed2228c3924f8d848e18a27bdc17b1ef53e2e35b86c909f93e2638d8247078a19bc1c986bd0ea53e0e3258f829f0f14fc27e4f8584820e9c7c1c0bd0509210e45888428e7b1c3c39e4f818db61cba7bfc65f0e793df6377873a9ef71c6c17e83c107293de626084c300650b9e38d83c70ea50b96173807f05c914ee380814306d514d629d86bb0a693dde330870f0dde0eec39c4f758e1e1bac32c87389ee715342d94f71878a1d327b7c3cb0e993db62e285c9040d3dae765873690e71da4439860e9097183c45188b110e51d9e3b3884a9ed318ec2bf8f678b1a1c3c7b3872311461da442188af1da53d9e2c684470cbe1c3c34c869d0e6e3b842b34f65914e21127b1c45308a200ca7b0c44f089600ca7afc7371dc33b844224f5d9e7e22d27adc5c70b9200ca7acc6ed0b1e1cda7abc8ab102b221c40a4f558cea3d4e45288a711013d46762887e9e9f18cc79e86750fa622c443f4f4d897215ec2b34f4b91661d9442288af0ed2228c2bf87230d3a159a7a4c6531e8f1c3c39c4f458e02050c1b24f439e4e22ba7a0c6c90a793cfe44d886c9e7b08cc162829890eb21d430745d98812176279dc86f110e20da79cc0eb05d13cde3078849110e21e279ac0bd050d3cce177838a9e6308e417783909e5f12dc28945a3898a1c042d181430a791cde38787369e5b12643394f2b8db61cb2409c56708da210c45888129e53210c793c8b111451f5644387d49e4b0154102866d1dd93c8e03587e71e4321f43b8432f87b2105a152c0550bba0a941034325864a1adc1974f1f86a20df278ec15101ee046c0e18f1b8f1e3c6645087ae82eb13142ba417382ea00340b9410b81b206fa084c10b02121b2a78bc2f707253c5617a83649d7b1bfc75e4f13885e12ca28fc5190a3e1b2a2b8c11509da15c42674f118082058c044452b8bc210cc2954f0f839e079a782c0571e093c362e383fe9e17087c10e82809e1337fc2138e069e0f2f5c2118bd89e0b0f7c20a4f0383a6093a780c71b048218a277fcddd0422376277ec2131bb93bee01f827b08f202fa295c0550a553be602a822101113bde10d83729ddf3bbc167452b841200c420c45278a56149c3654ef580ae10cc0444ef38c960a02778c43d0d0a17da777c7d70f7722843dd4eed843a01540e78208900f227c4034eeb894e0222774c5a10b693b9e21e8088830f061c39588a30ed21fac444838b0c161ab20c3c5fd0c021ab41c5888d11361fba0c2c185030e00ca772c8b10fd53b8e38782ef0dde0e4476887389dc31d944594edf828606f276ec1430a6d3b6e17b832c9db31e7444987849daf1c6422685789dab04b40cb4ed38e1e197c22387370d46159a768c8b30fdb229c3f64ecf8e1e210c42287690eca228c45987230bf61cda766c70f0cc208cc39c8ecb8c1e22cc43ac8a710e93b26367863b0e493b1e38884b90afa159a762c8b1115d3b0e36d87329d8315e436483989d7f15e426584cd00653af62e2866d040617a275dc6fb0ea517c603e808305d517be2f780870be1) (ReplayFast.packedGroup 6 0x42561208f16a12704b427d509183c60a02847c4b920fd42362268572a117101c2994f2b9f6e185c795508987ba0ff2843c6f70cd61d2a842c64b017a1202767cecf0ace17fc30287231e861cda83fc6d70afa3b4c7678567116641fa841c7230bf61cda840cec50ace41fe3028736a0fb3d0c392507b87b210527d3c12d05f23e9c280438d8e4a3ecc1c64ec78d9e1b9c2a08ec720c2211a83cc6d1097615047b750778cd61bdc218843f0bc541d633586f70bd2178c839c2230bf141c62be906f8c6a3d9a836c223040941ae7b28566a0d31b442e65067914e4196381906390622252830c85b0e05417e1b68326a0bb1d9c3564f6f87de3dba82dc765112d41663688704a0af09041cc5055845e17da829c3a30731414625d85411d8e144c41a8846a09f1f743b6504d848e0e4a169c76d0fba0b4a7a6c6371e993dbe2bd8f6f0ae1412e3fe83f0a0933ca4395504787de3a3a769cf650eca3b4a822c7610f05410e3cc8762a08319bc7c8503f8b9a40f62709029905e219a7ffc63b0e453fee3678ff78c7615fc7f78f290e453fd6323872c9fdf12ec2bf8fbb888a159a7dac4070ba93ea625c8f99888e159a7b7c4e11056211a7a7c597098a15ca7a6c3ef0b993cf611685f69033206479dc8350a253cd611988789e6315043814571888a15c2251c04f09453c9e01b8ffe9e331c347fa4ee38e1e3ed2409c7111025061e38681869dbb16fc79d4ed38e1a3eea458c2c51e9d229e3788fa891431c5c7cc489f8b1a3b4a44dc3b71dc522662df902891271c0476e48918e2e3dba447c04b1e3122262df8ff6910f1c5c7fd488580aa3fba43ec70f1e4d21ee32b8f3c90d3192c79a4861876a3cc22b8c7111e99146628c85708b9b16f42e6411b8072046a2eac5bf0ba9077601d81dc83bf00ec0ef41db8076076a1f9c03d07e50fc601e83f087eb00f41fa40ad806e02b2054c037015102ae01b80aa815f00dc0574135809604d2099c04b026504de02581368263012c09840c38092030a062c0490189031e02480c683e701340f941f5809a07d20f8c04d03e107e602681f8824300e409041f7809a07da08fc039023d047601c811c881b013c206440f809e103a205c04f0815104602784108e771c3c39d485d914e21823bac8b10ee920c64588868904b22c4418401790fa005a400c87d10011f2e43e87ca8f7f21f43df477b90fa1dea3edc87d0fb51e1e43e8786901b21f4412480b90fa20323ffc8930ffd1f2644987c88f3b224c3ce479191261e423fcc89310151f863fc87e08fa31fe43e8483990ba20e2417c85d105d205e42e881690f3221c43c4863910e221242dc89b113120ae44d882a90a3226c43147f78fee2142402c7f7100921063fb8840904f1fdc41348118fee20423fac85b0fe91f7642d87dc8f9b216c3e647c190b61f023b0c8a10ec12136450884c8ffb22843fe47a791421e9a3afc89f0ebd214e44f88528f8b227c3e246ad91221ab243bc88f0d591dd644486ac8c1f21ec307477390ee183a035c77500d51db63b9806a8ed71db403547638ed601aa00bc763002d1d863b08016a0770fbc31b86d908de029c143903983b2174281bc6510baf16fc2eb48459166229c422856e9eff1c3c7bf438b8e260e2a1c8c71307210e36389838c871f1c4c1c747238e1a1c8a395c70d0e551ca638687289d931c34764473f8e1e1cfa2b5c7110ad515be388856e8acf1c442b345698e2215a22b6c7110ad9173e2de85ce8ba316f42e8502780ae409a810c5c720413ff638b8ffc9f0b192c7c250138c86404a281c0570a053e5638b8f949f231c5c7c842a5843e0a92792c21d1e493e0638a8f80865f015c1974f598cbe3d620bac71902e93c5e38d8f169e1f0874787452b844614aa77dc0ed1df53bc61178ef0840b0154102420780aa081a104c0550411083602a820c8833015c20c441d80ae107220bc057082d105602b84148837015c20d474f8e2e1d3a3a6c7170e991d4638b87508e971c5c3a547538e2e1d4a75dc7171d75082e02a820a83cf010c0f345778e3215da2bac7190ae90e6e38d839a8ae71c642b945798e3215e27dbc7191f6d1cbe38a872e83af17240eb43e58b8e0f92066c051019917a62e285e8828b014c0a240bf807e02fa2f3c5c50bcd17962e285e48bc717142f143ff808a0ffa1fec04507f9100e0228402880301142004405808a10121c9c71b07250e5638d8394872f1c6c1cb43998e360e62399c7150e651cc638a87308e5b1c5439650258e1a40925abc70d16ad3b0638c8ec0a00b19148024fab8e323eaa7b6c0551ed93c360228f0c9967096c12b8cb28ebf1d7c00b44a381c6108c251409f813e18a281ac06b02361e3c3b6503395ba280416289daa06310642e383e10d950936311824d04961b2c817c4c7099200ca052c6230c4202947ad502d805e009c22a502b833a065c04a80bea05319642eb502787be105a812c7110e2629c25abc7110e1e2d5a811c0570a693b762cf8edca04310c421b83e4a03f2b5c2048ab88ed31c343b450198b7e19743799018a03b1b5480dc239202f0ee480b501983de175a80bc6610e731c3439c4905920a160448350158daa18d4392c70d0e491f3e44387cea02700fc02284ab090940462238ec6a01f0db419247278e1a1c9a806c6650d1d3c9e25d858b0ad11ce63928f270e71)) (q (ReplayFast.packedGroup 6 0x48e634385eea46f1e4c08e5235808600fc14352338c461b1c3598285241e0ca2918c0d9245f023c0545111a2220df27e6c1cb1f9948b606c80e116d945363c7914ca457024c06651c7a38e19d2914cc150426301a90ec4312439489e43c87f1071d46663169198907704cc41d8546a44b02a4911c777038148860a58132a43f1ae436285c50b8e105c29c460d8c1a15b281fc63707de40fa90ec5c50b8e147420c521b886a0ffa90cc2df045e1a3a90bc5791585483e020920ea09f413c1675215840e0d9a909c7c50ec5484616c868e8947122c251520f820e02547ad520d8ca61b8c7a34f9b88663e6a790cf210a8d482e3b692098fd23bda41fc80b107d481e0b08523028948163cb88410a8d480e901804f1a2601346808d291f37088c7cd5203809e344c2198d28a403200441f51ff82c2148c8fec4310aad47ee29485310d9547e60e387af0f1e046a8fbc7e51fc947d61ec8400a3e7088410451f18db63fd2836c5e920da178a341c64b050d19fe341867f0c5106f60298051037947be2268576a3db05a48f5c4bb0add41fe25c858d20fd47a63778f46a187467444a47ab8f0e1eaa7f7cfef0afe430a34bd07d0e6d1a5634b86110d29479e32184ab0d19229e2df88a6a3cb1c8c7948f98a3c71c8c8f0d05b0e05477e0168204a3bb10bc20d50678caa16fc83351db9062228a805c6ed201547662be8f66a3af0f9c2e648bba0c222d22cbc7f311763d1a0bac59702e946a68d485cea3ab089417151d38b2e42323ebc0db059e02a47e087d6a3a346a438151cf8e06418c2ea51cd85f6042419651cb9e8e181c1c551c98e0a471e42d888287270bf41c9487790f221da8e2c8970e09470e4328848902f205c23748678b9a11ac40bc81710cd47062cc874aa37f10e420251bd88720ffa8ddc81b092546e638b86fb236f0bd436551b5839e08128ccc6530dc646647a351b3889a11441ff505f916e22d4432885b0b9e1c140ec905ea3631af419351a1a34222da8d7c85d110146b689388b4a357173c38291a990ba225a8d3cec51e8d469617d81230651090e144828503c6090c01951a3897e42e28d0c8630ce9467e0978f14a33b3b1439b519b9ea21cda81cc3e7207146667a8867290e31b5c39147e1a03207bc43887e10691465e1e68144a32b0a5c0f8519381a606fa8c8c145021f044408786ca890b20443c5447f890a185c23f4fcb81c23f2c25043038606092c1cc518f823646361b987e90f29462e21083d5023a45ac1f8518981c23f928c3c7990261461623a83fe8bb7176c20b51838c32189c2404fd99fb2151a8c0c43f0be945fe21985e1082d1e8e40887a2a2fb0f541f8517b8cd61d4a8bcc3f1100a1dfa879c08321e545de098801303e145d625f817d0ae945ce2268fb6a2e31abc35d84fca2df19bc1e78750a2db184430e8480a2d720143cb4f558c5e3d528b4c08705d1459e37d87570e9d3d0638081431e8214ea8b2c6ff0cda080c2f251638c2e189c14051618c92457e36e873286d311c423c862886c30da435e8360a2bb08bc873515b89da13cc3655159829203d408e9153018925f64b2858d12f9455e0298051037545564378876a253039489451538f221e12089c1130d95454607a811ca29f17e425584b107fe00947b1477d80ce018c03481db0f821e543be914d82360034054514980ce018c00780132291452e291907a86970d5c1a586caa29302a43bd811ca28f03dc08e48598f0e21628a2c79b0f1e04728a1c00d0155450607a811d0f1a1e64447513f83be44f60fa87c50f7144ee3e08794a26f023489b51399f821e0a87ec11b21fa04ca89bc0c5226e1e0a3d4c0fd02e204cc3ce87a8a26f3f0405551358d8e1ae41b351339e8e44c6768838aa25f0bdc82b4f559eaa1c8a896c6df025a0ca4196912b844e079a7b1c0451ec500567cf806b0f3e204409a8015081544a604980bea24f216c382509d8b164272892c9d9073e295a595c4bb096e2caa891c5fb1e8d44863ba8894a23f3fcc2e6511d8d4a0e2a88dc0fd0261446606a80d31bc5445e04880c4a22b038406b8cf2a22710ac637511182c60cb2887c4db023944361a7815f06f9442e31e86d70e4944263758f751eba2222883c85b116944160e581daa20709c40f35101880e145a87fc11b21fb1e3c3cd50fb8cc21cfa87cc24721a543de1e282471ee21af41cd47278d9e1c9a87ac63721a91dee3bd8792a1e701f417450f1888a11ba877c6e30e7522861e288a0a1db080c1b550eb8c761ca2874c61f0735439e21f85f8a1cb18341c850e386da0d92448c6fb0cde2242870c6e51fb9437e17f8206a1bb08f414250db81b202ba4f3c6350c7a279a86cc4b90ad1435e33783c50ea543561f785d0a1a70e8c78b50d187460e5285ac12d2169433e2238663092d43363918f430e75432e3048566a193024c01950c78c7a1c8a862c5410a29430e31d9048a18316fc3798fdc872b0bdc1ca4f358cc63cd285fc6df025a13fa85ec62b0c5142ee3ba88a29f433e840df48a18cde091c45050b98dbe04b427e50b79e5215aa85ac6df065142ce1fc84f8a16302f4857c12d033942b617b8328a0af0e9c82b50ab83063afa854c44d2109429e0c18ed6a14b1924851c3b10e6542861b68706a13f1d9c45c873aa13b1b8c3678ecea13722cc84cc7650e45425e31a86d50e45) (ReplayFast.packedGroup 6 0x1e4020807706fa0c9285bc4450afe42dc84b533da2220c9a99dc03300ae4c4a99cc1e303ad4cde0bd912ea07312ac05e918308fe40e44344eeb895a3baa99ac62d10ca218c88c845d0ce54cce09181969def4ccc36485728537468490682c7059222dc77b87d5009a012414d53338aee15cc35a84cb064e078c0c24ef7a41a22dc4329119116a216c8d086e326621c0c0ad92510fce3bda998d1ad24194cbe36886d5166d489e3899226a65b08bc2fc51a18ca618b48d0920ca65708f43228628a6533af49569164a3a713148e951c9a39219d23e8c7d1115941f683e8f469fc712bc7f15327886e155a7bac70f1ee9426e317909aa61f18bc9874005884a001297ac15125e948062149200a4b3086492c401181ba0042919c6132465494e0a89252a31f054c8c7514f886e453a828c6e720a1093638d824ca063015c8184813888a204a2cbc6ef0b2d4a6e06c929aa54303f4950485981222162753c6e31d4d4a0e06c9282a64b052c0e047e18de61f827b7c6d91edd22c632b88b09e3b00e478e531585de4c52989c66b262547a632991e8a647054c09052ef886a4bba91ec15324794afe06b92be815b036c056516181ae4582935c0d724d5177611185dca4cb053c93252198c8a4862990c151023944de0689136a63f08640ed4ed38afa3b4a98ec6e520b14c2637b9308a60b03ac982530382c24c0a98dc22909ed461621e9184a2bf0ebc8af528581ca4a12930c22924c14ade11192b6a20b084488251198c5a41a22edc4330bb5229e32d88a6a2070894881511581ae44624f3c0e32229226631789e68dd71bac44c488f8292223a444c6eb1111221e37c8886910b087c44248618e26218228cc3dd0a313ee63ad8fb8a36b08748da52038092480a8fac42d23e948ae072922aa2f71bdc8bd53198c8e3b0a98bc42f204d3c960e78f24865f10b41974f0f80863c3a2cbc3b70b2e22ba98ac235076e0e2a989c6f720d93dd62df8ecb1ee9426e84d91e8a5d30bec97453119ec20c140bf8398a61f41f48f4514182aa450286ec2d921b915ae2c6856aa61b3b8439f51338bf61804899530b8dfe17a2984c5a722f53f0e1158fc2a60f0ffc01580bea60b089413882eaa60714940a253018856038c3b152ff8876155a41fc6470e6513de21c85f489e313c427b86ca802b20fc2a34005809e143c00a800500061e7c09a52fd8096053c3b752fb810e0204171866905d54be60e581dca4ab039c0669255013d4bde24680c6a21f03dc0aa910e801700f43ff876f00160fc28a4c001000605c23bed1490ef94bd626f9252a5e70a4492752f1a0ea17ba3e0c6110c3e0a023dac7c10f694bbe02280ed08ee0224976c02507fd1f6e3ed87b2a5d703a4066411581da0452773c22d1dcd028e05180a10c514ba617c8032a5cf09643be52e58062079a235c63b088a15fc23552e3884e136422e9201a4020fc2780d0571e0206060c0817f1eb54b86221846aa5bf171c2e286c50d7214cc96ec42f082d4b6e0698fe49f7319047dc42bf8f021e64062800d02610ade15f861f056d4b661e090d0a5af16fc3288872a5ab186439952d385fa4132968c5c70801419e378854120cd4b3e321822d0d123d8c23e4ea78d9e1a5a74dc2391135347668e8ea709163a6a966c4091db948fe07a923ea2a305248a84011a4f61224008411588ee02fa089c11502254b2e23192c9811a0344055426b84d618a2963c48908154b160e581f0804300f42138f9e8037008400d816508760222961d22301554b062188088a57f02448b05277829649da95ec7b303814aee01792ba8513115c1fe427f84fe186414452bb8a46105295cc6ff0be917762ee82070cd217da900d2010a8d4ade2f08208a56b10bc20a52b382ce0df2958c167255f10fc2ab52ad88661052955c3d9085a0ff242cc0d7091a156c06288590b254aa606e845f01554a9e23180aaa54b023c05552a382a24a2a008c82310421fe47e080110817108c20552a182963fac099529f845e022294ec7e90f4148fe0a49145247d4a6e2469136a533023494bc0d101894a5604680d122b14a4e213928325194a463c7928ca51f10c420a528d8f5e0722945c0f524a54a2622e83f0a50f14442055285878648aa77ac2291de94a0e7e087fd24f94a0637d874ea4ff12fc2ba527d88ce0fc4008c0110155006600c801f01110c6e18d83090d9549ee2118489094145367e0914ca4f3119c055527780963e8293ac3db07fd49ce41188210f223f048a1811aa4e308bc2fa431d86160c74365526f809e00f42108fa0a4db05448a34099812e0264314526b891a0312934c4390801499e14b80c2a2c3122c062477180721dc21d6c3ad22c10aae14f82ab0c5149962878132a4c703b42388099017d48f607b811a815b09640564265842a48f212fc25f0c020992930c4390bf1497e26d8fd8a4bb013492dc76d24b31fa41b95205829603f47f58130a283481408e480b82924502002c80b1f3e0014205525781be3e8292ac09d053e0332929c1c11e36047283dc42d20f53b9e0778ee6a4a300f42148f9ea49f0244061524d8a1e2eda925c85d10d53c2e785888506ca0822924c09b1eb5491e0298055226949160bc8f5a96ff034c5bf50a38c921acc851524382a6046a920c149247f03d4098523d86720dca91dcc5d084e31ba800d00117e9))) (q (q (ReplayFast.packedGroup 6 0x8d431e9016a8fb08e41c7547b8436482aa3cc85b1e61442e1cf910aa0a3102482854778c5a21e2a3ac5811ffd4f1606a92f285ff0bfc9e2547382fa05d2a38c23d269551be313845108a648d4019546d8df21b2aa35c587219951a63138578a8cf010c020832ca7470e6c35e8752a077205443285bd0c6e4e8c81d54659ebe15c276fc3c91dbd41e62c59078a8c71d7c3dc81daa8c306249ab545f8b1a3ea27bdc3a91ef551762c5908ea13f162c84f887ca8b719847a3545987924d3aa2bc18323dd5156329862f20f9514e88c84d90e05469e8d388a29e2b0f2478a54519dc23e62831d31d20c61baaa27c1bb036e026c0664f8d8cd23e32a26ce711cd613746b652d982f64b62995c6692655131e29b8535098e105aa25d22b0369512610f82e2a88f16fc22393c8a2d302048b454458dba3fd2a21c6f90b4e0b9aa20c3ab28814f762d293ae9daf113476b8fab099613349ee8628a33f12dc2a086e726da0db48cf8514a8830b64988c23d1f053c061d582f704823c0443481e3262150fe1e68ebaa87b10d4202543b879a169c75d474983661d240da53e581ea05249f25043a08604caa1cd36b20d950de1e68f44a86b0b0c0ec827ea86708f4434543185ea04a41bd8328a85f19ac2f1542d8dce4484798542b886e1012417c82f0265508e37c866f0b4e508aa14c3c72831509e37c8532a07b1b4c1f7903d278550963379423879e1d4a7b7c4b91edd502e1e681430b4e06ea9ecc4ab21514e9625b93a4837b166c2ba86bb0d92502c1e481bd27b20d8a862c4b7218950862558643283f113424050d59fe64352264c70309b217320a0c1410992045a870c5bf21c13f3e3808fcea83b1c04126541b8f22208aa0cc17b21a1505e1d5934ca82b182c354838aa82712642d95411810a12caa07c12f03d20daaa06c7fd1041502e01f8041032943662be90d896ab15f45aa505385ee414a9acc18926b150260a984e4a1e30fbc87853d58b66065c29f93d4a80f110c43c54058cc621e2a01c4890ba950063e587b2a7ff1c0c26a9118a7fb015402b85e8a7f7189c14153f983e21f2c3cf53f78ca219d23dac7b503bd4fd637c859d21ad4e6e25c939a90f707bc43d53f39fa212829f8c3a721554fbe32886e50bad4fb612281d6a7d70e8c85553e987ce4d9a9f3c0c51fb73f6c0e052c3811e036496153e5a1fe04c28fcc0f702a247e29f1c039007a13a29f0c6e50e094f7e32a867490731bc42df84470b12102441c860ea6930bfc9a453dd8492091401952e189364b82878c4e921e2064e08c80a703254f6e36c88651e994f660ff9110a7af0f2487653d5823213929e9c6390b994f461d580bd23063e0a417c0170f3d1ab6270882f0d594f3e3e08690a79b05f42cd8574a797131436553c98cb621ca878c57b21e14f1e2cf8143036d4f1618080329e631b4c798536d8da64db29d4c6d327514ede32a93b6a7870fbc88c53c184060d8a9dfc1690aed4d568b293551d794ef6323915e869b0d3415e4f318dce3cc29ddc0e101b2393c23b8cba902f0fbc40b9118a773126423e47f58fea1e82814c6d307de446481484e8a76f126c33953b58caa18b41f7849b276744648d78672a763166c9d7c17d23dd4eb68948194a6a717949a985e89f6b21bc7da53ab83d20db41b14fb182fa3ec29ccc0bd273a4e629d4c5bf0dca4d7a99cc2f926714e9e33586f70bc94e962a084e4a74708c443c537b8af64dea9d0c76f23114e7e0598198a73b0eac094937ca737111c2b653898af611149c453998c96187c8b68683246a07947755339847e4ce29cbc6170c4e0a1a7d8c5991f614e561f3847ea72719bc1e58ebaa18b1b9c8624af98c6218b457c539187de4de29c7c3c321f14e36041807d05c54e2e07580bea7133cdc9bd53878c7e21e29c2c22b05c54e0e0f18286a703062c18c827ea6ff0f6c22a537d817a067284ac3a121294d8e0f7936288f701fc03e837c88e711cc23d8628a6f712e49bd51ab8c5a46aa9bdc4450ad94de6316937922314dd62bd9374a6f346bc33a505d8eea217a19fc4b90db216f41f7857b067d38ce3088db38c3a11f21a1c22b06f90cfe2228db31c6615b41a1833f20b94dd636c862d09720fbc22293750b994dde1f39118a6eb470c2b652d5a5aa0e629b9c6570ce94dc60ce80eb20554b4e1df92d2a6df0f0c78b536d8dce1504383536b80ae104c0195369810e155a9adcf0f05720b04112935aa6cf126423f5365906221fa876c6ff21d92d5625c856c969303bc17543e387c6133a452c1890b3622943138576963b2d5458e858916912d162c48b44a6c71b9432885d720c61c129b0c47f090201147b0535f8e2212e4445535d86fa0caa9adc0e705d5419e3699066907320e428b535985fa0f041cd5357848e0f0c1cd506ba01612ec2c5906b11654d561179353886617e270ec6450d25331e70e825d198d46c635791b0a12308fc848535190ca218c2e782570ce94d3e10186ff06c60db43824f17848e3c5a820c59d20814d3605e8198a6970b64322828103b2458a9a4c24503fe075a9a3c6071e8d458e31a86d50b9d44462cd93449def191425580bd10d212040f18f6083f74d1411f82f903c6075c1e582a103f6458c77b85730d6a44429a2d343030a15d42bb84cd08a600ca9a1c4cb08a215ca9a0c44d017a192c241533f8086) (ReplayFast.packedGroup 6 0x51e4558473193ae40a44e94721868a135ca6f83b70dd20bbc8af862b0c821c844e68aa3105e2a9a390c8b30fda1c4c80789d3046a54441c8460b8c821d6c39844d7875a0d12265c6b527990d16459876529be0edc37482ef17c21b3c766834509962734a49947513a24ec44e444cb8e2654544e943458c162f8436782ef0dd20edc45a87df069222dc43294df068a4c54a49891914f62a8c31a950520722a9a1a2c6cf11661d9445b886529be0edc1778345157a2a8431a902928ea2b0481c8a7e868b539436788b710c62194a6f86e90e320d1422693412152469c1f38499086a1c84968840109963b44118860710d23e0c0ec82c30cfe174433b8aca868b0d141b686cf11661d9445b8865116a537c37482ef0e2646cc5408a7b0b7a18d484b8fdd09ae12dc2e88a7d03b2542419251b38d9e0bbc37488b511661d943899475154616f47ee84b527990d1636788b30eca22d442d87df076e1ba41778713068a1c1c0f4933923662a0453d85bd293e425a8d9d475123e246c888460b97c21b3c45987ed116a537c1db86e905de1c4c8d99315025a545454080bd033605a41c8860b29e23f7425d8ab0a3672f84a6f86e905de1c4c36f812d2a2a2af425f91a30a0210dc8d9817d0af154563678635201d54260ba8f4f03164e5a5f0cbe12a1222cc37482ef15561b4ca86935eaa270f641ff4be197c2542445994df076e0bbc55c84bb0b164394a88c1691da943963f68f6521c92f86a78950905de1ba41db88b50fbe0d2445987ed12822aac369935f0c1617042e1859f072205b40b5875f0f5a070c5f0950f8b1a2a6aa84cac52a1222d4a8586e905de1c4c55c8aab0da612dc7ee950d8b7a2b3aa85c4bf27994846322866924215426a398ac4aa0f194c33949df8c62277aa35c65f270d1806a6f86e905de1c4c25f91a3025a1b7c280843707fe49d49a18ed10b0e18048078f7ca34f0edc17791a6a01f1b7c09685bd116e22d4432885b1fba12d485c85010a7e0f9c80751d7a3ae11f28d3d1a7096a3b442b9860128d5448e44b88950eca3b1489147db8fb606fa807c5d10e0e0764807483b829e20ea1a4c04d00960d22a82c3b7241a22d442d88b710ca1ba417787130b7a1b448d0933123324464a7f8fdd01c60dc41b7842909763c82a81c4fd0a02154c1ff50e5a1ca15baa03c63b280d4d1e1ff8500a62b18ec2bf90cd1ffe469c2b088a31d8a3b949a34ecd873e5392417c6d1076e483445987ed116e194c31993148e5f1c4c330823910f10d1e36e872e83db1ba41a283470e0e07b40a7882e91371c4c11a863310f122362228ecc8fdf0edc17787130722226c76887ef0c06223298ad3512629540688c94ff07ce14fc27c54ff8da21c0aa7ec4370a0153ee32184ab29f310fc21b8db323cd53de0b481b4a8a353042c69450a9b305f42cd947324fe5362a7ac3e70a01537e1ce83af29ca53ac1ce94e5075e537aa79c23d0cd20b6415c54f1897a153485c54ef8c0a15baa76ca9b29822b12a75c3ab13b553a625e854d0a6a14dc35786fd065e13faa73c54d0b69539637486cf115d538e3298aa6a9c316f455154df846a165ca6ec65f1535536e2c78aaea983197c2c6873ea267197c2c7873e9413198450448af85de0edc8998725115e5302a6cc59b02fa09cc2da8165032d535e13981670b6909ce2da92ff0b6d099e13382730c51282632f8a08a9ab0c640ce5347a68e0e42a69c6750ce64c0438154d18cca179a8aac5bf22aa4062a67c4ab0b6d1ab62de83ef0d5953363ec82ce9d37198474d54cb82f2032c0dc51af8da6514c8d794c688db4f540cc849908d90bc62e182f10ee9532605a81790331531e38186730a7e504a227c0b5089e1202a62c15d028947461f391d0a9870904171505d8da616f482e481790b61b4c2de8816a98344cc83e54938972524a457c8a30c0e3b9445754bf915621949a554a7a94e1cb2a5ecf43212d52ee1778390a8a71b4ca2941c58b82170c0e28bdca9731eb40e154b78c8a1a3aa49c57d234f524c2fe8603234e1c8aa5ac6d307de47429ffc62f0e1a1b4c39190bb115622a4432885b27fd52ce329930ea9630bbca4b53a58da64e92a57c62f0e4512a61158f1087ef12a41fb847ca17716f485d9096a95b014c02881b2a9570eeca2d505da0ba4f0a236c0a708d952a60b5816d0389529e35a85729da30edc17785730af2161c0b48ed10e7540a6814920c8817201c20554a584460ada828c44720a1071600b81c4a19722a44518fdd1086432a0e2c7b30387070c02f81c4a94716fca164fd38b023ffc7a18f5890c321847e99018a133426444b54a182be0512a4fc4d31fb95276329909aa90f08e4a43549b9dda0ae2306c60d07214ffe36993fea933135c8e85497846a0e7c8858fb3071547468e89118a70f110c9c354958da63d32768ced1072107be0f793eea9271c344458fdd116622a489154918cbe1cda7cbc6e31f2d523e770900aa91b194c805542d8da612dca16548b8b8a17bc641537587724832814c5bd0dc61c3c36988b7116a219442d8817a7fe3f720c9c631088a12e49ba9029102e05a40c951c586da4712a44c6dd0e59521e331844310e53b5e33487190c863b5aa02c44728093cee79d88b4a90b187c14254838cc23a9aa40c65f0c7a3a9a891d1230e4551fe3228284a79316fc9e45017873e)) (q (ReplayFast.packedGroup 6 0x764364916310ca22747c38702a34f42fc1a2816b155a2b4431a85bd025a1b7c36782ef0e261ba4382889d112e219444585cd096a53d286ac0f50ee141861a2816b155a42fc367906105de1c4c374932f1576469c8e289dd0c7a1c94451934b096a43529a5c7ef0ee9469e09686df129e252c389839d073e2774322823d05b25104142909101663de49a584bb158e1c648d18501086e3c3678691a6a69708f456885bd0eea217c9a551c5847a0eaca208a8b15a252fc76450bfa0c20d140b58aad1f722b92830d0610d9e0d14177816b0e261ba45568adf0c5e47144ee839f0e4a22ac454886515a2216c2de911929fe3f741f3853f096a42fa8e2d061068a2b7c0b58aad025a1b7c1d58ad126be0db48e28328a6bf04b436f86cf0dd246ac0ec832d238b1b249af50d589764f345635061868a2b4486a812d0dbe0d1417787130dd216f43688ae515be0ebc83084b50d92222c8e28328a24f449c454535f868a1ba436f86cf20c22b7a997d4f121a90fde22583f6a6571c44a234f8d8e363e3298ac0d725ed44ce3769132a1eb1b6487a52cf8dae51d27a6c6d91e992be63178af8a4bb1b649975055887e4152804c7572011417e368905e9f4f1adc7d351d1807649728d9c59f29cd469e93a932aa24301fc2fc50fd8762192476150d582d60d1455650a990ca4dda830c12d2172140429f91d0a0bb05443b85029a89e039c0dd500f846a26f2804c59920121cb4a5386af0c3a4702804c5990c22185c8e086bb0ae53e462d0916e9efb16747c84ed1a1821dca63dc6f7285d2f86255848108fe45b4225926923cd24d625591e70d2a19a49c6492b89561a4a3efc6430d1a4b3c34947318b42533a301c229064912de2cc908c86931f7c55d416b896e0d240b582ef0e62180c2c0857d0e2624ac53f8a7d0b32421ca518a8292574f742be8713155e50b42de8abc8c070d243988581096e05ac37482ef0e261d644958a7d150a15043018a80925712dc3ac83490e6205ac37482ef27ba15f43898aaf158215043018abc8e631cc41a384b702d62ae417787130b42421ca518ad68e6312dc1a4816b0dd20bbc38987df0eb21d5c2a08add0c062b3a390c61702fa15da25bc349068a12dc2c089350e6112de25b8347125512de1a2816b157612dc39883490dd20bbc389872115ca160449ad3b115151c863ad872089a72b1c2be857b15ca4ef4545434989a612dc25c816b155e24d425a83490da616648468a7d28ea22ac5588865292924d60b5834909a612dc3ef834715711f7e3ab8ab88bfb1d5c3ac8adc89a71b4c26986e90e260bbc85d816b0fbe22a43918ab10bfa50b23efc6d30fbe1ba483047df8da6134c17786e902d615043ef483f8b4245ea3efc71321762ac2356c7591569134e269950d02d6134c55c82ef0e2650b2269c34909a605ac17787130eaa1ab463d942c8d5b2ae4304c6412911134e369834909a6182438982ef0dd220fc56746098eae0d1e1d7834689a715040b586e905de1c4c55a8ab9156241749de8a7c86930d140b58349096e2aea1a4c34902d61b4c1a286e905de1c4c55d85410d590d261a282ef277a1b4c374871315ca42ec56841fb873a07ea0b5d47302d507167d98ecc82d71cc40b68731038a0d242ce816b0da61ba41778713158218bc30489f70cae2af42de860309a644848d74609a8461cc2301c6d3293220fa1a4c73102d62b14768873083db425c8ed9018838b1cc40b58ac10b3a0714562873102d61ba417793ff157907163ab90870bde3ada0b5c16b02db1d64443416b8da61ba425c871305de2f842be90bb1efa22a44518fdd108618245aa816d02d61b4c374871305de42ec7be88a305e222a48608fdd10b61f7c41588ab10c62b2c0e284e51e3a2f720e2d4230c0617042fe86d327c61ba417785050a8a07b498483b3069207120f6c6e905de27ec49a83b50ebe07b41b794d29efb1c8c3178aca97c33b4456e859d0dd20bbca118a010cae2f82768c59d0df21d5c3a5861129112f8656786d30b7a18b49af8881112e531a398c3450e622b1c1a28be112561b4c37484b90e260bbc85d834515a13b36177900897c315f4572492b868a2b92356cad10d5a2a2a41fc5bd224253fa398c731105f19043ad94888e630d1456384b90e611fbe2de8ad08e630d1437482ef0e261c869de8ad115be4174545460b82fa06d2300c0f521f90e4611c838a868b0e44a6f860b076e1ba41a28f470cbe483454b44d78c2e3b0a1c8c3b70dd20d147a385fb29564834a6f82ef07221b4c30084d71d9a524c4e889f7158208f4a20864505b229fc140947503b2435455e460187221b4c1a28f7d0b0e0edc3748f470c0e180426b8ecd068a3df42c383b70dd23d1c32f94ab241a537c30b89cb152e245c48a89f105b242449a24601a77e1fba26bc6e9068a0edca6e8f4687230e4436786d1159d0e461a283b70dd23d1c32f8a8d07220edc37483451e8e197c7be8a910b1653c45474391868a3df42c383b70dd23d1c32f91730c022a4a1a2c3910da21a6c36684d7068a22dca6f8713107e274c540823528d62a4a1c8c72109ae0d1445987ed116a0edc37482ef277a457c30b86410e6208d41c8882f125616f4814935f158124ae17783b7116a1f7c1a488b312562a0455e935f0af605b40b581c4905f1ba417787131e9e3b4425a8fdd0b7a) (ReplayFast.packedGroup 6 0x2c4e07784b295d7166486b4a6f9eae4b8218bc31715c5278e1e493551e010c5e35785a1284a2b6c4ff8a99064618b436e8ae10dbe2aa42d086b50d5e0c5c56a866b05ce295c11c89e1279a2b0a4f0c70d0b7a15f4a0288ab212d0c5e32a83230c5a1b7457086df1552168435b86b50d661ac435789e110d6220480c88a70cea289c55b82c3058a0f3475d8faf286e276430f831706360a024f0c85d0eca3d3484b8a870afa12dc561495fa80619ca391c4b921e10c8e1918acc88931bbc45743238dbe0c8c55143cb9152216c455886f0dca1b3435b86af0bae4eac38243238646228c76283cb20a21b8c4fc866108910c8e35a93cd12be414437194750d9a1c8c1d583228e472784537910b13c50c8ea3a9051259e1b8c3668abd0afa41fc391862f15d602f49be8b1306464e5c7c7495fa66e257a205c64b0815257e366947520a20e8c96786e30d6a278455e90a70306257c4ae8ebe93c315f483f90c713c10f2e9c783caa5a70efc96993c1862e3c029dccf59273351e445a43cba0a21b8ca3a83cb0d9a1adc52894a704060f249a78f01112e4d543b294f32216274a828cad1079641448bd866b0d5e0b9c1e694a6a6a710cc845c2290bf13b1e3668ec728f217fc4548722a0a316845684fb5a36a07949a94f8da6f63d3e79492ce9e031adc35793c08cbb43b48ff8ebc88933ddc7a38a2107724b6452843cba9be0f2c568440ba7323c020f5c65d0dca16fc2be84b90e1a18bc8ed91e30e463d5484c804d03d6151445588a9051a21bc431940510f220ac42d85d50ce611249f1840b29a50f2e1e594750dbe1b3435a8ac90dca19747c686110c3a199c5658a9320ce2ac42ce8fb5284e14fc8f1857d1e9e2af27dac62f080e47d42ea886b1e7e1d9444192cf0ce64ee45404f8d8dca1b3435a86af1f1a2af42be90510eb2422c565853f0a8218bc55887230b3a14cc7da88aaa0a31d2c2c3859d15264144558508b8eb2478c5654f8d8dca1b3435a86af0b3212dc8e08a810eb216049678acb1156478c437853f0a8217548458ab09487416c96748f18cce47021e5c9f9079623c444893930eb216745498ac91596419c55848f1a9be2b423a6c6431f190f2e1e594df0e9a43e4521474da8ea1abc337874d0eb2434c56488f115950f2ea6f94e5294e0f2c56854a7a94e2942a72c3c515a1537e54994750dc641fc35a93cd157952fe37290650dd552ae0b58a52a94f05ac51051e38dca18bc8f151db8c5e4fbc8ed8722a61b197c2c6873690fb162c986887ca77f111c9df54a3878e52662d0874ea8f7168494054758dba2b3a995c8b7116a219442d9434a35b18b48d74a738dc646b47cb4a43948605ac53951af8cea4de444184d910b653fa869c6cd28f65264a4f90d30b0215f43178a9115862af432a932b1e622abc2ce917b157e1b948d7532b8c5e227444b88630eca19d439282c328e9434e36e947b2932527c56785a128f61b7456286af153619543168ae122f61d4c56b861f0cde1b948698a0114b208e49958895235d527e3ac85fd0afa2b02a4cc6df151a51ec3ac86dd0dbe1abca1485a122f61d4c327866f15561b7481286df0d9a52645508447154e2aa455289f30c5e1b9411c92d710fe2254a6354998dbe292aa3dc6b50d5e16642b9861d0ea551d6431867309322af453f935127a22742478c62f0d9a1c8c8ed88f0a88f1d7450b8e83896e287a478c6e50ca217549f785d30ce217bc31786cd0e463d5445588a910ca218c42d86730e0a1c0c07184230a8a23c419c8e8291e3084c02691d122c623c4a3d425584aa11baa1ac6e328a53ede218841889af49fc7db818d09ad19e63179163286a19e2a20c3e709f150be3bd9150a85b096c66953ff87f613ea9eac4ab08fd4a7e21e929ea77f197c8355281879a4a029bbc5891fed42362cd908ca6bf162c7fb534b8dc61cda997c6410e5945de2a684bd11254266369862f0afa42647984fcd84223f323cec79d0f9245da918c08d018546ae21b804500a2039c7e150ab81d60baa434c64309561a423f7c1c514b605ec0e28a5b20a61fbc572861922bd1fbe0e28a5b0fde2b1c4a7894b27d51fbe4348a8b153a071452d83a321564dbc17b84430c761c34501905713ba1fbc79a50ab90d22a2c2bf86cf11563ffa182c64326ae1b1c1828f8c90d321a48558ac690d321a40e28a5b0afa2ab485fc3a302f63b52434c86913ba1b3c0e28a5b0dd2431c454885b217e2ab49188704a17f2a7443489dd0d9e431c45490ab158e111c4518843105622ac38e81c514b612e47d48b550b0e05a41d182f727aa12ac3ae90bea157253c4a581c527d6296a434c94f1296071452d83a721562b1c54e8869155a15f41d382411f060b0c367894f12964cbc56f86551ea921a60e28a5b04820e9c43481d90d9e253c4a586e924622b4499791ab15bd4cbe897817f074e090477b523186da42b28e2c12d0dbe0cb282bc17b20ad42b61d1812d0dbe42b285fc25115be18bc38690bf088e280c17282c5182e3cd285fc447217d3e6625d85891f3142fe85f8b54a34f458c7f99096a17f05a49ab506185b20a0a7f3cfe72461000e41d80031e413e1e78d81209257190c4954f81875e3e020e2c34520c242fc3678a031f0e277431e839f038a1c927c3c34502d62ab485f86cf0dd21b7c09683ab15a2469c1b683250652)))) (q (q (q (ReplayFast.packedGroup 6 0x219437186cd0e1e12e485d800b0b1a1cd436e86b70d664dbc9ab832102d22d547c684410c0a3d1c8308671223253fc3ae870509ba360c19985ef13c62862830ca790e9a2a5a813d3c31fe73fcc96744c9a04e002c264905b8b16163c54844c98016132482d858d25b2286282dc4c925b2287a264c25520960c8c31a866106061b8c36683bb1eee38d445b88b51d22219442d84c8a097002c36e950f0dba2b12748c6610dc622a4451885b1d8a3ddc7a383b31d21409e36e8a5920960c0c00582550dc60c8c81383bb149e284c2c5857d149a425c82d8a5ea04f1984813504b8cc20c0c12a832307664684813ca4f1c6b1b8c2be94bd1e8d28c61dd949c8dd74194444430380161b7c2658aa10b1a2a320c4c89d298d002e36686df064609540c483031c6a002c37584ab0c8618d437186b7149628c47538737073a22dc432817b0732189c8eb46eb8c6a1b8c37586971463197c54646eb923e246c1ce839f1dee2732005c1891c6a0c8c181863504aa1b7c36694e31d4e1bac518839f154e27cc1dc800a94631b8c39b88b70c6a3a9c1ce891b123e2a9c525840b26a22732375c25506061b7c71a94e3064618d4753839d26de292c12a86e30e6e22d442d8e350dbe0d1450d8a3107921bac5524feb8dbe2a3275fc21922c538d60c482550dc60c0c71a87370cbe423c35a908d152138d635a818904aa0c8c18188b30eca423484b91991c6a1b8c8478a1f202a0e7496c8929149e0e7c56089271dee2742748ca1f14be2aba71ac6b50312423471a830304aa1b8c8478e910e6e22d4a3c8aae9d231ad40c4908d04aa0c0c371908f1d2138d635a8189211a095418186e3211e38d444a8ec50e6e3a4632f8a909c6b167c12a86e30d9a1c0c12a8303064618d437186df0d9a1ad4357853f0a6647d475f8feb0b9a3a4442f8f9b1d8a38d419c873a9fd718d438784d509b242ec19990cc9d7f0954366870494bf1b3435b86b51d7d28c636686b728b11cfe52f8345146111be421908086071b7412a86df15560c0c55c846f158a2a6c3719399261911be36e8fea860706248e986dd03120954357846f14520d1452c938f14520d1452c89430dc64cc450094ed116e21bc0bd83a320a6406418181972992187c56b906120d91546770930c88df062436e832304aa1ad4449853f0e5e2b7425586430dbe050c8ec91f50aa210c44a389430d6e1abc23e847f204e02e4044837908dd062612a83230dba1b7c35a81890e7e2a245558a2920962b147b790790a7e224c55c504b8dba1cfc7f5c6df1556095454d947327722ae27a5c14b1fd604da75fcf4506da1c1c3f1c53f11251cfe26586df0e7e29ec5508f6915191cfe39f8255064618d40c486e30d9a1adc837908f143e29fc55f8a4f0b024b3c86688a907660ee442d934f13ed1cfe12a81890dc60c8c366837f0e7e41bc8478a1f14fe2afc967904b114619848ce473f84aa062437186df143629ec55083c11e961bac3f187370cc227ca0c4c2550dbe0d1439f8a4b031244bc39f83230dbe1adc53d8aa1216e3d2c0b48f7726ae27ca0c4c255225e0c8c39f83450dbe1adc525891f066251840c48ebf11463b147bb89f29d7f40541ce933f1d7d44be780873f84aa1b8c36e932b0e7e2a2456294dd28c91cfe9958255068a1b7452c932b04aa1b8c19185bd0dba1adca308189225e2824998873f116e1c3c5448a0113b64b4c54d533187762802995c255068a1b8c19186cd0d6a4cac9989051068a291a998c6350d9a160496790cd11460eec76287370cbe292435b946113e14cae371908f0c6a0d1453f8581219a0ecc1dd8a4f21f227da969c23328d528ce1a28a32a4271b7454d51a18dba29628ccd32b1f2d447636e8ac521eb1ad4828506f8c6a1b8c7d688b7116a22cc432885b0eca132626490968dd73eb437588b4a0c3048c9b55051830651a4829504b949e4b4c4fb503b9512474c55c46eb90b63cfc12a83230d6e1abc37593ab26393e7629f84990b710f5e0ab81c91f3a0dca005c6e30e7622dc4328635219a0d142de872f23424cc48cc93352232056c10d80e30856002c1eb94cc85970b34165925a8fc71b7c35b904d14364f04552472f8dc63e5c88394fe87af1cbc1b983d720961f8a780c6df0dba2aaa0fbd21303ed0c5e7a1873c84ab4f8c571831704a922be1cf88ae862f0c5c54c446f83fa0d9a18bcf010dbe41445619397064641bc78042558dbe2aa412a88ab1e024b3c5434255950e3c0418b832304aa219487a81d907de160440a86350e1a16f454c89d90cbe110c322940708de40ec11880a720c227fa81dc6610b7a447481d425586463c0431a858107de219487a85bd0e1a095454c511d87421cbc52b4255902a110c12a946a8c0f1cf439d86072239503ea0785168b4b1694a125403847250129f1c3170d5e3e529cbc57d15514df62be857f15e94d56808857d209123c63ac88f0a5c312ac2dc4f958eb216847ca51e58bea1a5277bc0bd09564d348c181771ded13a625c83ef0af613a28ecc6b50d5e167c29e50ff81ea052487f50f18b1a3dfa18bc31709962b0a853c5ef1d7129be316858107de29bc96750518d6a4232306c6ed28b9158e1dc872f1e8e1cf435285630c190c5e36f831715513e3e2de839f113622ac80a43179e020c8c31a831723b22a627abc4b90afa4792780c6dd15c1) (ReplayFast.packedGroup 6 0x22ac454823704760fa417988631056216c3af901b29a50a66316867511021d949c89097053646b4374944683db1f8c506816d039a002c191860505320b2451281ed066a2b4a164c60505321b34191825503f618d484b88ab10ca3c0450681cd0fc6195c813865d1eaa458c16182c903b20bc419983358cd6510a199ca8313aa09041d08ef285e300ec8ed91e30a8a0d2214cc7e3141a05b40e6800b03f6095419186dd0d9a2b744a28a29128218b432b86e914be2b1438884b9147a4de433a91c907d2220c43f836f10a2205c3e982f10b9e0bcc19a8333053222c411d9462947b1b741458a3d2065297e81d93b5153528f63f183c72129181650687e302da0734145800b03f6095419186dd0d5e181451e85590af6528ca4f894314522a2432b86e91f0a40cc8d64a3da23a181650687e302da073400581fb04aa0c8c36e86cd0d6a16042be8a3d288e1ba4828857d0b020a2ca4f892714fe18147c289d0947b1f8c35794a2941b1f8ca14800b03f61ab412a488795ce2892356ca5f1499073635681cd141a27d444387e2941b1f8c0e6816d0016287435782550fc607ec3568f7102d629320e6c6ad039a002c0fd87e304aa1abc5758a0d147a3dc40b58a6a95d727f482087e28d5b073400581fb0fc609543ac86ad144a27f49fa8ae782d6295252fc16b1439290650f816b149d0a361468a40839b002c0fd87e304aa1b740e68a0113f64fd455c49fb94b205ac514428d82d629b20e6c1cd064609540fd90270ce227ec0fd87e304aa0c8c35a86af051a19bc82091c1155d27ee00581fb0fc6095419186dd0d6a511c146816b13f62abc9fa8a4e93f71f8c35a86af096e2bac52341cd864618b40fd85bd0d9a15f414d88ab10ca173c0e687e313f6002c0fd825514be05ac50c4a5f8fc61abc4f890d714910736431870d0caa111c7aa867310f2094c10b849f1dde07324fdc59d151d0f2e25b8a4e869301347e6428d93ea0a340b6902713f90c8611c89e0851b27bc25b89f680171f8c1e6825503f61f8c00583230b7a1b747f5832106922a6c2fe859d0caa18b49da939322f640ec5008ad7158a1b9438883cb10de218ca029037051a19d21e5c255113a297a190c7e304aa07ec7f590d30d5e3e3c19186b5212e0c842ce93931d7645ec32783cb15a62a548138a8313f612dc55f49fb93f60c8c84b88a910b618d40fd825513c22b9c7fe43cb879609527feca53047227ea190c7e304aa07ec7f590d30646425c454885b1156219436686b50d5a2a3c32a83cb06422acc25b917b155e161c5384feb8d5e52643f14f8f8eb23ff2780c3ed0b9923c655c930915ad1b7e321847c8cf3111c54641fb9fd60c8c78086350e1a41bc12a85bd0dbe1b3452581fb1542111c47889f30cc6500c11c88ab10e6217c43f9097202a15fc1ce839f14f6273405e9039154e44649f4867891e31abc84087e283f71b7c48f891b20de292c7f583231e0218d43f186b50d5e12dc2cc88f114f62a9c24d84430caa412c7c7867313e62734440866f0eca1d4c0fd9014a16f3ecc80a50a7a10e429a825c5bd2096423643f93b6a1031684a1250798dce102432d91cea0df50a43f14f858746102c7c2807100da0ba23f1c6df00161f8c556506d873e2772830c433082d416e32290dca0971c4ca4341cd842e094c0e681daa0371514a04870a9f3707441274e918c6a447c14d4a718c6a3d5a452c6430956113423e47e380162294748800b04aa0c8c36686b70d6a1abc80d908d14562b1c14d88a910b63cc455d87e302862b9c381870b23b2296c372836d06ce2a747cd8a70a037002c1918ff395163b1e7f98f4c9d23095400587ee95cf1b3435b86b50d5e1f8c0a183c121c61c2a53bc62708f929c631a870d0b7a0a6c56c8a2b11564594a018a02948b29dc0b58a44941f039c1519448914b1b7457246eb82520672302c6350cae197416291ae8ac7002c54586df14f60c8c30286350cd6095436688a50afa158ca1f943b0b0e3d5c7638ae68ac7158c3758254914b19ac2b182550dba1ad43578a7f0b3247048bd8759148e05ac1e694468dd7285c0b58a468c0b1b7454445638dba2a242b190f50c0a15f453f465d8cae0b147aa456380162a2c19186050cba0f1c8bd8587212e228c421856321b119761e388a514fd181636f8a7a8ac705a486844c9a92a492c44443219e9a3cc453e400b8996002a181c3b90776284a14dc57d212d002e2b186eb0a0a0954825832306420d14181800b0b0e1b7c36686b70d6a1abc50787e3028614dc29e840700ae13245488927157e197c32e839d073e274430289f704720ee414d8e9115824b3c77b8a7e8cbb002c2c3832120960c8c31a82550dd6158c50786cd0d6a1f8c35781430a7a101c2648a910cbe2afc29b86e30dbe1adc80d907d13ee0ecc32e4a0f8ac609541908345143d158e375825520960c8c19083450606002c371858d0afa425c454885b0ac628641e48a5e8ac70c8c2de8635060612e42be90971156228c4218ec51dca158c005858d13e11bae00586eb141e163454745638cc2158a507caaf0dd7416c005460587921972264c6e30dd50c8636e84c906421814538938f141d1816190800b0b1a484a190c00b064218144f1c58d149118165278321a71e13244fb800b0b1a27c412a8323060615f484b88a31d8a210c454885b1156)) (q (ReplayFast.packedGroup 6 0xa6614c8ae28d1f10fc3474869845e3bca347c22d0ac50fb62e48ffc86cf2dac2318c54850f0a1c30986b30e5a0a1c3ad83ec850f2b942e28367050e08bc31086c50c261acc2fa8ef309a610fc27c847d10d10a1e572828706ce0db436385c50d662b4456c8ae3263a227444b88650eca458c80a81d9073a0cb2143c367062a31041b386230c260c645728bf50d1e2dc4143825d13b91a3e4a780410c461b1c2e485c7241e0e6452d839f13ba048c059803289a7171411784f687d72d945e7825917950d9e1f58367110a491c36386b312960cac1d5812d032227745568fab09a61a3a507c223040d221636386b3064d0d9e1f586c70d660c9c36383ed110a0fac1648366910b3f141f592470d721b1c35982c9065606340918191014a283c0d5836290d32ab47f98ad08d1f30445f8825916dd0fae02183ed0d721b1c2e483eb044a079c16c8f6d110a0d8a1f5cfeb03b2491c1f685c50b920fac98d8391045248cc2b1843f0c421b143598ad115ca458c42888a9212e13e42bc8fcc87d7186c30985c718561a3c3488c1510d212bc10d83ff0b5e2b444a68949151631745f28c7307d6056492b4feb863e3faa822c47707fd41062e285c70a461062442c5c50b9222147e292470d721b1c359826f22060ca408281ab0d9a029280dc4f51f050d9e92386b90d8e0b6416f82751eda0d9c1b14fc58d721b1c2e285c906ca221489a43678d72188c36386130506410416c82df06ce406c09f8fc4a083188c309828305b20b7c7b64f2d90c63cb281dc03b04323e822f2c6210c2617927d5c5c90b8e3eaa81bc0df07ad3ffe30986b30e593c2e072808887db0fb41b68adf0b8a17241bc85ef1e162b8c85181e717ea428c4ee85c515b21b9456886d10ca218b48e48257075e3102791c2231ed90fb62e285ef07d92c9e2e285c720c10fb6a458adf07da3ffc19886c50b8a1acc5938ad118562fd4639903b182a31e481b8aad09f20f9c0ad8219007618b456c894d13ba2b8c32882cd27660dcc2158f22a06f056c10c862d0db2136456c89dd15c6173437282cd0a86217c8e88831206d40ee16185c515be2c9c56886c50d6631e456c8ae30ca21b948d6937928822ab2593cfff066216bc2d5903b164e31bc6408b83091a2a7281dcbe5185631bc60a821b01c20f5a7d5c1851f553e0e21b92d0965b280c16289dc964f3e0c1724b01964e2c042c48b2c9fff428c7854fc583560292785c75d29150fb602192470d8e17243598fc506520fb4112910303ce3c2c0828f5b1ffe40e60bc80a4a0371ae436385c50b92081c3664fff81ce3e0c1744f0b8d72188c36386130b8a17247854f838d721b1c15382a306c50fb636386b31f8a0ca402183310c46184c2e485c7234a04b47ff81e7050a3e0c059840300660fb402a92289fff1b1c3598fc5065204b41988087041e4b441f6cad1129a25245568c2b182a2f9462e815701be0fb49054fc58c260c7c7e294891fd509be2e4826f1ffb08940f34feb8d8e1acc5688f1915c920e625d88389fcf0d6c15e4fcd89a62ab2785cf0b22693f161d7875c9f0b2f545b58bc101b205447f34f71801a4c8277ac10d2491175e37286d120ca175a779c43d0ac53bbe2ce874e9d9f03647e34ea39ae235a41498ce49d2310ec7e24e83a24e12da6edc62f1ecd34866ed8caf04b237b2575c9f7058a274248dc91b12863e344884ae789764272535c6af0d6a23f252fd32f096529067548d2109163a7251ecd1b09223a62511c6cf23c528367578ea30916349a4eac65f2695251633586f727f925060218ef4920310c495d920691fb014c02b853c91634114062487f9236247c044484b811a4f9a40bc4630fdf123489b47e3867a07d23e9c057258108ee0f1823a8ed30e7c11a83b90e7319842a246dd8afe3ffa366c36303420d9a353c42f08310cce37883328403080498546058b7a51da2f2c0b5090517662de8635109640522b5c769071d061e353869b0d421aa40c345638b8a17d22a2c7390a8a1a7c89845459e8e1a6439c44cb876e47a225bc62f0e490fa637791ca879718dc36a857f0e550e4611481e6866b3b1442184bb0b1653bc80543338cb61762191c4bb0b161bb47674321888e15aa178c09500650b9e38c93ca8593002c021804106550a6e0bd905285331fbc5154255801601e4021804100ee4d7211dcf0f0bd24d4c2f24237a956288a0fdc00b287e186c8dc41ed9f660e420f5c65b2599002e3f185a1046e09540fd800b03d6132c3f186af1f2a07b41e38887213229020f6c25500161b9c0fd85410fc60c8c36686af03da1d3a11bc7e30b421f8c1e681eb04aa002c37381fb0a820c8c366928103db434c8f0909683d709540fd800b0a821f8c36e86cd0b4207b41e6917b03d507b635786dd04aa1f8c0fd85a10016150436681eb13f619ac17341eb95ae41e454d41cd82d62922005c1ed001607ec12a86dd13f608dc0f68a0d0fc605b40e6800b03f6095419186cd0d6a221c813823b02d6294c52381eb079508ee191825503f6002c0f68a0d0fc605b44439027046e073436686b51446285c0f58e82846f07b43f18a0d0b3a05b40e6800b03f6095419186dd0d9a1ad484388870c5a195c4fd90270532158c16384b7046e284ca238321143108de38686570c5a1ba40b5890111fa293c52484b90afa0a6c4f08e912176) (ReplayFast.packedGroup 6 0xb445e080a5175a03f43d0813304df1e64a5c40a580122e5405287cb0082014c0828f5b01262df43ee8bd501a60b445e08c5702b207043d68781222e1f2c62d92df092209ba052c2d117aa00245ca804116d6036444b8bad020a02943e58bd516d6036444b8bad035a0fb42da489785a22f043e58bd518ae1e8495042d198ae2f540ac8009172a0b440c6818b16fa30c45b580d301f2023491247dd8b5a317a3e5cc5717aa056462c8009172a315407087cb17820b440c58b7d16d60d9c91192c88f972f5462a80e10b66315c0ac85c50b8e07043d687810b3e107462992bf16fa06b45d6850f25411e86282850f04dd1e7e35c86c500a6015c29c478780e201cc2b1477580a24322353c1051eb516ee3e587e687db171462e86850bdd0b46028906484df314c07dc5c50b8e1a9a07cc25104ba096c5f683ed1815002600482d11842046410d8219181609bc5f6400981f20b44610815300122eb407a811b223e03d40258c5505a230840a980390b8a171c3c687930f323e7c20f923b0846314c20c8505026a0cc419e905317f9002607c8c5505a230840a9803900a603ec0048793224e16ec5be80490ed63f0491e811b178203cc3ba82f18b92171c01f82f08eeb2dac3d092c88b7700243c982d1184248f40cf8bc0801303e488f80088a87087c1518f6c801300e407c8c5501f60b4461081531f3e01345fe800905a2308408c86c70b8a1acc195918f06623bb207dc41f0856108c85d8c5681f30b44610815302321b1c2e286b301f603e45e080f70656046c137878d18161e042a18b7d231e0cc477693c517f9150e07c8bc101ee0b44610815302361e543f481190d8e1acc19580fb0b8a463c1988eed17fa099419e8c4903562eb2169c0df037d03e65ea82d11842054c07c80d901a62dac5be803f00a2069c77a8c5b175a435c30040f985a230840a980f9037d03ee2e2820f043631746058689087a17ca07cc2d1184204642dd8b6103b62fb41378c0b04361ec43f287af0f1e054c01c811b02420ddc1b9800901f603e437486d30ede222c2a188970e05076e3d887e50f5e1eec3c7815300720864991811b06ee0dcc004801301f603e437486d30ede076c0ef87750c72217c78042d198be0b442e28ef118b90b4608c80390d8a1b1c2e485c70f0e0b445fe804d223e1e7c605821317aa05445028c4905a60a445be8051164e1f7401f809320c200ca3eecb2705a22ff43cf8c0b042601343c3803916d61f747c24b278f3e302c1688bfd0072013488f821317aa05443c38a0518920b4c14881a516f90b4e889878705a52816109804d051e444c16947dd8b92094412c912b17d91e7e5ea879f16fa1f745b5808d140a0b445fe911f009a1e1c7e0803902a242745f682111f411f762e4910317da0b445fe8a050f761e3c88282510fba02545e080f721c6046a3eec6210c2611f49c5479f940a1e3c0288bd502a21e7c01f80931eb603cc08d479f80720b445fe911f0f3e2fb41088787009a2f540a8876f0f62042c5b547a186ce31623cfc051045628147e085c90086079c881825116d64534917814917823bd45d642d18f0e31541108f6d05a2038c06b8c0b05462df23c3c41f21b10b461688c4106a62eb40a490cd066200e47cf879f24810b461108f6d0516428c3d0879f0fba1e1c1688c0b05462df4063848b18a62c9c62e42d184423db414585c50b92085c5f68c5d03ce17bc128867105a128163cd8a052147434c6204a0580722ff40268a05175a052485191190ed6447488fd12718a944765028bad01ea44743cd843b085e447c62b512781c22f5288eca05175a1e6c07a86b90d8e1afc2e286b3223a315c90f9031223f4994629511d940a2eb43cd888f21ae16a462d5119883e43644348c5ca1b3171488c4a05a1b2281460550dd81a248c286cd0dd17fa084c5fe804d00721714871876b083e436288cd2712475444e2e286710bde317286ec0df17a928160af8a05068543462e285c725b928165fe90d1069e43745028c5ca1eb03840e04a0598b6312435c861b18be2ff436286230b8a3bc4938923918aa10cc21f8c0b0572314c2998c57051e142c2448a04a1bb4374871c15117a9437601c90a321ba3172296c52d0839437686e834f1892057c0298331009a1f1c8718bed039646540d68b7ca1c708bc2e4804301123bcc20f8c550ed603740718b6b2206302a851c2131816428c62e50dd8102171486cd27118b94346198879b21a1435e28285c50b8e14342888c571f6e314a869c353066243469208baca19b01340258bfd06a62eb285dd04118a509be36386b304de0ca281ac0f52069428e2e2923918bd1a1e11686870be542761f682510151426604685c50b8e49ac94b8c5509224b74629509781e62f0407b80fd172a2eb402080a580a6029284ac25d22093f9e0ab87db81be1f6c1674f238c36188c8298fe71e452de606980df16f141e61118ef2a0df2e9c0828b8e9ea719d47a984b69f9330ac19c8c068303060402a861b0c460f0c7e481818d8e0602832c0410b92171c04d8107006541860d58116a0a717142e48223041141460698fdb0185412e7ed924e96771eb40df4a45948a2cea7f9cb2d15bd3fae8898c729f9b06a41604fc58b8a171c20b4c418b8a17248f94287850e0a620c0c18126ad28de5338a37038a2ce2442c22b1691))) (q (q (ReplayFast.packedGroup 6 0xe400481851f06134421b85c50bea083c111832f16fe207c3c8876f104e108c9918c24904f118400481851f0613449918c22903f1ec43c580a51f8e11823c5c067014a038406f8c0e88c300242e2832f0012061480d82f108ae02940338b8f01be2e5c2308b9908461e2c25288270f6e070a3c5c009030a406c2e286710bde2e7a230c0a500ce00240c2901b171e037c17884570b920fb45b18b9f10d22e440ab81c90f5e3f04057825104b20e445c540678012061480d82f1086e1884309806709021e0c5cf8009030a10dc309901b05e2188403384810f06029423080d916e1118600481851f06134423087790f2202940a8812088c300240c284370c26406c178862100ce12043c184571f061344052804516e211849648bc91706014477a877ba5462eda230c0d924da1dec952406797aa063c00483ed030a406c17884571f06134405280450d8a1b1c03380e1161631ac5cc8bc300a2024c9368f5b0f2e045c3fb85830ab606b4636406797aa063c00483ed030a406c1788457014a20ec5cc8b87103e2dcc5c6878b0f02209c3d681c100ce1284230848b172d2e3600481852036171495f832f172d207e2e491030012061480d883b17160fb45cc8bd5031e207c21b80a5008a1b1436380510126150c8d58f5b171a2e4408b804d0422055c8208b971747108c9d0483b801206147c184d1014a011441d805101263d6c079925290772f540c7800907da06147c184d1014a20ec5e08b75174600240c280eb008a10dc5ea818f02c202241168bc896eb03dc929483b814a054400481851f061344029805717764a8c004818520360bc422b80a5175e2dd4211883a97ab17248818009030a406c5e5c6c70d660cb25e0c0a502a200240c28f8309a24a2a5ddc0a5161600240c28f8309a24a8c5d84bad88463e7a5cac78f16fb1ebc0e14b6ba52204825b3c5c92452440c800477181ee1dc2353c22f1ec51a1602986a6830b061436285c7001242e493441858012061421a868525a12d8606f80d916cd100e2878f20830b02942018b0b00122df45b58feb170631cc5fa804902b200ec0e087ad0f621e043b7900116c201541458185018e10b44764b8985820d4c0d94b7f809e01345ff47338e66318a201c5b300122df4028804516d6188436286c70c2617242e386b308061204227803302460cb40c781ad022d100e00486c50b8e100a5bec08700e206125b5c6210d8a17242e381e7210a100e85c840296c3083c7b69000961703845bf483b89163f2a40fc03900762e2a343c1ad0b651a1636290b887d731cc9268c66830b011436286130b8e1acc96883ff09fa113c0928f5a824f03f441d40a597ce061400486c50b8e1acc5bb8be5087249a409383eb09a6029440f84fc87d7171434340a580122f9c0c28b77024e2f9421c856317a22f3c10d8bd901c62e240a980390b8e49a4268843907fe014402286210c2617241118229179a2f2c02680a517b61204049803301e604743c987951f3e4964783833d20822e92052c53f0149049e2e38be508720ffc9348051008a188430985c907d61204049812700650fae2e38be520362f6c21c83ff08ae17141f68685065e3bc43c18b650be62f5c5e88bcf07d6083c027842502b62c2a593c051008a188430985c7086e059c1ff8f0b09012c2e06d8f26940b08bc788481f87da10d43c183eb16ca2f3c06d85c707fe115c96884d1203621a45c48bd102a602bc3bc879102410fae2e4825107220faa0c2c009103e0612476cc6f0916319a300c1490c01225e31c839f2039207e2e2832f17ae122c2488bd917c6171c21a83ff08ae0fb45b292c90ef21e4496884d1103e2e240ca915103462e9240fc3ed16ca034401b843525a2011480d8bdb084a207c5d292fd041e158c5f2481f824a030402990391eb5061600485c5030a0cbc5eb47ab82ee49120c2c009030a1eaa3eec14921a91e263e687888f53156c28887a88f0717143c147ab8b8e2f6421a83ed07fe2d9422b91368f071a2479e477f86a631020c2c18517bd1cce638850f176515e61cf872a830b108c004857903090bc636285c70d66100c1ff843709f906165dd818501ae2d94046846327e602aa0c2c0450c261acc0c78733030a25d40bb82f0830b03e45d2818b1712035c2e485c70efe0614548857d0afe4544a0d84a08eff171403980710bea2f922bcc5c70af2115c1ff843917c915e621180d70942207c3c092be88c317141974459867a23b21f6c5c705a310d482240f980a6043417840a58d8a171c35984fd24d100265ea82d118b602945e083ed16fa00245ca80d3031a062c6188b6b01f2023484c8367a27202a2168c009172a02945e0818b06cd0296052877f014a0b4462c83ed16fa316c2ad87ab0d8a18840b48579012200245ca86130b8a315423e926b091a21643c18ae9161619643d381b90322118422c8173076630c41c28f748f5731645b583ed02d2425c5be809106ce316c2ad90990f5605c21b3cb6b07da2df40528c590b52487462a836718a61f2e245913687db02941f68c5b0eff16ac62f43ed87da3154893877f175a435c0288009172a41945e092a117a91dfe1f68c5500a200245ca80a518b2010408281ad1eb6316c045809316d60d9c06e80ab0efe209c93d8c530f4310c482043ed814a0b462d78c5e814b315c5ea81590f96) (ReplayFast.packedGroup 6 0x17e44c6883b1d7116961cb8041007e011403c807b0b4a1c7627d847f20261dec2d785a90bf245cc75c86498e6a1e2c40f45a5872e1b8c2d2853f0a9a192444a94fe8c93255c1cb8ec51eb225422ebc2f704a91696020804509f5132625f8041008a1b6c2804397872e252c26490808b4701040228ff88a8718bc394451588be4b22270c6c90a0113260208045098f1abc35d8500872f0e5c4a543c5a7ca14521cbc397078a0e9c49e88ff112205ac47243c5878a24f222ac4091e5d0f163ac8939072e0e9c00e88ff02d623949c9859d12464ca448a906712650e5e1cb83a780f601dc03c807510fd0e5e1cb83a91286252c1e2824702f60e6c35e85a512960e5c0bd90f7048e19bc1e293a3074e13221cbc94b078a091c1cb8f89114205a40c184550e3a131c264c7590dae161c44c89151eae249a263c0432866246c493445588aa19244a14455928619bc03a80790eaa0bac0d382bc882f0234068836724610b9e22a8543011201042c384c70992050c17394e912f90b9e2a18089003a13242d184170b8a0b9a264c4c708aa150c044858727261e2c40f8587099245d44b244c98b0e163c8ba8978898f11542a180890b0e4e4c4c384c70f16542c4d144c78a8602242c3939308aa45dc4c344558a86022400c84c90bae0f2422a82f50a7511562c384c7003a050c29f87012726080c20b853d0b4612d422a89631356268c2bd86d9207d11560a18587079206dc379839d0286007410184170b0e131c1e485a308aa1c0429e86c50d8212d429f816903761dd415682b3217a209c27085810afa256a270c6d70e5622a4451882b10861384442895b07de266a442d37b0b1a2542413c9730b1a26822ebc5870a8602242649013098e14fc3808143079200749c991d30bf2459420b853d1e821b240f48f4506da209c44289ab136625dc4dc89b10caa175a442c58d12da25bc8318970904f266c4d1899d133e1b64a5f44c78e02050c29b84c70d924f5a264c543011201142c393930992209c44288c90f16242445289a2921301142c788a512d522162a180890992209c2c39393110a23264b1858f12a122162a180890992209c00e858727264ca420a878b0be60104022888512ee26c42048d751d0a137c74f48858b0e163c9d7896a907726b42c7896c904f161c9c989570b0e1e2c9d7898a903f262c2c7896a8f171e2c2c5881e8f1720ec4cc44c98f16161c9c985430112209c264898b107716344b3478b8b0e4e4c2a180890f16209c38784c912ce26344c8844307de18dc41d9005119222149e4885f292a2652442c231046a4d64484483b92ce115c02284b30be6264c24d8e868993161c9c9854301121e2c413858f12da0fbc4b784d1008a132428585570bea3a2a264c4c912e1209e020803f1332207c4d1817d0329207e2c489768f170074994478394863cc2173c70100160bd4173477b808201142a684fa8eeb0ebc37943b187621922379c00b05ea519a324c23d0c9248d2342c05500a61b2435d836a8b63015402886270c3a0b022a1c05100a6161c1e481ba89a703a4789448381d212ca216c42d2a25118698f83eda27648f21a6c21b206d0cbe379915485e3163453840fb893216c2033c6e30dae448c382405f80be006c07d806717b2035c17840678036019c02f80fb00362f3c06a82f196ee048c17840fb80be00fc00d80fb065e2f3c06a8b7700a21eaa197c01b065e0d345bb40fb80be006c36286c7022e0bc45bb80d701aa03ec5ec434d81ae019c5ec432f80be00fc36286c700a20bc43d5811685e300fc2e485c70ee9017e02f80db003603ec06e801b17b106163108613090503ee5e7806781f62f92030c431082d017e5b2801b81b2019c00d922d01f62dc200dc06701c2033c00d8b0b0126150c600805f0b92440c5f7800907ce1884309910504a211f405f405f81c2006c0338b0b0a863004028803f01263d6c079805f019e1ee43df8793030a2ec40308c4d054e03320c2c03f0d0a046c5cc406180be0d048c3401b80ce034c07d8b830036014401f809302ee3d6a00dc0670126033c06682a70516006c028803f1eb603cc2a180fb0b92440c02f8061176e301c5fa8c510d0a2e7c641868b02361e343c987c50f7e4b148828fc904a2221207dc43d0f05006e04980cf019a019c0498051007e3d6c36286c7025e045c153826f01e6019c2a1805100be033c91081310a0a03ec00d8341067a312c60f92650456058c7488c4e803703cc5fd8bff067649945fb8c030456006a052d3f90261019e06f8b6116f203846078067025e014401f80931eb603cc36286c7014a304c0d38123022d02960e187ad0f324884282851101f63032033c051007e024c7ad906f174e03e45de8067172a49b2033c051007e024c7ad906f0012137c6084009814a002417883ed00ce2d842308151251a0294004818508c205447c184d10f1e0482055d28d1f821e3c7b880aa85e3019c004818520360bc4310861309021e2c197834d18de30543bd821b18550d36309832f0f1600240c2901b05e2188424084d3069a1dee3bd804f0846207a1a6c067030a002430d86230b8a17241079229164e08241a68206903f02942308151001206147c184d10ee21f745e480f9176d1dee2308009030a3e0c2688437014a319c820877a89a731bc197c00909a61e2c052846102a2)) (q (ReplayFast.packedGroup 6 0x18d44f048398cb620e2442c04f11091fd61a087f4815b085c056490981b24c922ecc70d0bb10d2601d8348920f18b49db487d8dda21f2482c711280523fe36b8f5691f31b5c9aa45798c7a15e2274c6d909d1046e0a4811a80ef10c403b48f384224b12477c0d3249d1be637c8eee87ef190c1fb414186020502475c00b286123a600591a491cb002c8dc432780160c9a196c00b06590ca6005832891c71ac435986b50d5e0c7246fc64323ad0cfe388833e91bb002c82f41938af6064a46bc64317c1234e36b949291a31c4486548cf8e224e22465c0d924f923260058f18918f185ca3748c38e2250120dec17d0379230606f93ba917f0eac9c04005829e0012457c00b239922861ec92b48e631d6439848999fb649aa44bc21b24ad046e07a811a9123002c446c5e1206122160708bac90ff12ec28b90cf103620da436c6fd27f920ee26f80f50292462a29cc6af0d6a14e2413cdb7091636f240fc05700a2381467b848b1c0115c62b891c31e9911860e584608feb0a3c109879c8657002c19547eb82b207223bdc5ed20191dd600e929e83bb144495040ad84b202b400781dc8e7310dc8a5471d81a62dd2379c0d32095192607a92648baf0f5421083f48b4b109c01e80e102ae1daa2d1c4f502ca4c9a1dec1310fea0ef22a2c08100fe17da293c6e70caa10242ea886d09250d961b090df06c913ae36786d71651138e2138e8489ab163c39743a784fe07648d343a1829e04ca164c4eb0d3a138a12ac01d1dd6421203dc01d00a63fc203cc0d70916031a03bc523240e00bc20c407586764902022c6d70afa41245aa403f803a04b40058329234a1b247d3401d89aa007446b88ff007e0b2417682f504aa0ed4472403f807e252c38b893d0fd6002c03b807900f60df418386fb008a1a9437286e704aa24cc49183b300ea171483a866b0a4e3aea022c36d0fd60e7449e8045125a1b541d08e8312710e8601f894b00f201dc1be86fb1f2909563f5839d09aa23fc00e88d70472011449690b7071509067d98ec880eb0ecc7c74045874e250a021ce431982097470b404188c6391a01fc3a7128600fc02083a30de5010601f80410b4a1dea01fc0410b4a0e8403a803f0086405c162824111c5010e01f80750082169400e88d305ce234201fc075008215142d2801d008a00fc46e88d311a2230417786ef076e524c9a088de807f239402085a50742194c01f80430776090498782c3073a09fc46140758a8a0e84338807511860e843ba82c511ca09062a283a10c5e194c01f80451eee095445b4075803a01d401f804300f2192c12082e9050515163ba85a30776151447245a38b46151696c85448b4b1b3c36b89808a8b007446b8041074215142d28907120a238c36b8a308b4b0ee42d1c911008201dc03a807900f621fc1d086530dae160484d88e48a8b0e8431786f3073a23fc1d8c3b90e7101061d08671008200fc022807900f6002c1d885a309f619242a2847f0bf216bc2d48eb88a8b010402284fb0a7e151400585a3076219241d089610e5e25722a2c00b0742194c1d885a30e390e8600e88d70742169426a863b0cc2175c465890d04660e7c2a245d78bae0e842d284d5103e230c36a85bd001618ec80b8827073a1bcc47185a30dde0eec446890a904f1b5480b82330cc2002c38785d9088a168c485481f803a2374463897f112e241a1d4c6e30e0d0e86020804300160ea41d08eda87530ea447f85a50c760074496901d11ad1c76491871d124d16962d289388e7308e439c4545877215123eec39f0a891e2e36b858d26a9175e2eb88e525b21b5c3bdc01d11ae23fc80b88c307561bca2ebc939003a175c46b4775803a235a2ebcf7711661d9496785a5a026244226ac00b200d13267a78570872f124489b42f189725142173c6ef115d0b2e329867484ab218c9b38676806b012c3ee401d84aa0e5c2d2893d006a1b8c3bd88a910b622ac432801d0d9e16f43ba870f27a61c14381836d09aa3f7417682c8806b00742d287750c7a0e5c49e86cf0dc600d417388bf0bae238c11a910b115622a4432885b1e02132447482f111f2194ca1a94ff0e0a3d540ad82ca899316f4387946b11d50bc6367804511d60bc445288ee85cf0e5c49e834509910076173893d003a175c4bf88f302d62432173c93d072e01e403b807500f60b9c3bd88a31d8a27544b6477b8b4a1dd431e893d0d9e1c941ce86f28eeb230c8028939047a0e5c2d2893d0d9e00fc02186530c5e1dd4141923505860e747a9477584aa169449e864b125a409c48847558ca618bc34b45a5928624f412a877511ca05ac264c5d711fd0e9e03c80770eea0df40208043075e0c9212ac3a7003b002c1d885a3124e09541cb801d0b4a248c2c58ffb12850ec60208045097a153427f43a9873a1faa12ac041008a13ec29f86db0a021b247dc801d125a24e41cb807700ea01e403d872f05ce095200ec9a70ef626542d28397008200fc02285bd0c6e00744da86db1f7213242808adb133e12d432984451dc6162c80588b31eca15bc1d88169119e066c11a83a9121d00762d2877b132a115c1cb86d5003a4d7c4cf401d8082007425f800b2a051c76222857f20d516961cb8041007e011403c807b0b4a1c744b045a5872e16944ae873500ee01d4020803f008a01e403d84fb08fe404c3bd85af0b52) (q (ReplayFast.packedGroup 6 0xbec17c81b50a020834049912907f2258a5dcc28b056223bc6714bb59ade0e743388169031e326c5da91b5206635441c6c62f0d9e09641c689c4976b0a2c15889b519c5076e0ed88e8861b055c8fb826483b704b4a788bfd0d920bec18690b918020bd42aa8153028a2ed45dc8d931b2e037c0ed82d29803086c69a8d4701be0f5c198816102892ff65fe812d18260caa5fec21b09a22ff40a98bf702421e343c787810f5e0b4c6c98ddd067237ec0d08dcb035630040d592f319f12ff610d812d1aaa34d46a380df02ae0f5c19c8d6f034234e406f81ab17fa338a609c3ab1e1d303e67c80d5249d303686e8cf891d304b426888e91be635ac601c0df16d705445b548e9825a134460188e9180f053410d8c0717ee454419e878f1bba1ebc1694c07843635546a3833d206d23a609688e9032d2ff6148904a91d3300c5fe815309a204843c787af216a0bd436488e92172301c0b08c0ba9e20512603c2d31b252ffe02b8bfe97fb42d417a812d1a6a355416181a1033e35bc1478bfc980742d417a86bd025a0c9402a8f251dda2ffc2f14c0181aa33e25ffc12d033a065c364812d0016025428083d912b52ff61d98339056e27aa5fdc6fb05ea0d8a5fbc153231a04825facd47006a364a1aec35d26052fbe00583110d952fb6138938a97c32f845f682131c512fb671f8be1842a086c7104bdb9c56084c7204bd5869e5282518c08d14612f261b480be8baf45ac2eb4bc182ae40ea5dec1610fa501d60a4833b00ea25de94e837285fb0bf44bb40a5852202925ddc14b029234ea5d7d42f01512eb65d68baf19a611746654baf88be118c7474bad9d12333c2338eaa974f34142458e4c9247283424684891a25010e0218cb312451f5e11c87d697330fe4019424184820e3a5cbc00b0b8a1bfc8db47dd846a1f721f4cee51d8a0bbc1db83e89723111c32a85d88b2f194c2cb47698c7a1da22cbc235073e165a2a4c14f0a1e15224c3c051130d2e3e2119286971b1adc36484f897170f5494442bd89164afc242840c8143026c05082bc970f4b948de4b7982b23f625bbc3090d9612f40f8468981de1a2421e84b296eb0a8c92a4b73839e0a9402a84391e1e099c49c927496e3038423189090f5a1ebc3cc8fc1228648825b2c0f5244113fe20a907b098213fa0eac1d504112d8e0a589b496c3039c0444b299652325c0708c8e9653037406c8d40964f015411180889617055c44b4a73846a52ea12dc25b14e5281e32b86550ca2281a539ce1904b2330a538c293082d0e9600582f7074a4b5248ac36d06f60de438380890a7e4ffa483c2f903cd23662cf85b4898b131448a48d58d9613e41f380088feb46ec42445078dce3cfc42d90e10baa141c38147d98da2214442d85cf0e0a07641b683268faf195c4394647845208bc19545cda9fa13f2167c2cf154215fc53d42cf8afa160453f41f188720f74200400f851e036410987d7059e003c3ec87c903e113563fa8fe484a703d4921415b88ee0ff207dc62d0da216f446c88d513e2195407d8a030e1e1b8c26a89f7088e4c342c688b70e5e29cc432886310f2056c2e685cf2a0e0b2c214821704a6127c82744d581f6280c37189f109aa27cc36d84bf0c8e27bc483888310a2216ca80464789aa27cc53880fb140627c48e98647089a45cc4fa85ad1eb211f485488b689ab03ec50189f1276a27bc8e989f50a821352538c0fb140627c479591f10b0e27bc7cb8f51120d03ee3ab900913ee03eca2289ee81f703ec2bd857f13e63e0450040fb93f21b4407d8a010dba22ac431890713e103ee4fc80fb1f0227ca433c49b13e103ee222862d0da212e42b883ef207a161c433853f01f5290e18189eb076e27b2518d2a908be45e24f0c0fd02e126e654282c513dd1e7617a8326814b084c3ce87850186003400780a48a1b03f42868132936b03447ed90dc93670ee487d49b1844a0c9a478c8f10b1a2b62478c587136226d42c489b3079a23c24d9c3cd22cd26c64d88587079a50fc33389b30d9e26d42c48ad3156645dc0a18aa50afa52bc4518843273605a40db49b593622a524d9cad51363161c4d6c66b287d26ae2728707134f04641b6832886cf4a640468366934704a41954099813202fa4d0c5df1dd9267e1629372932318d44c846598cb2402a4cec0ed0965266e21a84b29333229c7ae8f58932b1964204858f1db9264e2cc917293231b542e8498d8062074423983fe93170a4c4774819a20a1efc3c9811a8f571bc4204865b0b12111c25d88190925007600e87aa930f00747484981803a3bd20c0c01d030125fe00e8faa8fa700743e9497d803a3bda205c01d08150c1600e830492f30074a1c42ff803a0bfa4bbc01d283925ce00e8ed692e300749f8496f803a4faa4b6c01d26d525ae00e937092cf00747754965803a4d124b1c01d2675258600e911092bb00747f1495b803a4ba24abc01d1f85254600e8ee684870074121494b803a40ba4a1c01d1f4d093600e824c927b00748154939803a3d82499c01d1ef124b600e8f5a924f007477c4033803a00ca044c01d0111100e0a784028083249c0208e4f08be3922020c4670081249e65d8cb908ba32d212dc25b04ae32c2491ccc504b2386a48dc6c529ea002248ac71728d90c5e18b84b6922319bc3358206921f007421d8f32921b021c23b84049217) (ReplayFast.packedGroup 6 0xd4601843f0c0204b40ca8c25206605a4a78875d073a42b40ed832b05da307c4dc89c5139226f44ec8239048126e633882c5137227b44ff82350481307e005812d183e1402612c3af0eba309435d9080984b0ebc3ae812d03b60cac35e9080983f0fe420a92f0980f054460f409f8492027c15d4c03806a04b43388bffa17213ec364843917eb191c2fc45938ce2164a300c0350ce218045d0d15d025a29c627d84392659248606a8cf490cf04b485c84fb0d9249841964601806a19c416383af0756180421f875d0aaa422c01a812d0ce20cac890812d00161b2428080350ce217dc038884f260d216642c89c90936272a42cc671058a219c4dc484f85f61b2405a89428bef17dc4a280888c03002c096891b006a42e427d86c10d921802163c12d058d203687384fa8c03191c19586710872079c2f9898d0cda164e81988c918490b3601a812d0ce20b1e85a83250d92076e0968077801649842804035806a04b42688bf4806b04b401a819503b601dc01a8921059a381c6c984d1025a351c8a887970fee1e344298dcb0ce216ac76a8e0d1c220ebc2ad875d0b061cd424d859283b7037c03b8035124204b400594f10aa616ac2688b6b182a30c203bc0351242076c0b382cd025a002c26886711236065c1d783ab0eba53c42a985ab06aa45ec0dc80e5225201ec183845706f203cc03b82c71896381c6a38e111c06047ca0d927a858f134406f8b6b058d0d5638b91970e86043a163c2c70e6a059c6be8d391afe21642ad8ce301ca44a403d892708ae0de49d3858300ee213c6ba880d24f50b1e6e991f91af100d649082cd03b60b0c09684d1058e0d54300819d062600d21aad4f10aa60d52300c0df058e248416681db058604b4268819d062653c42a983550c02300c06f8d7d1a6a326c6a8846314e21ddc48446019af24a8c6df435582ce04340cf80f118550b1e0ed82cd12420b1c1aa8d93031e16ac708812d1a8e18049f285110662380c9598bff09ab089c19643558346384408681a11c0e0b0ca78819f177233e415b8ddd052212344f842c7831e24840ed82cd09a2301c601812d1a6a052c1668d7905a61eb43c080df03b624840b385530b5635fc1aa8213058e355497b892701ca338a1aac12d1a6a16ac6bf8553029635e416987ad0f021ecc0258ba101be002c48d8167004235cc2768c41044e0c6c78f84d5124e0d5407291b519c60a2c97b4c41825a0cb46a88bff007622146ba4c0781be02540968c07181f13445b54c078346014c06f800b123635e45d08d7f03861eb44038781180e141425e85250a461b2c6ba895b07a64b1a603c1a31afe04340cf8bb919c6355414892f6806b312c01a8d4697eb301c6c14bb982be2fd2490c12d059a16e42d9867112422ee40ce4921859a312c85c84c3098204b427d85b329e2076c2688c4106263b5404a8c2120f6068c6078c031af234d46bd8d551aea10ac109850f1242100a3cac6c1001604b448d806f00fa24cc3ca875d0e8a2632610c0551841312e06f80e31c0d3106338812d059a16cc2dc90b90d920cb45dcc3af17712fd61a98144977316843ae44d59af2351c69a8d551ade038c26a41558242046c0aa8dc294e30964057477d809233a223dc0d501b6321a183c15f185504d607a8134859b076c5dc8313025a134433882cd08f60c1c21d85af0966033c0768d83180600d66ec8d93195a085c12c877d00690c1e166830688f70b34a7881db17720c4c161812d001613443388307087616bc2d48c15096611ec06780e901da0d4c1a782b717ea2dac6fe8caf1a4229c467d4bf5858633947518d771b0212444f84307825a42e427d84c124350b36a7881db17720c4c09684d1095a129c183819518820b342d78167124e360c6018bf501b632ba5faceff17ea37646568ddd03964b9a60ad07b082a0f8428042cd83b653c425684a7025a0c1c0ca8c4100162ee418983ab09a213fc60a8c4b01be036c1668ca9193e329428789ce9897300c6ec8d931c06382410b842500693126a1280cc8807012c2014c159a8e34d46bd8c9b1aea354406f8c15009600dc212850f042e3c82620c15f17f90c1e25384ad29e2076c5dc8307062604b4005818f016a11dc27d850102ce16a42618927185606d402880cd27da24ca618cd7f1a7234d40ee8d74985701ec1bc8144984b274c16289f89843256c01981cf0659307e0aa81491b1930560a581591a65304e671808d1935303e77e8e091c0610945fa4c0da67202cc4994c01803204525dccbb918021344603cc031c2930060968bb91b052ff603d837911d12ee62d782d1825a067485c84fb09820b425dac5c90d8e079c195496382a23e1c76747e9825a1fa2474c10d02891fa607685af09f611dc4cd4795a77a43f4983447585f604b40058501123611d40518942871b35042d78d4883b7076c6f980df09a204b4106cb6b1ad5076e0ed814d025e086c47483ab075e42b4096800b09a2301c4b18d4717ee4544198833b066e1e343ca8dfb0f021fa41bb838d1b960654106828b0562303a1c6c331073a19c40b4818f195a2ed48da9033071a37625dacdfb05160ac4606496389a204b40ed8c07029a04bc10d88e907560ebc856800b01be0b4c1eb87ad0f5e1ec4198833b066e1e043c787e502420ddc6b78bb51a7206545dc820da36a0f4419585a10d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d401a94f10aa6155412080510112039c72f85530aaa014404480e7019e261ca78812d032a067c00585ab0f2a303c6f38ca31bc637a46c38463177649cc93d8c151bc11e566b18d5f192634ec6b28d2f16e2144460a8d5c848315542a984d10f2a26340788089048216ac4068cf31bce328c6f188171bd1203653884d1101929c66b18d5f192634ec66e8d6513cf118c94d498d8aaa134433882e505d6033c4c685b7034626b44dcc4d116d638524d6c67105ca0a2c6728d49193a2d8c69b498d851619c42d5875d27264acc474838d16d633e44c689ad02361e343c090dd25ee32aa4d6cc9f1b1e205c6c8498d994e362c86e915302350e364c6838d191e33646a188171a89263646281c10f5a1ebc3c08fc11826030c6428cdf254e3382462c157029634c2433c3cf03751e5626886710b5e2d2430acd69101a37b20aac671006a01d400281550c2a15542a985f3215604b426880a08c2b15542a985f329e2002c096891b0c2a0ebc0c786488c2b15541be82f50aa617cc855800b025a246c30a80890172219c3ae88e509da1e52433c2f5025a0cb42a9800b12361c547618611225a26343cac00b025a53c42a98c150b5e13fc2d58795181e37aa3cacd631abe356c4d6845d14f1055600285530aaa17cca7886712156002c096891b006a13440aa83af031e0adc324c3fb0eb917ce02880e5011117c60698d1a89ff44544f38d0289ab37ac5b58d66858f01444624155825a0c9448390b4800b04b485c86c9000a0b4404284fb006a134426a85b5058e063c0aa44d5a1721b240028085075e01fc09691710ce21d7426a819509fe026c84080cc89ff19c401a800521721b2404283af0eba1354096819521721b24168808300fe01c404384bd09f6002c2d081790b6624cc0f0832b17fa41ec259845709fe301c3ca44d5825a13ec26a85a1012604542d944d5a1721b24042818f025a020c25e800b12360fee2d081b506aa06e2168c22504560caa042c12d09aa42d2002c085000a04b427d803509a219c42da85b900ee06545a481a7014102160028035025a134433880850be237b46b489631981021609684fb006a13443388085031e17c40aac5b9022a024c15b4085828e42e43648035025a134433882d1216a0cb40af93051bda35a472a81550f224622002c12d09f619c404283af0eba17cc1fd8195000a01440d385b301d210d40444005825a00d403a84fb0ce202141d7875d0be619241fd800484771b3c52b4005825a065485c84bd0d921b048b884fb001613442d081790b6610d443381bb0e8e0f341be832b04763bb48188be1000a26b44068dea935b359466e84911ab900160028cf3194634ec94a8d86800b0014406c15102423c6c40640059aa635846ab8c931a5e357419e80d90009219e21a84c100a6259c1ff43fb87f601de21a80768c9304b48b8908105c913fe22b819522e2134484085a102f213fc066879502421e343c787990f5e1924406c1c10fd303640698c888c9337946c386491bc11e566b28c9319ba0e5c6ae45f3825a19c403a80850be617c401a84d11bd6359c4b18cbe8be719c41d7875d0fd20fee2d085b2810b42e4364812d09f6067404286150be602041fd893c8c2b008c89645f38982022405c83fe810b04b40cb819d012a42e4364832d05a213ec04287950b6511d683d8e4c859b294c52488a714990b1e05081a7032901d633880750756219c8ae82c680eb01d43388ba080eb04b433880750d92191c19592611019027e521829880eb11d4096867100161404930832b05ea0bec2f9808329e2051410782f90b9a027c17290ad006a01d416685ee80eb0f447208d691b4a01d472244758ce2027c16383af0eba17bc096800b0a02498419582f905ea17349898475085917ce096800b0ce217342fc42cd982a4c4a120c051014334146f68d6901a62daa04fc12d0ce2090421f809f0d922fd204fc671048210fc9968671025a002c280926106560c941d782cd048210fc01a84d10be6020c111822d0142027c33782b50eba05e415bcd051bda35a438e8dce813f1af436183af025a002c48d809f056e19322f9d0e7048304b45ff407781da300201acc030ce200d48ae812d00ee1b2401a86710c8e439c60141db8c2a1894240407780ee076c096800b0482140223ac12d137226b40bc81948483134409682411f0242b41ce83ab0ce200d4930832b05ea11d4601843f001653c460a92f08bbb16842db4593858a27fa23ac67120663fcc1e88a4314e2399c6b886cf043652cc5fb42b785f604b42f98593032a007c124809b08ea0aec0788b26814304b417c80a1032a17e404994a48143026c05085dd056d29c614c8ae113b2295c2cb8a268b27164c4a142cda4c20b3419545f3909e164e03885930be5076e01a812d001619c40ed850106560b340bc8a7103290b362f7866d059926b617d89ad128529c60968671006a300c0ed832b0016140403b83ab087e26e42fc807f260d26e642789ad80e217e2462c84f2251180646d82c51189164e33693fc80ef19c401a812d00ee0c9211dc6bb128a08ec49942cd8d7a10e49fe895b07b241cc2f44241806a19c4120822f059a0ebc3ae859320aa4acc2d589ac8b2704b4338803514e20902166c601215d090601a812d0ce20b341d783ab184a0904364859284830b341d58671075e) (ReplayFast.packedGroup 6 0x36c18881e303922d841048ac90f61246e5708aa9150e3b1c566433f800a2e640b2855720ee0eac2d58757033219c403e808305d217c40b48437169214fc3a98ebb0d7a1b84538832703b2078c77689650f062b0c5138aa9150e0cfc566478392362b3c5588aa30f062a025ccc3ab03392e4619e80a4931b351c6c9804b20690ba633782e91319096e025825a96c34e4c90a4083810e020a5a4c07300de155a594c2f906552be63378747289d01f6040807d0aad2b265f084d50edd29de01e80371991020e041855694e3059c9b492b293f345a4879855693cf05844744205a0ee31ec9d38415006208124efc1cf122112fe116807484ef12fc9a19173268d09a613482770c5126e6a1f8144935b326c6bf8d7d19c6279c6bc40119c2232b47038e0d0022380a4c6c6112909258e1e381ba8be350fc47441538be2054a440c43108351c2e8ad847e8ceb45ec337939329350b3657c8a070cea220c4408f3f10b61d94166870907962a645708ac3159a08e45c847098e121a6438547ef9bfe38346568e1119f2381c22e87ee924308d491348c5918a276248dc62d0da246a4a7f40fb81f627e2462c9c1038a27123cac361118a1e5451345938b262762462ca991183126c543427b9b4e39841a08e2484d709ec135484f8c2e4fea40bc9f1058a272a1b2d393079a0d923becac915622a4c3d58abc856f45ec0b0805311d21bec75d836305fe18743649021056d09d60ca8275032d1dc6317863313bd118e0a88770879727bc50089f7079627e2120c04f009a012467f40119b26118c00840db8482036a12dc04f0ef9054e0a98d2b029a34f2007ce7d1ca6333471c825b001d00462888010901b052c0ab8daa8483037c12040db8482038c06d8ca6808301046f18ca31bd21fbc67947f79cb2085c70f47e98d66246a3cac7951cca36c419e8e308f2b1e546d483391b391e5619d83411c4d1ade19d920489c31adc27047918c3229da1b2c6fb06c91d0604893e68d9b0f340dd46858df61932010c0e10096052c01092bc8c9b03940498c488c2b039404980cd0c924202271c0e103821ec43d9876f110a138a26ac04b09a913fe06f84fe8b07160c27f45f182a223122c1c0e312411356027804d1b350f9624c8f09084641ec70143db9b3e117c6d0438d8346373a1aac245047a079a183c08d24d50b1e07085f0856f106c1f2415382a605440a48d88843b059c08ac22106f901d60288b608033006405f4035868248fa002c005075604b4338819d017a02dc03a8035014310ec2594075816602f41d5812d217213ec26084c318420ffc0398c0c806b04b400283ab032e067487e8671006a15542a985f303ca021408a87c10d7a01d40d385b680eb065c3ae85ab034a1d4a01ac005075604b40ce80b7017a00d42688075056e087413880a0856f04b400283ab006a134408a80a080eb154c2aa8005075604b40ce80b7017a01d487e803500161344338875d056e022401295030d9242d495983cd0d090ade08a84ff09a90876005832d064a1b240b381558a0217349768088822f3ac42118ea4822b08941158324800b01d401a812d00161344338800502aa021c08a819d032a0ebc08b809b033e087415b81a729e216bc1638c151ace0544090878d0f32258c6508cbd196e14445b242c7806a37b215bc67100ea05540968115033a0ebc08b8195013608740028087006a397c12094f1025a06540cf800b09a216ac15b4241848203640708cb88483328c06e8de2843b01c4005812d12360b9416886c30d920bec4a1895b0a020f6c32682aa822f04b408a819502aa001401a84d1022e090410e85af0c2908760868083025a0872120c12d022a065408b81a3033a0ebc0aa808300fe021c33894f10b6e23a45fe875d05ea1bec42786cc843b0b4417a8c0a822f04b408a8005006a134408b85af0c2a055408a8117025a065403f8071010e19c416886c905f612cc0bc8942823f1fa467980d11945045e096811500ea00d41208117135a35a208bc9b9022e087408f4241822a0554043800500ea00d4096800b09a253c42d58241045613fc15bc8170f29090600285ab025a045403a80350ce209045948a71071a0a2c172424180ea00d4268824109fe205a120c12d022a06741d78671000a1d742d5886705c9087606e80d7190d047e65380d119e9045e06c80e101a6322a08ac155010601fc0388087025a002c15b8093058e045c08f81150a02130c25e893318560784195411f822e04b40aa82b7058e0b448948241031e001403a803509a219c410e8dd71ad203dc08f87911bda39540a89188843b04b41688241031e115c1d7807f010e002c48d84d129e216ac3ae821d060e03cc26185011ace115c08f87970fee1d045b580e1118237342c18e50843b002c041835505a20cac10e8bfb028a03cc4068d5f1a76355c6a98d5901c20c32406c11f0f2e1e3c3fb87af03861d066f38dc91bd2160e2ad8582822f04b40aa82b7058e44a40498241031e01c4005811703c20cac11081d7048a48aa324c75d0e861d040db41179266140408b8b98856f0554120818f101a04b401a84d10ce20adc1d78083001604b448d94f10c91213e10e832a902f2dac6f5480d82aa021c005807f00e204b4168884f0d924c1c280424180fe01c40968085109e24f20aac12d02aa06741d78195000a)) (q (ReplayFast.packedGroup 6 0xaf2384cfd716c91bf667382911b090f6e1ed8ca08d9b201c20746778f5a1ebc3cc8fc1228604ca33ac0fd244119be0708898862f194c18b458382a2160a205c3ab081519363888838867f168419f4549884a1522286c1590a190f1e319899e813b02741e34135829204d2324c229170d056e21a815a8c6f084497c462d80a2260230ac6370e45000e0a780028be33fd452f45dd8d92250a2c1c0d9109513fe37e897889ab353c12c8c98895b4224955853c89071b3c25b447b9c8a369419d8e40814b37b467d80d501490fee04889e0878f0ab47814397963a0e5c2c6858b16090e5e587858f16810d76894819885af06e41ae81b485ab0b5c16a808886c703840698d1686ab466c33b430f8c5a18cc4e940a1a5020f7a007c00f0b4202840b28273025a028215cc43b0905043e15c8e9481430d8c0b0800f0b420d5497f80a1061e11dc263874f0fd2002c087437d924628f4506436386c6059c00785a125020df4002808286c70c3c1b180a1017a0014041826a86c702840c7800f0b4245bca2580a0861f003c2d080a106c60c3c33883c686c7003c2d080a1061e19c42a98362861f03b42db40a18142003c2d0928113ce0652050c00f0b4245bc3389087014217bc22b830f110240a40ca81a50ce234a48538cd7072e3a92187c00f0b4245bc050819502f2421c2db84ad019a22049408005010609cca6b820b028e0c3a1e3c273282216da1b1c4b30b6d028600785a1000a19c403e80a10b6d0c3e08f86710bde02940e087ad1a52335c7528eb90f020c3a1aac00f0bb90cfe1e394a30ea21af4874410f8e2e0584087430f89224a62104c2091c6d081e2448b8e821f043c8cb411f840e047a167c44500890b360a8814b1a6d0ae62488d14856f12448ac425b887611fa129c0d301b23232120c2911c79082619e8db8806b39146d28e23006a35a2052cded19f608246ca80a51bbd08266fa8d95067a377a103c0df08f50816325828483f713fc2c141d5873e294a084c2cf15562a242bd8ac4820f396c6b484df1c9501067d2817080231fa4385400f83aa16ac007818b13f21d0c32681b5020a0cfa007c6710b5600143ab807d03aa05940418b49011210dc21f907704120bac2d787170a7e0044083818d003a05f40058205298a26e48cb819f06624e4c37d81fb05ea193c267810900620c9c103836d08fe1dc4020891b001e1c2442c91c6840b07540b28005002219c42d5875700fa05f40bc818d01062d240448437087e41dc20f91fd04120bac2d78af9287e29c410281a5019a1d4c8d883550ce9081653b80db04b6219c1058be1008220347d0404188fe19c470682b700810046104800500fa19c404182eb169207540b28089086e10fc2d78a770b561d5c83b841f23fa066418a8123061e0cfc00894c51372465c9c986fb06c6033401489108023036c338864906ca0044a12820b101a13545f08fa083ab0824002807d0ce2020c1758b490b5e16ac1028161011241dc21b82410356094c3429129245629c43c8866f03aa0ae2129c2050482067c0ca4241800a020c5a4807d040a058404484370b5e16ac104824104a623a42f889df1f5e36ca129c161037244340058bb507f509060028083169201f41028161011210dc21f9077083e47fc104867105d61d5c2d785ab0a7e036c53b847f04a60db4538910d06a64e4c0dc82410fde05ec0be819d135a0e7418981511f421fdc16682b7859e40ca129c00501062d2403e820502c2022421b85ab032a05e447485f103420adc1ac8906840b0824002807d0ce2020c17587570b5e16ac29f8615040a026c0668af9034a05ec0be943f284a45ec53886bd04a60f960c7832884a7075415c918314761e52102c671000a081404190e6840b1854104800500fa19c404182eb0eae16bc2d5853f02f605f40dd88670d9a0ecc53882050416054c1f284ff03821ebc3c7867104a640cc2c98aeb0d9e263411b8703144622742be87d51436273443d89f284a7359c6d182531c7d28ee11b8783059e288a30ac7570b5619c40ca8615036927ee0a68b9093bf025405f410982120c440f386cb0062133a19fc1b5067e06e20eaceed03aa0caa483c9df065522fe309862108f909ae19489070649082610480bd04d51e0e4fd8aaa8e8f256c1944237846e2a92135c0050b56082413581650316155c83b89f90e8e1d5c29f891b117e1e0c0ec8a3b287e29c251dc5ab04121d0c32681650016062c1d583270d8e0fea4fcc1b9036e1a141efc10529890cfe0b0919684d7001419f826b079a29c2135c0050ce2020c8738209000a0cfc3a3875707561c5c29f89f918f64a3c1ef826a93f3246c4fc81d90649263637386e90dca28ea1f2cbe102a6351c2c18e0707ca00e44c6433f800a1d5c2d5808304120eac338853f22f60cfc53893931d763ce43e081d9123627e63c188bf8dce1b94559433f8b5608241d5833f0c9a1af4194433f800a16ac33882090756065c04a808302ee06ec0b089b90aae19bc21b8f39056e277c3e042b7856e06ea174c161037509ae19483250d8e09aa104c3ab000a16bc104847f086e155c0b2819c841319c41d580050b562e640cc820914e222fc9c989f8841319c41d585ab000a01f40418b9902ca47f42d7833f0e86155c83b819905d217c421f8011086e107c4068209210227e2104c27f14ee) (ReplayFast.packedGroup 6 0x17bc309868f0d261d6414385ab24e219c44bd834d001200f46068b7f072213442a6846308ba095c41187ff0ede0fc40ab83d51845118e31086c50ae610765d08c6c87231884362857300120f9c45f8108869b007407ccbdf18f200246358427007a1714347843f182249c42b18c27044630140268b0a803b188436286bf11aa2564250801d01f216b42558b9a84af117425240f9803a1afc46a8ba8803b25642508759050e1884362801d0b5a15cc63a92df174100765ef8c7102b2002425083e70c36184c2e285c7117e31ac2d980f91f8a10cc348801d04ae14b45d94257803600242e285c7083a14149508bc703162dbc22f8677038100760048b9d09ba007423140f98b662f7c6388159001210a44ac80f907222fa41988c790036171491c8c11069a309c18a83190efe30ec5f88c0504ae0d221c8c01b17661ccc950801d178d03e60048c6307aa31ac1f388bf18e210a44ac84a10ce2186c3098b9d09ba0e44348853308c618b407c8b8114622dba231cb9d17be2f1c13a871d17010e466388009173a1374631804f18d62f7c0ac8429007a171491c8c110a66118c31680f90b922e0479183911652128a231cb9d17be006c0cb8bc70722118c10b8bf08a6731c400484dd08522ecc39980f52281128625090d112b212842d6879f12fe00241f385330bca048c49645338b8a17bc0048c7309b214ca250c79f0b8a17bc35f88d500120f9c45f923b0942101c5f28c7318de006c26c845d15ee2bbc5788af312aa2bd436786e50ca21754435886f10ba22748b18bc127c11286004879f0b8a17bc5f28c7318de319c25084d902b211741ea85052401128600483e7247622fc35f88d50b8a2f946398c6f18ce006c26c845d07aa2bc457683f108121ff441084a08a67320431086c50ae631cc35f88d50d7214cc633850b15da2c842bf8b2492ff17142f7879f131e2e7c5f2801b16d525662dc897f291612ac35f88d5181d1e7e2e286c78bde31e21f5c05300ae1e1c3cf83eb12b1188e077843b12ad172636383290c46184c14285c91795100e26c8402931f263c0044c13a2060672607c10918f930360048421084e31825e7c6210d8a2e6e2b98108931f136426f8b9a8b931724895497b80362f640718bce92b300244ac897b07de263a5f4c59f07bd0e462e483ab07212ea600483e70c42184c23e8ba897a313647f44ba992fe04225d2c229064d0a0e18982829653085c1098be894cb29945e8814d174929960a58157175107360e68a988a5f14bc1ef49e993d22992127cf9b1652093a5edc93309f929de53b8bda8fd31a5433285f488e71fa4239439b849a0e6a13ec27d05310cee23b92aa84f70cec13d8dad067a38b2605c61920050cee13d833b06723662507c5e1141d09f637186ef144d09b6136827d0c51301e2c98ada97ff2a3453d8aad15423da455540038096000a087c10f0912123468744a1894210ac5ff4c0380fe0332600ca491532071450c4bff884e3a2a5fec143036e050c27dc3c9289511ce23984fa945f28bca2f44558de21152199c6c9096a102437888351e7e0cca5fbc2350e264f225facfad1eb22a521ddc3bb15c92f86387866104663daa5ddcaeb1581263625d898c976b12ec25c8a9e967f2a4424d8a7e961b0b144f94b03961a16342c58b02961b2c342c78b3e97432e842c6858b151d2e86a6d8a90883300c420c4a3f8dda28fa4afc65512bd0eee50083bb14512e6636794ae972318f479a4b8f8956190c24042d985b219a44954b418ade3b847bf4a3f8dde28fa356ca9f0d5a2ada51cca39164205ac5a04b87943e2a840b58ac293eb0b144fa40fb81f627fa517c76711722752396cb0f02d628ba320c6410eb61cb25b6c541296900ce30e862707924d6c1e4934900650a365a3828d16492d8617a832a96bb06ec47481b8964704441f14b1d94f605ac50b4b098d9e1c0a582c15f232128fe3718a3e95b31bb43788ad888a33af422890ec95930edc50f4a35a032294a4f4cb37068a28d23c1c78315c1270e4f4834513851cfe39f8b1a94c73d0c3934a338dc6516a3a6ca33164516c636b86d514c50ccea07833286d7068c1b54305a6ca19ca0c0c18107861d342d8830488a7111c79b8f9888a304bc880403388a611442d8803291ab1ae446a4ab3a02a3efc3924247848e530a44cc8990d2527ee33482d91c39150e3f988ad0a85035606a89fa9563185c30e868c94ef085410d8e2294e3094c0688cfa91ab1acc36386c511a926064c08aaa94bf185c30e8690948b39d4a168e5a947b0bd41944a3b8c32187c348426981d609a404c47db842e1f6a506c933216600ca4fcc6bb09f1278600591b6935b078419347518c7a1d424cfca4516b91c1637190c30e092636329948f0add26064e6839f14951d06069874092f303b404c494382f60662491c447108a530248dc6170c3a1a4a42cc85915b5241e14c8a4f143e0d1456148998cca221e41c91e490f70024233845d16d921664438aa686c30f241b0484b81da2f222eec643089e17722b5c63d046a15aa41cc43f08761a5212dc43704b52036004842118cd1fde52a81c514491fbe3808f148f97117c3e547d585b60b74044479585be0b84044477195d20fbc584475394aa0ee44fe47518c6a274a391c63d11f109d613a93ac85530a7415486288e173b6486e42bd8846))) (q (q (ReplayFast.packedGroup 6 0x3f04682808d259202a422b82510086192472f44759cb6056406c81c10f5e209c725878f0f5a1e64887808f258635a422b852f1b4a03f495092650a0a11d2297cbe902b207043d68781183606bc72281ad1a0a499c711852f06b213c48df8e5e904f10a426c92828f87141428888a11c99151e07080d31caa261c682451d8856108c2138e571c9a392c28e907a885b034c202c1ad1a09072e0698d05056a48aa085c457045a08bc72082291c2e088c711810b1c96119c66081cb0f762df20e5d12904a2072c98f410b845a115c0438547080a134408584f51cae08b41178e4102ae08a470b803b0446388c026820f0f86330406c8fa3085a39323e1d12904a24412085c457045a08bc72081570452385c1118e23039635a42a39323263e1e3c12887af2252042c6604547844608b4711804d045e39041148e17041e021c3df87930f8621040ab803b080a10b42688e4d264635a427a88271cae018c2a3850f0a1636940d68e5c904f13d47d18e568caf348c6868d1b084e2e2a182c82719d907be32b830503dd234645b88b510c6216c3398f9d0e051a4e334895d0faa1a4a45fc581208d22be26d85468a07140c2ba489181fa0d04098487f8092036401b8fa090f70a4c8284603887e0224117860290e7340419e8cee90d716742da486981ea137c08e4583891a160a3e8c70d1721098631e84d70fa2098232dc053204515e632d85bf088e1c4c31e823512422fdc43b88a30aba15e242ec1b9036a050c1e8482f81a6038424a472f94fa2174417872e90bb163c53c472f950a217453e8a870a821cba42eca7b1f720014542472f8e5e2a02425c6cf0dc651523c4c6e311ba4832297c35f0a5d1c7617c871c8db71e2486e44d78c7a1c9213bd50b158109ae26b8fb9000a2b6c37186db0a9a2ad48528f810b56154c29f827715962b0436883af025a4ef476a893d02d201fc19a826b112a428226bcf810eae3ee40028ade84ef1b6c26b827690471bb4805858b09763cea406c65510e51ac635886c109f91d163a289f2829f053c07a888f09b645123f7ca4f073e27423eed06d14b51e869478e6c8f3f002c99e4787846e2b521a1d38d1ffa0d0c193474d8e9a29823bfcac9149d18c63188a0115ae2a6c52c823925ae42323a5cb87149d1d164f689eb02d627fa399c5bf1da11c760f183268d9b0ee44fb46cb8b1223fa362c6c5148d1b1e7a4945b13f91b1658e8a868d7f026c97546b98812095a136c6d70daa2cba004c00904d91ace0048b0484d30024134468f80122fba33fc00912f1194600489e08553002415446418012212a316c009232118a60048bc8898b0024262462180122dd230dc00916e518560048b768133002404c42678012099a18dc00906350d2e004834a8147002405144f1801213c2309c00924a90aae00482aa82270024089431d80120c722f8c0090cfd17be00491fa8bcb002445745d5801223921b4c00906d1147e004851e8b93002431445c780121b2a2e2c6e512bd15ce2c68fa91dc243c22b1c58d145d15462c685511f5114ce51c8a68839b073450c452d9556517c54d439b80160bdc1cd452787aa103a251c6cf0dae2ce2250c8d10e55118e5ad8409168d117e2238526883b2b8451481c514b1100e610933887d727d44e7401d884e00721c8c58b131903e62d780f886cf029c53840d181a20d9a1a6c1430fdd0a1e36c861484af162443f418588662242092c21b1fcd03e621d85f081bb0eac4be40618e8a2be202fc63d0fb9007622f80dd25523f44252401b8d9a1d8a004c01b00c200242d4805700a21b1435c88fd0f0e014c5db8b8318ce25a4640400981f21e1c02b805500a600241f3801d030a2d9c406805f001200f46398bb70806319a07cc78718f1018600d800907ce22fc00e80f900a2015c00483e7117e1e1c6378b8308ba23b44a9401d8d7e23541f5401b8b8a1acc00e8fff0c8217bc03085ad0b5e1e7c0048be518e61364868800918e610a400d8c8118ce142c5bc4061803a3ffc3598641024a16ac12b85c50bde00241f388bf18de17142e38061001211742e285ef1902319c2448a7884af171435986410d8d049600483e7117e00742e286b30c8217bc35f88d50f3e31cc63784d908ba29ea00ec257003a04942d78c8284af007409285af17ce049483c85c50bde00742d7868f21a22dfc77982290c3624ac43482570d7216a43a582870c421b142b98bcf0a9a2e8400d800918ca2fcc61484211781095e00e81250b5e31f2092c01d0b8a171c030839117ca0e441a6800907ce22fc00e86210d8a171c359801b08c616dc2b984a109a21534a818555024a19c43ac828704ae117420e425780120f9c91d8c6f04ae0022092c4d10036002430d84a310f611749078c6d18c22f0c0ee8bb1024a26e43ae44a380120f9c91d8c6f0012319c64083d524f650341f844a180120f9c45f834d179e118e1c8861b0c2600742d5868d2915095e12b88230ffe45f46334391869a00241f388bf003a00f430d86210d8a184c2e2868f0bde10fc349897b0ce21d6493885630b560a1c10782230ae60e445ec8be3179a109c22e8257009a208c3fc876f14ca1e845eb83d509124b1c2c58ae887231884362801d0c3617142f786130d1e1a4c2d58573069a00241f388bf0b8e0e447db854d02110e4600e843f0ac6088c107861b0b8a) (ReplayFast.packedGroup 6 0x1e4c3df80390296015c68980551a0201bc0389203042242544428f9f191a346c21092ef1a1905d60298cef029604d468380571a260154680802500e60c640968cfd02ea0634646825d212a0d243de84210ef2343414480ae831b05d402a8d01026a341c18c8cfd042200ec096805319de052c02b8d13004a480c5d18d1b02b63434210927682eb04d4683831919fa015c68980551a02014c677806f00da01c40398b8504a6037c163818b002633c407e81750032094488287b90f3219d493285111a3e16a4693417580da01c405e847108f20b8c15494ac826b01540298cef10e605d40c6813519c906360ba805500a621cc680821519de05340c6818b19f633c44bb8674831b323401b80571a2600940968367031a108469492691a19063602a805310e6340410a8cef029a480c92d417580a633bc02b8d130a22349c2878d1f0b5205d4686805319de015c689850f1a3e141402a8d01042a480c68d8b4909a2195c67d87fd0b4905d60298cef00ae344c2888d270a1e347c2d4805319de015c689850f1a3e141402a8d01042a480c68d84231692134427a8ce519f603d4163905c826b43fc09a41739d36031a0b8c7a30ce905be7e08b7c829f03d4990411582b2464a085c33d0296446a01ac433141e178420c4013802600d472b81591bd900d600980351b4a306c6f6815702a239046b4810b002637b40ab8e41006a36940a88d69020a238c0a38c1b028a0d2c27792b11cbd042e29280418a360c72009c0351b4a010472b81611bda004c6e781a31cba067c68280d323261eb43d787810f1e06840be8e45021623a4940811502572e845638589157504560639299018a0a5c660800d1c46062c1a98d6924863902085c0351b4a004c6e781a11c8a37b40bd80411cae068c72e819f1a0a464c3d688530f02034c2828fed0286393424880c706061652009cded0082395c08585a91cba004c3a08d051cb6156c0b480351b4a0454282854d02ea050c2c88afb10aa1cb43d381728027396c0208e57021616a472e855b02d200d46d28053002606ac08a854d0a4a05d40a1839b0e95045601a8da50082395c08585a91cba396c2ad816100a604ac0a2802d004e25949758f91022904ae0208e57021616a49408e5b0082395c08585a91cba156c0b480351b4a0584139927f022b2e8456340139cb6010472b810b0b5239742ad81691bda00d46d28d05037202448c984910f5a39343d287c50a46220448081710ba60cc41ad834f0026388c53b81f4821737b40208e57006a369472a85b701c243d429087ad0f02042c0d781ad1c8a34145d3924f251e0a2c14b80311c46283c72f410b9bda395487a87ad0f0203842db80351b4a445c20240419bda00d46d2853f0b6a01046b485b902ba068c0d781ad1b9e391468284750de6330414b80ed1c46397c083c43d164d010629f8e5b006a369426d8ded0b6a10b492980f7071900d672d8ded0082041c2d480351cae392c2cf907b0a5e39346b4850f029d041e08a85b8806b00f40208ded0296012c72d85a91cae136421480351a0a034c95181c116f23e846b487af0f62143c1078827107a39346608fe900ae10bc076818b1e22373c720836f240900d602085a91cae37b40978c1b034e03a46e78475024e3304282850f012648ac72681b123ba10bc3368f05020e065c01a8009055a18a2083ce45051603f40a5812f0322390c9b78381077a292c23d83410256249c71140419bda052c0258e5b1cba16d42db8041020e3414074810b1c9600f40b78d6902ca062c0c689871982083c06c890908ce3e843d784211f82397c72690db1282010a0b7c14b172a21a2085c7c3021613d40b78d6903961e32085c7c30216070c3848d6883971e645b2410b820e34140a58e5b02ca062c4c38cc101b224248fa8e4d0a2219dc0858e5e82df134427a91511ad1041e0a58e5b01a6464c3d687af0f023f040838cc1011a4b2494c927908ae12447258e4d20f6153495541078296464c3d6879901a6062c6b492a3111e134408385110676393208acded0296396c72a85b721ea1ebc7e0878f022a373c0d38d05259633040c5811b1ad104566f68e5b1caa16dc2c380e102d248140e5855f0aba045407092a1240a1bd428280fd029643d43d787fd0f5a1e943c0853f1832305c95f80910de6445c726851302de198c11c843120f6105441b883305de392c1e988791116117421385cb07e5045668283310b6e04bc0d88e4508f60d040b381151c45072e6f6814b0082395487a87ad0f4a373c07092050f6616dc025812f07f64524682851d1f3e083c19881b1256611ea020cdcf01fa37b472d85a91cba156c0e58cc11212023c02041cb8b5204bc60d81cb036e06d491582af056a0da20e5cded1b9e396c2d48e5d04de03b40a581cb017e00ac045928f0f5239320e5ce5b1bda373c21d85a91cba26742ad826f01da052c09781cb08c207040ee92050f5a39343d287d320f6106c281817302ca1554083908716020d141cb446184a2373c6f680d30a8e34140b28167245635a40cb8e41036e0ac413c8e2308c2385a0e5c5a91b9e37b409781b70b523974322877b110239340ee851101a6072c53e8d05021652da137c50504de19d2297c52f198211dc0c58dcf20f63934212850f024e1344a1e452f82b2029c06c84750382373c3d781a7031a)) (q (ReplayFast.packedGroup 6 0x15600f85a90b5a161c01289470032011c49f86e30d9e015449d86530c5e23447cb4055808e007c255891712263da42c089292346247a012c01f004a16b41a3402582d2011c00f805700a6009402a85350eb6249449d8341125201861c88447122d015600f80250b69006600c858702d2011c00f849900ae05f40bd859f122e24a448189250cbe0c84223887d10920edc1dc881b11ce236c2498ebd022d00660bd890302fa05a48ab83b312520154023805100a600647078eb51b8e034c2c6814b03821eb43c08173057d0096036826b004a03e202ac047003e015c02985af0a6a2494376909e808f253c02a801f00a2014c2d6886700da0154038801f00a616b44a2805100c250fc023874880e3015400f805100a616b44b14055929e094ca3d805480df38bc19e8e6280ab251402880530b423e440da804782d2240c49b88db10c2239a012c06f00e616a4087401f803e011c497893b068e251c0368055004a01440388073000a247c20088bf122611fc3c88e33017a0bac15d8012808f245c023801f03ba015c028837d0b42014400c805703aa52b40bd8903129e0edc49288e713320c7449b41dd80a2015c2cf837c83ab39fc2458e7a808f007c023814d8b0e16da087ca6b0aad011e023894f122e007c0288057021d045e2048936821f16841be4047808e007c3044047803e014400c83b300aa014c0388073122e3dfc45b88b5116621bc42d81d5127e011c087848b1b8238ec19e88fb063a17d40fd89ae821f015c02a80530412222447d831d135d011e37188650cbe1c3c00f805100320ecc02b805500a601c403981dd021e17d4584831d0cca21b408b848b085631a471b8209042a23d445e8635008d045e02b805500a63a646e08e3b0a1e1162087c7650cbe1c3c028801900ae0154029811729a224c44d285bd202a18d475f839d008e3a646e08e3b091e0cf443a88f7052a2384a3883bf021d011e028801900ae0154023805301ae122c2438db91c6e082443a814d052a07da0eec01f00a2006403880730ba617d40ee910883f722240eec48b1d6107561d98f7f116a216c32f893f0dc60754367870483ab41644d4410f83aa233200fc01f03f624ec3ad8946803f07ec087801f03ba24fc2c38fad116e218c00282f3130a25d4833859f132d0bce338806d00aa014403883ad22be0bac18786110c324fdc15dc2bb0c0107ee48b801f03ba266449f810f003e07740fd85871f5a22cc769810f003e07742c38fad116e21942d5805700a6247c49284bd0a7213e449783e70c6a41a20fdc59b1251077608785a1129d007e48b801f126e043c49f858703ba251402b805500e201cc2fc85e70c22457c3ae41dd928a1d6c18e8665129e251c473827d10da1c3c32f87370d9e24bc49288b511661c142de885b066e1c0c284888a803f043c2d5858700ae015417981dd0eb61d6449b866510da17a4370894f124a251c49f892f0cbe1cdc2a08635116e247c432801f07ce41a20eec10f03ba167c49241dd927624fc08781dd0b0e00140fd42f380ae01440298dbb19d6122c6da41fb929e3d6445a8835218a247a0eec945126d043e087891700de01b4038875900e617dc179806f00da01c4087875900e617dc48b81fb091a07720fdc05100ae043c48b806f00da01c43ac80730bee07742448d10821f07ec1a48305122e015c0288363124a196c19f853f021e15f44c489830b1a1b3c37188bb13a90d8e1a48917129e1624223805100a60da2182c917137616341c6898509720d9c028805700a6163418284470a0a26dc40f89d506c64a84422438d922e26ec2c6844700a2014c19f899706d33d6425d88b31eca53dc2b74367932e2614037805700a201cc4db85570a8234721a4c92906830144029860a85e7015c0288ea11a4a122c75641dd80ae014474b84911a31008e87e8023004a01cc1d7812d03ba138489641fb80a2015c037806d00a601c4039875b0eae16cc135855714d6429417581fb129e245c1a0881f060a1414950814b00a2014c8ab81b528e607041d9817b0f5a3dfc48187991166488409b87ed05e604040e28a7321ca27921a0c58d28e624a219fc54d0cb50c7602b80550cca4c2a087c10f14810c0e1728ff300250b3e1778ecd201e0e2a163c0ed017d0ad682c836d11910abe005895b0b8d0ab611a839f0a860e2a154cc0705130b940094273800a292a137c17d0b3215dc2ba861d0d76470212ec00b0b8d094e0bd833e83db1fc445b860683bb4c641ff41cb909222dc44f418d83da1c920bac63b059d04d6188868f09e207c2020c105028a4c0c020401f8d5e27e200cc019191a007c68481351a0e014c6778cfb06ce052c0df87af062a1e3c08d8ce48033007c68481351a0e015c68980551a02014c677806f00da01c4039920303220c4c6728cfd19f6348c01c814904220eac00c84571076343403b8d1b058e2e8a00fc01f19f504762eb811c803f015c68980551a02014c677806f00da01c4039817519ca063412980df058e004c00f8cfd1032094403b81cb0031007e02b8d1300a633bc037801f00e209c45f680770397115c686883b1a4506360298cef02ea339408d878f0072052c1ce80551a02008c9018d29031a33f40e5876b0426304c00941cb80ae344c03780710842108c2128d0d1a36453c68f418d80a633bc0ba8ce50236) (q (ReplayFast.packedGroup 6 0x84461a806501ce03ac5e98b7b16d2061461b842b020e21fa0c2c08d00ca17042df866f187a068c2908bbf057a048683d8c32820f01a40758b6901ce2dec0468bd3019e30d40838b930b0630f40d191f9177d041e03b8b5f0b8216fc1ef850500160c2c2f78c33081e12148b0407780ca041c5fc81c902be0d3c6168185185e01dc1078213187e302403680e701d62f4c5bd8b69052e26d203bc1f1172600e40c28c2f0392041c5fc804d024230dc19880650b8616fc0fa87cd00ee089c1268c0900f630d4215825d0ed901ee21a80ef00f509360e48077044e0cc42e185bf020e2fe40fa87c50f5a07c45c98039030a30bc0268121186e01949808c35086a01ec5e980ed1d9e2da203bc3310b8616fc0838bf903ea1f1c3dd8185185e07240af8121186e16f45f5863704a209342158c35187e01cc1178c0900ee09645b440ad8f763f042de833b25562da422b80ac849b0cc42e185bf020e2fe40fa81c903e21f345c98039030a30bc0af804d00ca1db4067821185e630fa0f8c1c9020e2fe419885c30b7e16f418c8beb042244fa0c2c1c9020e2fe40f88b93030a08440fcc31917d507c60908c37085207241a78c2d020e2fe419880650b8616fc26e8111100620143e6879703f20a5c5bd819f05a907260e48a3c83bf170c2de81de8393307419885c30b7e041c5fc821503ea30fc3e287ad02ba06146178bd300ca0b4c0e48c09019e08b403641c388721e7409a82292571061619885c30b7e041c5fc81f50f8e1ff40908c370b8216f409ec429022b0fd426c8c38820f048461b8b5f0b8216fc2de835906be041c268848709e230bc21483f50ff61ff440387af187e002c2e384bd030a30cc207850b187a06b45e9811516f5041e0838c3e822317042de84dd07e9041e1af8b5f0ca20d7c1ac8b5f0d6a04441338107181204f41a98c1d17a6037c0e181f1185d04460838c0906a630740908c37066201942e085bf0a0a14a46198425081e4824407410782860d7c5af865106be0d645af86b50222041c1268267986610cc4464107820e30d412ec0e117a5041e0678139020d093609e8353183a2d7c0e18c2f0c361e720e1c121186e1094027833100ca17042df85bd007a494403587e71022201420783f50a820dd209ec353183a2d7c12e8219043604445f58c09039e186c1528c2f027a070c787413d824230dc03285c10a0a04f40398c3525c630e20e1c267049a0f8a090c1610242070c18d8bf906a6307412e851b255e30fa18dc1c302422d7c10a8211091e30745f587010a360c6a247c215183a4ac461f41c38662170c2df848f17f207d43e287ad17a6070c5bd80652325070e0e184a9833e065a247c1c3090f0d4c51e441389be30e21b9c0e101be30d4604821f843e0baa090c1c316be048427984ed069628f2090c121185d09765af821517f20d641af825c824313440e18b93066201942e185c10b7e16f451e835317f204843c687930f8a20040fa806907e90b568a38bbe83870b540e18bd285ab0b5460e816116be083c10d8215043230245fc8c3f17d60bac1ac835f026a10fc3478c35185e011c03a851b01d62dec0c28b690f9630ca0e1c2d5183a0cc403283730fca1ec40e142d582c201941a9814317f2168c1bc8319025a013403e8c2f0fa62fac95892ff007a084461a84e317a501962e185bf00ca2f4c0a8815702962e4c60e8bab08260cc41a98bf9227a0b52209cbd302962eac0a88b9302ae30740ac8c37028e2d7c02042d58b8616f418c81df17d5094e0028a7a840b194c32a8a9c81770b5411e864b040a0a0405d81e5008d080e33682031d7a0d9c16084130196094a23dc77721e90f865cb91651d7a0d9c1f092ac88eb136c8a844618c8a15542a985af061e1a420c0c17b0301116625587e9125510ee38884471019005e00b9236885b19c4172801308332c344e64415800a2b6a205c57d10e108fe11f9382880b4f6c41684e880e300ac01380b300e1034624880d08803163454c43ff85864c421fdca47032629421dfc16926990ef6030839087370de40f2879c87231c04328438d9436292c0e28aa886fb1cbc545405780160bdc02b829a86d311048f64261873e08d4130436782864f5a157c16105d5006600c82ae86c70064301435580321a4a1a4c0190c450d0600c8bda867f0064254433780322832190c0190fa90c7600c85dc861f00643ca42d580320b52182c01926c10bfe00c874685fb006448a42f380321a9a12ac01904a90bae00c890e807f006401f42bf80321dd215dc0191409037600c80dc852b0064205426b80321f7a129c01905fd093600c88c68487006417e4209803225ca0fdc01912e107de00c896e83bb00644b341738032259208bc01912c1043e00c895c81f300644ad40898032255a039c01912a101c600c824280db00647b140618032252a02bc0190499015600c893880a70064499405180323c42023c0190111008e18994d4803f194c1aa4019803e24942cf8018803f007c00c85ad008e245c2c780231eb222cc7b2891f0b3624a48088347128d0066029801900a206d2012c2c70329008e0238023004a007c48b84ab1226251c7b4950b12510096002893a803300640b48047003e00944a3805500ae247c19f892500da24a42bf89130956018449d406d80aa0d0202bc055004a251c00c857d0691) (ReplayFast.packedGroup 6 0xee282850f0241001e01d8c370b7a1704003813c80772f4c0008bab00762e4c07a80070b8216f461c84df25ea018c1fa403b987e059401e803b009a30d40398c0900d230745e980011756012c032889680d3013461a85c10b7a001c01d83f302ca0afc0768c3908ce2da2026c5bd0b82001c01d83f308ba30e201dc06900c6109c2108c3518662f4c21f806500762dec074804d00d500ee0b28073181210fc0008bab00760aec5938c1d01aa2fe201dc5c30b7e03b45b4803b17f20a4436d81f2807703b45b48001175601942f0917f110200c428292b7141e0cc4145870b026d001e40187fb0ffa1f343c087af17a6001c20f806900c610a42138421186e30d461f8c33007630247e38b9300d603a40768b7b16d24374145829117f245fc0188a0e80d700045d585c30b7e059415d8b27183a1f8c5fc403b800e30fc2138c35085230dc402879700022eac032807302ca01ec5c9400797a61fec3cc8001175600ec61b80c31726059400380df01c20dcc03b8c09186a2fe45df834902163072003c0c3172600f440280011756012c032806b000e302410d821703f23072003c0011756012c0328805007a01ac107803b186e030c5c9816505d630d40038b7b00ea10fc61f4007807630dc0618b9302ca1ffc3bc87fb100e00f40718c33000e03ac28a8b6881c717042df848b0819030e402879700022eac032807b90d230e203ccb5f0436084c10b8c1d17f230fc5f581cf00164ac44d0830900a6171a01dcbd3100a1e5c0008bab00762e4c07a84dd264101de06c804983162da201dc03d0ff62f4c01d8bbf17a61ff43d780011756062c4848b6880771e640008bab009601942e185c10cea03f428685050a1e04c43af8c3d18660cc40488b7b036230b44488bf90a5630fa003c80500022eac025806508621f4c107806b01ae038c5bd8c09097e30fa000c07700f22efc0008b9307be012428280071865000603c8bbf033e2dec0008c2f007630dc2148bd300ca04443fe87af232501e60008c2f007630dc2148bd300f22e4c26e811122d649b203cc001185e00ec61b842900ee17042df85bd07be14140248c330a4e20243fe811480932f4c03c80df01c230240248c3480f301dc1ef85290a622f4c0328b5f0b8616f4005868f0bde2fac1858c1d04321ed40e3403b82c201dc03c83df172605140798001185e00ec03285bd0826047203cc001185e16fc28285210a4630f461984210a4e1fe442b8007177e01e42c8855b187101e66198489186a005e2d78c42800f000461784210b7e149c3fc8bd300ca067c96d8b7a8003005c6048001186a038c0328007033e06840d18bd316f630b461e82931fb64c52003c0171812000461a80e300ca2efc0038c3d035a06bc5e98b7b185a3f6c4c5404f8a0a41ea003c001000e161c2d94007802e30240008c3501c601dc5af816117a601e45df8007172604141ef92072606146c020868f186630745f5804f08462f0203cc001186a005c60480770b82068c08681a113ce067c61e9207185a14145bd8c3305264b1c2428078800f00e45e9843702c2005c6048001186a038c032807b000e02440478b7b16d217cc1078fa108461ce4619407b81ee2f4c01c8001186a01dc03285c30b8243d43d6875f009e00ee4808c3280032f4c00b8c0901be000461b816100ee01945af85c30b7a00ec5c9810507be4c0c28d8041183a1a3c10d81c10f6a2faa01dc03b1866013c00b8c0901be000461b816100ee019401c81c10f5a201c3e280c309a216a461e807b028a23a40e4802f177e056c0478b6880f705842e085bf0a0a103c2088c3f00d2124403d8b7b17f2088c4c340c380ca07043d7878f0f5a201c0b080770b8216fc929926d01e62efc0a281a3033e141461e8b7b0922104201dc001186e148c450401b8b8216fc212801a800330fc5e98017181201dc5af80c300022fe40558c330076041c10d8217183a2fac0af800b13421854316403b96be16fc01c803b12622e4c5f585df0269041e02780df00ee01942e085bf1f3e1d8c3d98807081e14141ef8fc7172502ae1ec85db230a02aa000c2130001030e00b8c0917a6037c03b806516be01a42128c3307b2176c8c280ab17f2013403d40aba56e17840e993170b9101ee2e185bf03e60a3c1488c2d03562dea000c0df00ca170c2df800116f606ac616828f03e60136a0081c6800301342e185bf052207cc3e287c90ec61e1400080c2802f2f4c00b807b183a01dc09d83df172602ac61b82af13ce083c1128bbf020e2faa055c01700ee04ec1ef8b9300ca30e426d818508ae11dc5b480d90155061600b80ef18861a2c4cd407b845601ea09dc017187e04ec03940e7915e30e2024c15d00e630fa00bc017009214145e98c35186e10ac070807701ce2fa42d940e7986e2f4c0328b9324be30e2024cbd3186a038403b80650b8617041ef8b930072077c5bd804901ce03cc0868bbf01220612073c1df16f6012403b83df172600e45e98c35002e30dc21580e101ce30740328fe500ca2d7c3b78c3f043208545f5861b17f1077e00b86868393170c2e0814501e606163af8b3a802f30d403b80650b8617040b08437187e08b425f806d16f603ac0248b69006e02340c2814507be03cc5c9801709a2155a0c2c5c10a0a14842918c3d18660c1c24292c6820f0fb40ef40e782be))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac037401b800e36bc6fc814b002e07043d78fc10f5a1e642da92a124423744006818b1cea331493c86771cd613d422b942a800f00bc6fc8035002e001c00d8e770072070401b8d6d01425364020cba1153900de3d7878f0f5a1e0401b80071bf2494c936800d1ba203140cf8d08807300d40b080390aae37e40a8812d1ad900de00d80370b6d00ee2f98039887e39e201bc0371ce20584268803525fd005e07080171cdd00de00d853f0b6900d601a801b0b6d00d600d85b51bf2005c73a81610a0a050c01a81611bf2311c0ab81511cc601046b64035800e37e400d8e7703821eb43c088530b22156c6e881a1033e39a468480c7052639e40398e42800f006c73b8007006a00bc2918e6d092212a468440359bf2001c6b68151003639dc01a81a1033e39a468480d3091a12447378e6d20f610bc20d91931cd61eb43c085b513ce39d497a800d033a499c0768e2f03fa2ef201ac197000f001c017801b1cee1534050950b025500be00d85b4802f311c06f80d901a6390c6628d09002e48ac23884790555001e00d85b502ba006c73b8c4723fe39b424484911cde34240d5819f130e0664915800706f2010200dc59f1bf2311c0178e6d006a068c0d78dd11cd2006c0d68d09006e05446b683df06ae194427791fe806f1bcc14b8e2f06a6240200dcdf90b3e00d40d18dd1035e39a400d8e7102b207043d68781035a342404886f31316499c1458e431c5e08ac1a991df177100d60d6802f1cda37e473181570b3e34240d781a31cd23744379828b052e38bc01a8e78805f00bc0d18dd1006e35b46fc801b23f100de0d18dd102c2167c0d781ad1cd2342401b812d256239e201bc0911bf2398c0ab874120a221ec24582971c8639bc10f8e2e805f37e400d8e7102b200bc0ae81af034606b47348dd1038234243d686f30f020a4c95f8e431cde01cc73c402f9ce237e40ac801b1ada068c6e881c10f5e1e3c8878e748037034c0d68d08802f024c07280cd003644a432284d31cda005c00980931df6386c10b80e513360ae401b8e6a803744a411e828b002e03946238281003600bc73c40379ce237e406f815924dd00be00b80132252094421e82290be637e40a380df024a070473187af02ce058c0af878f1ada51340a78dae803710d4786899a802f1a2473c40079cd237e46e88f170516398c0ab8c47002e386c0178e2f000e06fc35b801b0f5a36bc00987810fb623bc12880431a12024c04e82b3035a19042db402f867209942dd88f2802f311c00b8e430036038406c80d31cde33146848271260a0a7c93185f080370a2c0ab81bf061a1eb47178781054623bc68440178516037c092830d04a23c3c7174015884a10a473683d91cd5001e06980df1a120a8c721400384524b94934400180022eac0018b9301ea001c61b804d07421e6c0008bab00062e4c3c78007186e11d461c40038006001e00b8048800730dc003800316d1001e00a804d0092001c617800117560cec0c58c3317a62efc212817100d1000e0018beb063200540018beb0036001c617800117562d7c2e185bf183a30fc93483dd07b20c440058c330b8e070c21280691342203c5fc87cd0fc5006e0038c2f16be0c6460e821b042a30fc6048bf924d200bc30d4003800e30bc02484350006085c10c8c09183a03bc19f4003987e00dc60e8bd3009a000c0248007185e00045d5804b00ca2d7c06c801b1e9630cc198833d01562fe201bc015009a000c0038c2f009210d40008bab009601940b182bb00e62f4c0678c090036070461980ad0f5d00560268007185e00045d5806509a200dc5b48bd301b200540e08c330cee0f6461f8457237900de268804d00022eac0c58bbf17a64a840318126802b109400a8068800701240038c2f00022eac01c803700b6017402c8b9316d2013c61b807709a200ec0014077800e30bc024803716d211dc8df8c3e809f03b421a816509ea24340234049800e30bc0008bab186a012461b843717a603840278039006e2e4c5b4816509ea062c5df806b80ee4a82027cc3517a603840038c2f00022eac03285c100d630f403c8b9301ea07043d688070f32081c027922080f330d45e9807916d2001c6178049186e10dc0008bab02ca13d461c807716e101ae03d81a700d501e661a8bd300d6001c617807b03162e4c0008bab01ea026c03290f50f5a1e649108079248101ee0358b7b00f62e4c0008bab01ea2f4c5bd8c35000e30bc03290f50f5a201c3cc92210a0a048421180e280f72f4c61a806503162da461c847b259501ae61a800117562efc07e807b16f60244035407b97a600045d58bbf186a03840038c2f00f6022c0478b692542481403cc505024230d45e98065066203840038c2f009230dc21b80011756012c5d1820f00f217cc604922b02ce0a9c151827a80f700045d580fd0096170c2e087610f5e2f4c0008bab186a038499240778a0a155a024c04917a501ae06b8007185e00045d5804b00ca170c2e0876100d61e6c2458133009f013c619406b8b8617044584049986a10ac0708049172601940358841009a039a035c0650f6e0702026c007185e000401d8baa809330d4070842b000e30bc0008bab009a03842158007185e00045d5806503821eb4403806918664aac22b907b0a0a4a8433b8049177d01a62e085bf0a1e103a026c4d116f2) (ReplayFast.packedGroup 6 0x229c441886f0311035e17c933903c60c9c110879e81ab035400285fc81ab1d6400282770eb2001406a8a8501862a5c367937729e22ad206ac759000a030c06b942914aa03541778a970dd21b3c386899315822b2c2de80df13ae038c392839d2161038e45588a9120a3f744fe84bb28462ad206fca97088e0e7c11a85790bb22b4c331883f079e27f206dc54d001d035e3ac802b000a289206ac6351595030e3ac8019082a2aa200cc02b2852073401594290eae1d6400c80c281a70f3c3a240c389a21e0c42c862f11fe1d2c2cc817300160be426280c327ba1b145378acc8187134442c800f0d5a1e0c31788ff0e961504759858101850066a14802b0eae13443c1875910b218bc36b8587039a00643a5857d0972162422394af0d5a22ac45488a32846205441588431dca1d149cd81690cba035406b89c509a2505c1d580d281af08e40b5890b1441035626887830dae289c52b89d91d9a0e749a680d388da1b12024c5c5046d00667d8942900561d5c2688783039a1d6442c801927ba1b145378a5080331344a14802b0eae1e0c0e683cf0e8a1d0c1d9858702e600a49a1875910b21c5c00c84b50092030e9ee86c4809318bc36b8581259e110c45588a9114601240be881510563b94a0a839d08d902061d5839b273a192c05e81dd047e0c12015c5a1287e193c30e86fb21020f343ac883f28523ec4015816901022b6c56085fd15a62a5c4fe8a550d9e16fc22380c3156a034c2c49377093247ac542908510921d4448240c382d21bec84085a1287e502c8bb80c3154e3e34542408180561d5c3ac94290101034e22384090b121fd48f5408182f20f347d886fb210220fc2d080d7010203040dd940b025e003c2d9849901a618bc0718ac315322adc4ff8a5704721932069c0d515c1020681286fb21021684a1f83cd107e02045708a9b158a1b9422386311512030c0dd940b025e037a061c6850d7e45b2040c5a1287e187437d90811f5e0f3441f833101a61414a05814322ee1a1435f80cd205216cc24080db010201fc2a2853f095a04241b28e0d1446030c7a58a870b260f6a069c6fb21020f342d0800f0b66126435f80e3037604bc06940d7800a035a071c6cf0c5e1684a1f864f079a19cc4418f3f10b64fbc9f081e906da2fea06fcab914022a6c80f82571589035e56b8abf152a2a9431788f111fd00ae1e68fb10b4250fc37d9081037206dc9e38685027e0664015819481ab2b1454d8ab90b12117a069cad515862a6455b89ff0de21ae2015c5d5025a0c542678bfb005600c46018910818b106455340c38c3e18441418284815b0eac17140ab85f226b2054d085017a213a050ca0313e2197c7a386e313fd0276193822f0f3d026e02382bb174901a6045809b18160bdc034409b85ee01ec0bd8399048e03ac0cc409383ce1e7a048c22f1749022e17b871b09560a6c0bd90570332186430f867e80f708ac4d8407981de475203bc37906f6011a01dc03b06ce3af41228249060225b2039c8a9116a420a038c3f90a0101be2c0857f154101ae56188dd157901a60bd839880cb190ca7c406393d2267a02ec45d1d61016e1488b6280b3075468540518dda12ec23788a30e5217ec2ff906a809f2754548404d8dfa361a025c0ed057d012638987d680870fac55a403d85f60c7201dc3c9040500e617a83e0806f0eac03840358af60a1a017c6b108e5008635d833280371c4422940178dc60ee4531945a802b4d241de400d887e0222003c0071b5e00346b681491bf2005c0e087af0f1e046a006c01509a200340038daf1bf2052c00b8e750036331401084f50b5239ac9498e6e804339d46fc80170b0e001c6d7814b1ce216e424c8021034e374495092c30a0a143c2338e6d20f639aa010c0071b5e37e40a58c45000234245b1808d03821eb43d787811f82031496480a90886198c23482330c1e207424984250a1e2de200dcdf9002e005426880071b5e052c73a801b1cde16e427a854d1cd6117401083d307aa1e82010c42707e21ff4946401b9bf2005c0038daf00424a8400d4021801a16a473880ed000e36bc282850f1cda41ec2178e6b007a10a400d8df9002e005426880071b5e052c02587eb1f4248143d8820f107a01442a5836f1cc500560038daf1bf2052c02580211ce200546e88017254248140e085050a1e1ebc3d887b31cda3f043fe883d1cea16e483d842f1cd610a426c8bd1119649441b78cc5041e398c0768050802b37e400b80211ce200340038daf029631140008e750b72069c68481c10f5a1ebc3d888070f021e647e0883d031633149648b63011a4a6422b846708d2116c33180a91cd608cc21a92ab07fa1dcc73683d3002a143c2a4926516f23d2c20786d3020203fc8604021804239ac21b8df9002e05940038daf005e01ac6e840219bf2005c0038daf004214149508dd1005f062c0174021801a16a47378e7508ba109c6fc8165000e36bc0a5802f1f96008410780351cda122c01d8d08805f00342d48e6f1cea37e400b8cc50332001c6d7814b03821ebc7e092cb034e342200dc18b1ba100366fc8017000e36bc73b814b03821eb43d787991f82006c28285111cda00bc90281311ba200340c58e750b6e331493c88a11cd500be2da801b0a0a39dc0038daf0a2200bc736403582ca47f2017c12d1cf20cc40038daf2562)) (q (ReplayFast.packedGroup 6 0x1b5c9d88fd315090886a14801928f6134442c421f96062d1458c421b8b3e01861e4806084330064a3d41b98b3606e210bc4ab0b7253ec04441b982fa06e20ddc6e30dda2ada064d1250205018617a834d02861c0429d806104420dec0dd853d0a6e03243e9421584860e4a0d7c1af027d084e1cf89d68423035400942078dfe178a101d3b1275907fe2c689d483fb0e7c2b541f987060e0446941f5a02a274a0dec17d0b3615dc30e8627022e4ebc0de81ff26920f247c982c1063209d20f9c3a3000d07c600c859d29cd05fe0bf933282ab04b42aa819d217202cc02940378c8a04b4005830f21224f4401b80530682067405b815506c607949e741efa59e1b745504053825a1304261840300a501462c5805083db4e944d3936c83d309440cdc6710335077e08080190df216843a7947b0b6a16dc0ef82e916b9077e35f92eb036e009c98140c581be00ac0518817000a18bc36580c483bb0064435419b81aa0aa2034c3a300d100ae06a802a816b115452940a3830a0a2201fc643025a42d401f86c3007a02d433d80a3033502a632a886510c6173c33993df03b2126416180a883ab035446c41d3887e059c02341cf8cfa1a0413441cd82e600a42bb91ef032a498c9c58a5e839300a4016840280c71b5c5594015802a018a0e3c0150e7d070e00a852c837f005423141b1802a2ffa0d7c0151fc106b600a83ba835700543c14109802a04220d1c0150795067e00a8a0883270054a75418d802a49720c4c0151655061600a903282e30054812416b802a2d5a0b2c0151685035600a80d482c70054567415f802a276a0aec0151511056e00a8a0082b300545834157802a2d620a8c0151635053e00a8a74829700545364149802a2d4a0a3c01515ad051600a8b5a827f005452c413d802a2c5a09dc015153504de00a8b4a826b00545724133802a2c7a098c01515b9049e00a8b10824b00544df4121802a2d3a08ec0151629046e00a8b36822b00545984111802a2aaa086c0151665042e00a8b24820f005457f404ba0b6484402589fa820b00545624103802a2b82080c0191f2103fe1bc80ab022d006e25d86630b12006c34d86a9094103f600c826e81ef00547ef40ef802a260202ac0150fba2b92006d4cf0b3e00540328643095611f4452800d00aa06047c8828d0a660a6451f80ef0e990196334892b05b612ac32185b900ca15541aa40558e6200544528643095611f4006866912560b6ca67858708964f540538791089e0b640c085b900ca4acc1aa855502ca058402a8087032e0e7407c829901ee1dfc7ea8043118a1c8c1c640f7853228fc1ce82c301ee03ec3a885b111921a5c32f8a5c81f7005420e40f7802a0cac0ec80f70e7e44cc45b87cf04be270a07bc32b03b207b446487cf04be274a043c1a71f99015616d92b30896189416e86690c86021c0c782fe801b1894334892b05b60b748f384ab05b2190c2dc8065001a0d5409c836103fe021c0bb805481eb005455c40f385ea01dc4d140efa11e161ca6740cb88122c3a030c3c90a7607fc030817901963b7a015c2e5005503b60b0862c81d319ac00c8f7c81cf271416289ec81cb059497f408785c60a8431081b280ff021c03f84b2802b00541a340df85ca2eec00940d78d46210c2b7401f8dda163c00f406b8b1a272a00ac0ed002a037c07380d71ef60bd41d686530e1e00148af83af277a292c4e68aa9154218ac5518a7b046a1b8c3ec85bd088a1dca00ac0e7075a037c06b875b01d203b49de801515862b3454384010ae100568af86190c220ebc3298f7b0e2a1b4c035935b0f3a0db43828587299600545d0406b8dc6457c31583af05ea03ec0728a4f00d64dd2072c0fb22be18ac9de83af01ca0ee41fd40e981d203b62cd872122bd03a606b83c90766039c1d680df01d2457c31580e5875e039407d40e98eb60eb417280df01ce194c06b8f7b14ae27645618c07046a18cc9de8acd150e16f4202857b119e3c746f340e78032037c0739473158e035c8bb8aad15c60ebc9de8ad103262a2a073c01915c6037c55d86e7000a4ef41be8aad16da2b42072c2f50dc6483445b88dd10c60f1c4e940df8eb62b2c2de93bd150a457c31586190c220ebc1d680df00322b7c56d86e301ae1c5407383c901ca4d6c55a80150b3e532a073ca55075a275c11a870f13fa1d4c3638661116e4e1c54b40e595960bd456d86e300720f24569935b11ba4d2432c81171581037e7bd80d781ae05ec1d240d780320a643ad80d714ae289c5668adb076e132c2de8653116e22cc3f680df01ca0eb44ec40e5896a226c53984410aca05a490b40df80320a6406b8a570eb62b6c51384cb116a2b342de82ef0e1e09f47ee86d901bd035e00c80d701ca3004268875b00321fdc9da93bd0d89039600c875b0fee037e002838c81af29440e28a20811f08bc959401d811e007206ac0190eb9030e11982391389010e0e68a8c8057010c0094019805650a43ac87570e2e006406180d50f06216450d8a4b0e1a1b3c31786e905de1684546865501be2a9441f866b0dee0ecc1e78745047206341ce898101ae3ed40b985e50e96111c07184ff176a538443b40e382f24e7a06fc5a11436292c1778919123a037c28294230e8a0ed49b181ef10c20cbc3f0836f06e2127c24e81032085037e32a8a1b14960bbc37486ad0a0e) (ReplayFast.packedGroup 6 0x134408f80271bb2047c0218cad19f201340468de91b0e0adc6f0404d84b2023420b8baf0099010e6a28c8f19b234fc69d825901a1009e5b58027059a35546b381c10f5e1eec882804304b23212021c1c10f5e1eec3d68781052244144da80c709aa124464a40279922352c6a68d2d00b6336a00dc1df003250a40b68009032a069413a86f7044e22040d0819d073a05e42d085b7093214fc35e826902020f341d980fd047a1c5c19583ab049e07648da8079023e006c2688555098e043c1f3937f0c92083c2e4862b004e08346f88d891bde1444108402782a602940e0877d07ae1ec43f283770da2174442f885110623b9445482cf146a068a00dc009285205b40ef819d075609d41e6839d0dc209a407e810901a606ac02186ad0e961b14061863b003500262d0801902da077c2db822104ea089c35e826902020f3407e823d0e2e48ac124802707ca0b5c0cb902d0011009e4ef80bf004e0b5a124c5b704260884a6b92b3098e0944983422b849a092402342119a7a202c6c441858d9e09b2095cddb277e3da47b3863d0c6a04ac06e89cf13b253c42b18aa282574efc53e94f11546158c543404182560102073d38f0141017e5438aa91f1a2b0a024c871115220ac16440338066292c55689cd0b2e286a019c049043600cc55080ef14962ab44e68a9f0ca6162c376900b0eaa22dc34d8679113500ce2cd93cd02fa15dc2668032809309cc317800513e603bc1d88aac803f012400f805f030a07dc06a80e683ef03541e080a1045618bc1d982b900260b144e091e911661d940fb947315d6102c10841f78456004c15c83eb000a07dc216860d15d50846002842c81cf08ac0738012830b0f241e1805f003e01241d98185000a296c10893b1148e16c413080ef149a3f4c52442618ca618bc83e94b30dda2852108c01f0786012402f80050792066e5098a5b149e292452586ef20fd0616a3983c3000a18bc52d8a4f14923d9c051ca4f0afa292a02fc01f00be0f0c09f405f81aa028a00fc05f06fe012400f8185079203ea00fc05f009204d40cd823500be1c4c1d98653003e041409d844721e222dc3028162803f18cca3993b102ba03d409d849b003d066e02f815e818b05f42cd93b106ba06d202fc04907660844130865300be00140cd80c51381066e00283c90832098431783b303360354906884b11660e743b294d910e215f406f426187662cb41e4800513ba2ab4a588a2a8423012410889dd0092084400283b301aa004c15c829d05420f2413082ad05de28aa130caad0dae525c2be826105da2b1c0ec81d7022d084632983b300be001416989c1079208ac10842d38ca6017c062c9cd23d222cc3b282ef0dde194c02f837f0dae234c96794b313924ec43f74049879e0f3407e819b01aa028c3179429000a10b41158013102e037c062857d11fe03a45cc88ab10de218c02442c38d560bb435289aa837b46cc2cf80d504463dca015c1bd00550846338821080cb01940154217842e00aa0e7c1cf005507360e6802a818b19c406242c18dbe00aa01fc03f005501a6034802a806f00dc01540a38ce2028a006c00d005506060c0802a8097012c015407f8ce201fa06fc67101bd022e045802a857f508401542bd88c200aa15dc45900550ae6338830285674f6401542af93f600aa155cb8f00550aa644c802a854f302c01542a5a8fe00aa019c67100650a8e558802a853f297c0154297947600aa14ac91b00550a4e7de802a851f0c84015403d807a00aa146c30f00550a2e443802a851320e401542878ce22c4a142c67113390a0e33882b88503229401540dd81ba00aa13dc92b005509de970802a84eb3e54015427191be00aa137c935005509ae135802a82db05b401542698e6200aa133c8d7005509961fb802a84bf53ec015425da99e00aa104c2090055095e8f3802a821f043c0154251a43200aa0c2c6710309035633880d4849b17b401542498bd600aa123c2dd0055090e33e802a847f19a4015423d8cce00aa11bc645005508b6321802a845719c4172422985c200aa111c4ab00550886258802a843f0b7c0154213895e00aa0fac68d0055056e34a802a801f003c11340a1a8320ecca14815b13fe028436788b30eca4cdc0fb90bf137a27dc4f9857d218d07562c6892283a70064568417f80322aea0b7c0191539014e1d5805282ab0eac0aa4131874605fa038c4c100e1036600c8134815f08bc0e9402b952e088455380d5005646cc05785a101b22b7c0ea829513ad036605785a115be088c0988f69150902be06a91b3044604c405780d91d6a15fc54240af805603544eb91b3015e03661118589156902be05e84571c26335406c816f015d075611181311ed2197c2c68447043e22cc3b281d5138e084c0fa421f8cbe088c8058ab483ab2a1455a82230262402c4598f6523d605a49a6839d202a2b2a015c1d50056006456f402b83aa00ac4fe8f9115bd075601582230b1a197c56d81310c7a0944753839d042627f49b78a548057075455a81d50452088c2ac802b043e04c431e84470dda2f842de8aca84532b7c015c28b04a2088c00c85a1210e00ac77485b70a7e12643d58ad283ab0884553854d03a9089e00c8ee884472b04a858aa70443088456f8131152e088c55a9473158241c4565422395be04c4111860d1581088e54b8adf0262))) (q (q (ReplayFast.packedGroup 6 0x96c13280bd031e014c9c28e730dc20d4482687070191007675480e118ee3a34198801d240a33446e2834b16460b040e740538b8e044c267404b81d6012a026c00f02ce4ac403e92ff0aae056c21b8217009a00ea025c04b2709013675b805d1d25012e11f804b079244a45c440458fde0412019c2f508a100c60b28133026e1624563400f808a009406a800f00622b1c5618907011a013401988ab116e120c7cb87ef01022e840918177028100ce01880051542003c48382f5158e2b0c371804d0d9e194c019862f10de218c02989d10fde037c8858ea71152216ca2c8abf0b8a2a42029c03115860234026862f07562af43c482cb07fe1b32019c031004a293a018c033008a014c52d8099009a00cc0228a4b00a6296c52480190c5e1b2c47f8a4d0b0e00c2029c04d006601140298a4d0c1a09ca029c033008a167c029804d011a156406a81bd01463ad2029c03313c601160269337271e50a40294033801e0dfc046804d0c5e08140198045011e02840028a8d1526102c02d88a308823b1403f80888143013405086d701510286047804d008a18bc1d889f1089212dc50c88a31d8a5234052408f809a0114102862f088e163447f808f014202a425b83170eaa228c1c486a1087502a602686d5000a2a8a050c0a10d3a1a647af856e814312dc3aa80d71145023e0268045011e376c317858d11fe00cc046871f000a02a4551408f8b1a111c42488ab116e4c3487886a30d3215bc1c084b6808b00cc026808d153a111c022839d000a2ab40478849077e2d52047c08d0066011456885bd009a4e741ce8a9d088e02f4102862f0e1a219430289050462280c34180bb03b2129c9ca899080b71c3445588a30c0a210c1c28b54808b02340268a9d006618bc57186cf090622ac0548ad0806701340198a9d06fe01544ee894d1292081404784470c5e15f42058045115605a402d889a806701343178033073e272c002858d11fe2732019c04d0c5e028401986d70c1a1e2c2248a19014b086c5474033809a0dfc00280328143013431783b113e21e2c00289f28133036c113408d801e0232047c005155902360468025000a06c2046c03b009a18bc2c088711156023443182050ce502360128b3f0076126c54e803b009a18bc2c088710992161c24d84991152216c2d9853f15321b8c58440899432132c524407f875623ac1cd825480f326540a3405f8b1a04ea026c05f0e6a013202fc00500bd01862c3858b0026041202fc103026a1b8c02f8f970b0e004c082930d0275017e02f80f511663d9445a885b116e21940889473020a040c09a86e30386514c0b1405f826a04440818f31112a3b147ac813a80b7170c2e08bc529522f72026c135001f009411380db001d00ee01d8a8b2852089c10c800901b61b1201dc05b11663d9401d804d217e29ea026c02509a2013202dc03b00b60f041d9938f014228cc7bb8a2c80b7506401d405383ee5062026ca7b021229fca2f8a78807701340298a7d22ee29ec012803b148e057453f89ef150e19841dc8e351501014e02d8a7b004a014a02dc02500b600ec0268a4702ba27bc3b489c9075605541cd810f006d016e129805382ba183453f403b8076161c009805314fa162c53f4053809a00ec2c38060807700ec0128a7e807729e402683c900a600ec75e8a7d20f612ec3768ebd080e197c0ae860d1eb2208c53d88b50a7e20d45c6845080a7111c02683c902ba086c53e86ed0c1a12ec7ac8a7b116a22cc09688351eca47ac0b48ed5032a0eac89481b3025e145c2048a82809b285c5238345150d00de1d5800b025a00dc07180530b99003e0078008808708b42404031a366004c007402d80620722015c1bb2921009e5338bf7166900962cd8012803f4bec0ad401b85a2191c0ad4013a8e6004c00d81730052007c975860a803f006c0b98029002616cca85817d004a06d200dc173048a004c0be93cd036e06d436482b103ae006c99c831f0189006e0be8195032e09e410140138e32004ca8593af279a1ad435d801f003616cc01380ec80374f3435d86c90d6a045c014817d0e32009c1ef86b300360caa013c0d50055007e2db85b502c24bfa009c0132a16045c01485b3003e06e4012c07d0199007e9e686bb0e32004c2d986b501da045c018928f02fa15dc30e82010c4e185c36493af2a160d6c0eb81e3003e066403e8098803f078400f831f23020732009c01302c2542c97f4013822e16d401492eb037206842bb86270aea1b248f78117005a2f5400c802900260d6c09c81d700360c7c055871d003e043a00dc195032e09e4163401387a20f7c0b9802903f6060ca2b8024801f003ca1180e9140e169c0099429003208640ee853f035618bc3c386e51612227479685b680272b0c0818013001e2a64317844700361b5c205857d097222a4451882b10862d540ef81dd02d2007c29f84e5023202f40ca401b83ba15345544013801e006c0808a0703d208642d08019020650a40f881dd26fa153c54c844700262304013401380fe0a14143828319a6082c0098d230482105a013c62f02e23abc56a805f0e8a2aa45138a570ac208e436b82ef0e65006e074800e801305b400c82270b4216dc004812d01c900262d0801902da077c2db8213044209d437b822711020f340048195033a06840d2801b29ae023c10e80890626) (ReplayFast.packedGroup 6 0xd405d92d900aa03740894001807e00d406d80a1004e1c9c45488a31056216c77280010a7e37dc05d82f525b2026403e84b903da1394161802f1e3a51f2000c035004e02ec00780a10e4e228c421816f1f3205fc2cf84471156000496c88930436050c01784b50d821f442b6808902d208dc03180df03a60e9c1218612806b003c01f806b00e6037401d80310256009c0c281ef115622a406a882b102a3e340b48035152501ce4ec89cd0dc641fc4e5406b801e00fc013863d00d6022c96c829b01ce05ec1ca862707660344a2d88b7116621943b2840b15521b3c863810904e22a8a035c03f004e02a403586cf0dc601cc5da807f073e1da400084d71152228c42d8fdd1d8a0bb4986811d01a501fe0518ae7149901ce01f806b00e6028c5258563149101ce03586e30d9e0e7c3b484d711463b14986811f01a501ae52b8aa90ed2183436b89ff156e0b9c10d8a26807f009c0968ed5033a05a40bd80a7005a01ac01f8073073e08d4027869f0d9e0e3c3f988ad022d01cea7881bb025a030c4e789d9147a2b9c19a86cf0afe225401d80b905f900fe0138ed502d205ec096819d014e00b4035803f00e6271201fc00f29e206ec76a817b005a05dc096819d012a05a40058a4d01922b9c25d83350d9e15fc44a803b044600fc01e8071017229248e28085225a308417e81d503a2290c959823f010e16ca039c63d004e3b540b4817b025a0674053802d00d653c403988a304761c92039c335149901ae050808900aa1b3c04c804f89ae22ac3e7863d046a07f413182ed03b24712013c07f00d6009c017c0bb02fe086c029402780d6028437383ab01120e741d1804f00fe1b3c26b88ab1152216c45188151612028437388430c7a1b3c29f8541005e035c03982f528b205bc2238026805f003c05086e70d9e002c096909309fa3e2c1f384c3018a00ec1168223089e0cdc2d98587005e0ad4040402f801e08b4358823f048a00bc2e48369032903167fb846b0b0e504a035c04f07560e7406289d900d6272c32f87511d4d031602783a3073a031436784d711463b140ff8a49018a013c1ce86cf09ae228c76281ff015628641ce804f018a1b3c26b88a31d8a07fc454885b00fe0bd408e811f843627c208ecec50dc627c45478ba128b22fd2062c07f07460e744ff8a57022e228c76283e9144e086c54c80c50055045e80a8acc80ff0e8c1d5807f0142295c3b489d8822701f401d8ec703a501fe1ce804f0756044c04486cf09ae22ac119863d00fe16f408ac8c300b5044e1d183ab073a044c4e287510761044e1d1839d0c7a1da44f19482809f0eac4e880e907460e7456186cf09ae228c762804f174253c4085c0e90e96293c5d087690203086c4fb404f809e03a2019cac30976162c01940fd8f3a06445b040fb801e01a207bc00f044608b40fa826f017a45b2071c559031212e40854031804a0014084800f01b900160188155025a0eac0028213021e0a340f280850f820c947c58251045e0af201bc0c70afe0362018c155000a00da016c155075604b40168005001600dc07185af068100260048030804f0024013404180120102076c009033503ae00481ae81d30024563405580120152072c00901ed0056004801481c300241c640df8012217206dc0090945036600480fa81af002451b40d5801206c2069c00918010346004827c819700240d640c78012241a062c009072d030e00488c4813f002404f40bb80120a62055c009038902a6004816a814b00241e840a180122b8a04cc00914b5023e0048aba811b002409a408980122772040c009142101fe0048ad080fb002455640738012282a031c4fb036d016e0048a9c80a7280c004c00f001100ce2bf90eb1e523eea00ec2350472049200cc05302ce01342ab84372562020c95985ab002647f42d7801906da14fc00e80d9006206ec02d86d30e0e2254762882521de27547d687370766049c0ac813d033e12e4019405b956e055c0a481511ede197c01d88231c66081c0df401d80a600740b3804d0aae10dc00792b10b56004c03e85af00320db429f818500de15f401d8ac704b60b0405e81bb053e4e140c087ef00c622a4451885b1d8a1c1c55b8f59161d014e00e8167009a155c21b800f2562020c95985ab002647f403e85af00320db429f8aa100b6014c037803b04b60b0471980bd053e081c9c28751153e060456c80ef0e4a22a4451885b1d8a1c1c571930d15f9014e00c80d90062046c08383a9220e00aa00ec167009a155c21b800f256216ac00985af0032007414f82c1007601cc02980d900623a341f78121023a158c0ab4053802601cc01d8019259e014c4518e8d09923b141f78771158e3d6459e4073803206c200ec167009a003c9588083256616ac00991fd003214fc1218207003a2a8402d805d153e0c8c25d816f160207ac59a405d81b2041c9df810a80b706340c28114803b0074369818d030a055a00ec167009a47f49588083001e4acc12182070b56004c00c836d0a7e014c74e801d158e06ec02d8ab701962d4202dc3a9112a216c762807313aa049a029c0190081007625c8167009a155c21b800f0106002c95985ab002616bc29f8e0b003a15a4423885b00a600ec2648f6f02c5014e02685ab001e059c2d780130aae10dc04192b30016382c00e8dd518ee0bd403e836d0a7e)) (q (ReplayFast.packedGroup 6 0x2ec06880d9000a00ec01b8007001253c4070800303f23e32004c00101f600d2003c00f000a00ec222863b0002000c25d8ae70b16008440980c914ae1d9c24c88b9055e26cc4ff40058002000c00280fb01b2001c05e8009004a1fba003c00f000a08b4111844f0002000c1ce82ab08fe112c15180f9013a008c85a9268800b003c00080050022099c0078003073a23ac17a8223000202e4003801b008e026c03d815a800f003c12f8276800b003c001839d11d6088c00082bf089a0a0415980ff017209ac023806d003d000e000800f000e0234002822d0446113c005813b001a000ca0f82ab08fe076c082844b0b6e03e4034827701b214fc28c851f00222e5c07a80e300f100360028003001e08b4111844f00160aac23f81db089616dc07c8277032a147c2d14003801e001c0128005044602f405c80fb01b200442db859f04ee097c00c80830aae03f407b88eb0006003416080ad0529001e0008007001e000400b8013000a088c11683ab004e063c12e941f0b0e03a456189d129022a42013c3ab0746009c01280e9149e27443b489f6804f003c1d583a3047e0034104825704f6031c21c8003048e03cc1474001804a000200dc0771479004e00d8001002616ac8d1401b800a001c1d1801b0022031a00dc00f057e063c7604017800a156400b8009002215640008005004e001400b85590002001c1d5801b00fa022431e88f900b5006e007800905ea156400082230b6e09dc2c3859f0032097c0dd8557211e03dc4d18a4b139a000c3b4800d13e5002600785590002088c05d80d1001203840a6908e8013003c05d80010446002c03294f1025a00f403880d314860294004801b251e15542a982bb00ea0162013c00f04460532008c00f05ea0004111812d0012006c2aa8553008e00ac05c8625054611fc00886ff09ed005e2ac800103e50016012800103e6009c00b803b000a009401780e91d92228c762802c805f001401386cf002e14140174027802e00ec00280250066028200bc03b000a18ec012801701422adc56194f115521e2c54c4017800a009401d8017149e02647b48a48802f0014013803b004a00c4a78806f007e03a400b8100807f0014367803b0c760094a78806f0e5622ac013803f00fa05d40b4821b278e014c1d98239030e045201fc0050d9e00ec31d802529e201bc39588a31d8a210c0138017113e047a018c03b000a00940478aaf1ed22a3a013c025000203ec0138031006b287452680ab156d00c6012800101f6031c01d8037017601440024027804a000407d80c7017600ec002863b29e203843c580d2803b53c40888105011a086c01382f10275001600e94f10222009408480050209007601d8025020a023400080a901ea018400383a3032604fc018863f046a0072018c5bd02c500be01d8fef004a0102016cf59152100ae00780b90085008625d8566802b003c11085b68013003c13b4005820602342b1813a800302a4000808d001253c400a800502be03d403090bf027e08d40b185bd0c72007609d865f088e3b2c015401580020412004c001020a000401780d90012000400a802d0069005600e8001002a00240848021043600542ad8001011a00240dd804f0e7500862ad8169011a067c39e88b5007e003c11183910b3e2ff40ed401d801e00bc0008015001204241168223089e115c018808d096a00d40b4855f0ab600840cf813b0e7a22dc45a88b3103620ac3f6813f003a015c2cf803917fa16cc06080cd032a066423f853f092a125c0678119073a0f9c21184a50716208434f884d09ce161202bc08d033e1cf4027c8b5007f040c07a9479022100e62cf80de804300540008009096a00d42ad86bb007e086c04690f1116a156c36083c9007203d442d88350d760084086919f028900fe0468151020e43bc45a883510b6086c1e4919f02b100d6046813b0b1a111c5a0402f802a042496c800f07460bdc1118031271e0a6c12583430126024414b402d89720442004c00100120ecc000802721f2086c07240278766002c07580cb07460852004c3b30012009ca0c80ea804f038c1d9808d21f2039417a813b088e00ac4598f650ade0444046802b116a216c45980e50376009c1c3810327521b4ca2c8146804f023401588b510b620d40dd814f02961b4c2a0945901690056000808d004e4e3c00a80e5043606ec02e855102750056013938f0002023400a83310436038c0dd805d001200bc39d846f02b2054445a88290a8220d41e293a4802b023400a8573038d009e0168001283203ac013859f011a017c740402f811a15cca2886e3023500b61d980270b3e1414000808d033e00bc052802d0662050c2c684470396382c6e2881b105e3d2a017c00f0b3e0e8c0bd81310116250c942805705ae16ca016c0010275009e000808d01c606eca28813a8003003c0008027154200b44e880dd00763b1c55e402d800203a456186e3005e4b64527802709d62a8417a8769221627dc45488a304360f2442d8ec5155e042c9a78bf4804f00bc96c8001004e04b476a819d005a05a405387ef13a200d40278a4e806b000436a86cf169900be000802f217e031a017c00f000203a40138aa109d6031c50f933701160a6c0738f7713a2189c45b88b30c7a21943b28871021209c455e4001807e00d401780010afa01f2017c00f007e) (q (ReplayFast.packedGroup 4 0x84c11082f511d6006c096809b0212000475b400b801e000c1ce800700020a9c152800b05ee0bd4002803b0186009401b8a448017003c000815b00060e7400380090512002c07885b7034e0662006c0450005002e0488047015e04a41944009800216e2003c00f0002000c1ce800711d6002411b839b021e002c15485b88017003c001839d000e23ac00480b70736011c08780b305ea00140008bed0b7247143ce854f009900260078003073a001c47582f5000a0004004938b00f600a404a809703ce012c3ce4009801e000c1ce800711d60bd400080090162002c0ad85b904560244145400b801e000c1ce8009012a3b5400280250212001c47582f50002043c0488eb68013003c0008005058e02fc2dc82a702b644a400382f500060e740048293001a28f419686491e1e14ec00c80151daa131c1b54009804a000400282c7017e16e40038003073a0f240068a3d00160024a788108801b003c0008005058e16e4034815b2252000c1ce800711d604b40c5800d007200643ce400d825a0bd478783191f9e4aba005c00f07660094001800100d201541ce8a3d01920db4371800929e2007403380ee80130004001839d003200540d48ed4800f029c002803b000202ec06880fb01b200940638037000e0024a7880ed000203ec01280c7014e) (ReplayFast.packedGroup 3 0xf001a002c00380050002000c1ce80090426022c4b58129021e0a3c03d822505ea030c04f80a5198d002600085b90a7e000c1ce800500160034004896b025204b408c8007007600042ab8025175a04241f3908918fe3aac669839108ca03ec06c804901c100260038005007600040088008801b003c0058001043e0034094810f0b72003c005821f045200340948047021e001c002803b0002004621b8bac801b000c1ce80070339002e007800700060e74005800d04fe0794375810e801b00940078003073a002c0458055000a00ec006801101b23da40694011801e0014001839d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31790 : (runProg 6 (evenMask 217) (s31790,get4 s31790 0) p31790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h52 h64 h78 h79 h90 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R (R Z5245 u32 32) u96 96),Z958,Z958⟩,⟨(R Z1762 u114 114),Z6426,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2725 53),(R Z7471 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3827,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1124,Z1124⟩,⟨(R Z1974 u110 110),(R Z6702 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2900,(R Z7791 u110 110),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4371 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5716 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u110 110),(R Z6970 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z633 78),(R Z4578 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1450,(R Z6086 u110 110),Z1450,Z1450⟩,⟨Z2365,(R Z7171 u64 64),Z2365,Z2365⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z7576 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R (R Z5609 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2052 u48 48),Z6752,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2920 57),(R Z7830 u52 52),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4433 u32 32) u96 96),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u90 Z1333 90),Z5753,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2222,(R Z7031 u110 110),Z2222,Z2222⟩,Z3178⟩,⟨⟨(R u79 Z743 79),Z4642,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u90 Z1531 90),(R Z6164 u52 52),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7232,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z5479,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z6562 u52 52),Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z7642 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,Z4122,Z281,Z281⟩,⟨Z1181,(R (R Z5628 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2117 121),(R Z6828 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z535,(R (R Z4461 u32 32) u96 96),Z535,Z535⟩,⟨Z1358,(R Z5793 u124 124),Z1358,Z1358⟩,⟨Z2245,(R Z7076 u80 80),Z2245,Z2245⟩,Z3243⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5089 u32 32) u96 96),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u79 Z1591 79),Z6262,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,Z5542,Z1098,Z1098⟩,⟨Z1938,Z6630,Z1938,Z1938⟩,⟨(R u53 Z2821 53),Z7688,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4236,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1224,Z1224⟩,⟨Z2157,(R Z6897 u110 110),Z2157,Z2157⟩,Z2999⟩,⟨⟨(R u68 Z581 68),(R Z4502 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1388,Z5923,Z1388,Z1388⟩,⟨Z2308,Z7113,Z2308,Z2308⟩,Z3319⟩,⟨⟨(R u90 Z892 90),(R (R Z5142 u103 103) u114 114),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u65 Z1700 65),(R Z6337 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7427 u80 80),Z2649,Z2649⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,(R Z5266 u103 103),Z967,Z967⟩,⟨Z1782,Z6453,Z1782,Z1782⟩,⟨(R u53 Z2731 53),(R (R Z7481 u52 52) u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3833,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R (R Z5596 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1982,Z6719,Z1982,Z1982⟩,⟨Z2904,(R Z7807 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),Z4386,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1316 90),(R (R Z5726 u103 103) u114 114),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2193,(R Z7000 u64 64),Z2193,Z2193⟩,(R (R Z3077 u52 52) u64 64)⟩,⟨⟨(R u79 Z641 79),Z4588,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1461,(R Z6110 u80 80),Z1461,Z1461⟩,⟨Z2412,(R Z7191 u80 80),Z2412,Z2412⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z5441 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z6522,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7586 u52 52),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3876,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1164,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1164,Z1164⟩,⟨Z2068,(R Z6788 u80 80),Z2068,Z2068⟩,⟨(R u57 Z2927 57),(R Z7837 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R (R Z4440 u32 32) u96 96),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u90 Z1337 90),(R Z5765 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2230,(R (R Z7036 u52 52) u64 64),Z2230,Z2230⟩,(R Z3182 u64 64)⟩,⟨⟨(R u79 Z747 79),(R Z4688 u114 114),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u78 Z1536 78),Z6190,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2485 112),Z7242,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),Z6570,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2788 117),(R Z7663 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4154,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1192,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1192,Z1192⟩,⟨(R u121 Z2125 121),(R Z6861 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4465 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,(R Z5815 u124 124),Z1367,Z1367⟩,⟨(R Z2267 u48 48),(R (R Z7081 u64 64) u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3247⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5115 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u79 Z1596 79),(R Z6286 u52 52),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7295 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,Z5551,Z1105,Z1105⟩,⟨Z1944,(R Z6649 u64 64),Z1944,Z1944⟩,⟨(R u117 Z2836 117),(R Z7740 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4322,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R Z5655 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2161,Z6910,Z2161,Z2161⟩,(R u57 Z3003 57)⟩,⟨⟨Z599,(R Z4520 u103 103),Z599,Z599⟩,⟨Z1392,Z5989,Z1392,Z1392⟩,⟨Z2318,(R Z7117 u64 64),Z2318,Z2318⟩,Z3341⟩,⟨⟨Z917,(R Z5190 u124 124),Z917,Z917⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,⟨Z2665,(R Z7431 u80 80),Z2665,Z2665⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5302 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,(R Z6478 u110 110),Z1791,Z1791⟩,⟨(R u117 Z2737 117),(R (R Z7486 u52 52) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3840,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1135,Z1135⟩,⟨Z1995,Z6734,Z1995,Z1995⟩,⟨Z2908,(R Z7815 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4422 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1322 90),(R Z5730 u103 103),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2207,(R Z7020 u52 52),Z2207,Z2207⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z695 78),Z4602,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1473,Z6126,Z1473,Z1473⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7199 u80 80),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5462 u103 103),Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z6538,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z7599,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3881,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1172,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1172,Z1172⟩,⟨(R u112 Z2076 112),Z6800,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2931 121),(R (R Z7842 u52 52) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4449 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1341,(R Z5777 u114 114),Z1341,Z1341⟩,⟨Z2235,Z7042,Z2235,Z2235⟩,(R Z3208 u110 110)⟩,⟨⟨(R u79 Z751 79),Z4706,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u78 Z1546 78),Z6210,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z7259,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3749,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z6594 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z7675,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4194,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1206 u32 32),(R (R (R Z5642 u32 32) u96 96) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2136,(R Z6878 u110 110),Z2136,Z2136⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z557 4),(R Z4470 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1374,(R Z5829 u124 124),Z1374,Z1374⟩,⟨(R u112 Z2275 112),(R Z7093 u52 52),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3261⟩,⟨⟨(R u65 Z843 65),(R (R Z5119 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u96 96),(R Z6306 u80 80),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2585,(R Z7361 u64 64),Z2585,Z2585⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,Z5564,Z1114,Z1114⟩,⟨Z1954,(R Z6674 u110 110),Z1954,Z1954⟩,⟨Z2859,(R Z7762 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z384 u80 80),(R Z4345 u114 114),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1250 57),Z5667,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,(R Z6931 u64 64),Z2171,Z2171⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4542 u103 103) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1404,(R Z6022 u52 52),Z1404,Z1404⟩,⟨Z2334,(R Z7144 u64 64),Z2334,Z2334⟩,Z3355⟩,⟨⟨Z938,(R (R (R Z5236 u32 32) u96 96) u103 103),Z938,Z938⟩,⟨Z1734,(R Z6386 u110 110),Z1734,Z1734⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7441 u80 80),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z6491 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7525,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1151,Z1151⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z7822 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R (R Z4429 u32 32) u96 96),Z440,Z440⟩,⟨(R u90 Z1328 90),(R Z5749 u103 103),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2216,(R Z7025 u52 52),Z2216,Z2216⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4618,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1498,Z6146,Z1498,Z1498⟩,⟨(R u112 Z2430 112),Z7217,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5473,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z6553 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R Z7621 u52 52),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3885,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1177,(R (R Z5623 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),(R (R Z7852 u52 52) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4454 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1346,(R Z5787 u124 124),Z1346,Z1346⟩,⟨Z2239,(R Z7066 u52 52),Z2239,Z2239⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4726 u124 124),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1568,(R Z6227 u52 52),Z1568,Z1568⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z7277 u64 64),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3754,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1088,(R (R Z5519 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1926,(R Z6614 u110 110),Z1926,Z1926⟩,⟨(R u53 Z2817 53),(R (R Z7683 u52 52) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4203 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1212,(R (R Z5646 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2147,(R Z6886 u80 80),Z2147,Z2147⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z564 4),Z4480,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1381,(R (R Z5860 u114 114) u124 124),Z1381,Z1381⟩,⟨Z2295,Z7109,Z2295,Z2295⟩,(R u112 Z3298 112)⟩,⟨⟨Z864,(R (R (R Z5124 u32 32) u96 96) u124 124),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z6326 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R (R Z7409 u52 52) u80 80),Z2639,Z2639⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1119,Z1119⟩,⟨Z1966,(R (R Z6694 u52 52) u110 110),Z1966,Z1966⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7768 u52 52) u64 64),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4354,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5696 u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2183 u110 110),(R (R Z6944 u52 52) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4554,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u90 Z1422 90),Z6054,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2346 u110 110),(R Z7161 u52 52),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3375⟩,⟨⟨Z943,(R (R (R Z5241 u32 32) u96 96) u114 114),Z943,Z943⟩,⟨Z1743,Z6409,Z1743,Z1743⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z7452 u64 64) u80 80),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5246 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1763 u114 114),Z6430,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2726 53),(R (R Z7472 u52 52) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3828,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z5593 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1975 u110 110),(R (R Z6710 u52 52) u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2901,(R (R Z7792 u52 52) u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4372 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R Z5721 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),Z6976,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z4580 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1453,(R Z6094 u52 52),Z1453,Z1453⟩,⟨(R (R Z2370 u14 14) u48 48),(R (R Z7172 u52 52) u64 64),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R Z5438 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z6506,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z7577 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1161,Z1161⟩,⟨(R Z2055 u48 48),(R Z6781 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7831 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R Z4434 u32 32) u96 96),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u90 Z1334 90),(R Z5758 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2224,(R (R Z7033 u64 64) u110 110),Z2224,Z2224⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z6170,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R u79 Z2440 79),(R Z7236 u52 52),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5498 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R Z6565 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),(R Z7651 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4138 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1182,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z538 79),(R (R Z4462 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1361,Z5794,Z1361,Z1361⟩,⟨Z2256,(R (R Z7078 u80 80) u110 110),Z2256,Z2256⟩,Z3244⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z5100,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u79 Z1593 79),Z6270,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R Z5545 u114 114),Z1101,Z1101⟩,⟨Z1939,(R Z6638 u110 110),Z1939,Z1939⟩,⟨(R u53 Z2822 53),(R Z7696 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4314,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2158,(R Z6899 u52 52),Z2158,Z2158⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z586 68),Z4510,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨Z2310,(R Z7114 u110 110),Z2310,Z2310⟩,Z3323⟩,⟨⟨(R u90 Z895 90),(R Z5166 u114 114),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u65 Z1703 65),(R Z6338 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7428 u80 80),Z2660,Z2660⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,Z5276,Z968,Z968⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,⟨(R u53 Z2732 53),(R (R Z7483 u80 80) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z1129,(R (R Z5597 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1984,Z6725,Z1984,Z1984⟩,⟨Z2905,(R Z7810 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z422 65),Z4390,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1317 90),(R Z5727 u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2194,(R Z7008 u64 64),Z2194,Z2194⟩,(R (R Z3078 u52 52) u64 64)⟩,⟨⟨(R u78 Z683 78),Z4590,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1469,Z6114,Z1469,Z1469⟩,⟨Z2413,(R Z7196 u80 80),Z2413,Z2413⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z6526 u52 52),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z7587 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),Z3877,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1165,(R (R Z5615 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u112 Z2070 112),(R Z6790 u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2928 57),(R (R Z7839 u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u90 Z1338 90),Z5766,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2232,(R Z7038 u80 80),Z2232,Z2232⟩,Z3183⟩,⟨⟨(R u79 Z748 79),(R Z4690 u114 114),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 (R u78 Z1543 78) 90),Z6193,(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨(R u112 Z2486 112),(R Z7246 u52 52),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5511 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6574,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R Z7666 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4166 u114 114),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1195,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R Z6862 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4466 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1370,Z5816,Z1370,Z1370⟩,⟨(R Z2268 u48 48),Z7082,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3258⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,(R Z6294 u80 80),Z1597,Z1597⟩,⟨Z2577,(R (R Z7305 u52 52) u80 80),Z2577,Z2577⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,Z5555,Z1108,Z1108⟩,⟨Z1945,(R Z6658 u110 110),Z1945,Z1945⟩,⟨(R u117 Z2843 117),(R Z7747 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4326 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),(R (R Z5657 u103 103) u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2162,Z6912,Z2162,Z2162⟩,(R u57 Z3010 57)⟩,⟨⟨Z618,(R Z4522 u103 103),Z618,Z618⟩,⟨Z1393,Z5998,Z1393,Z1393⟩,⟨Z2319,(R Z7126 u52 52),Z2319,Z2319⟩,Z3351⟩,⟨⟨Z924,(R (R Z5209 u32 32) u96 96),Z924,Z924⟩,⟨Z1724,Z6361,Z1724,Z1724⟩,⟨Z2698,(R (R Z7432 u52 52) u80 80),Z2698,Z2698⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5418 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z6482,Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R (R Z7487 u64 64) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),Z1137,Z1137⟩,⟨Z1998,Z6736,Z1998,Z1998⟩,⟨Z2909,(R (R Z7817 u52 52) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4424 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1325 90),(R (R Z5739 u103 103) u114 114),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2210,(R Z7021 u64 64),Z2210,Z2210⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4606,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1495,Z6129,Z1495,Z1495⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z7200 u52 52) u80 80),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5464,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z6541,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R Z7608 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3882,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1174,(R (R Z5620 u32 32) u96 96),Z1174,Z1174⟩,⟨(R Z2079 u103 103),(R Z6805 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2932 121),(R Z7843 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4450 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1342,Z5781,Z1342,Z1342⟩,⟨Z2236,Z7048,Z2236,Z2236⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4718,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1553,(R Z6218 u110 110),Z1553,Z1553⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7268 u110 110),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,(R (R Z5516 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),(R Z7676 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4198,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1207 u32 32),(R (R Z5643 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2137,(R (R Z6880 u64 64) u110 110),Z2137,Z2137⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z560 4),(R Z4472 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,(R Z5835 u124 124),Z1375,Z1375⟩,⟨(R u112 Z2279 112),Z7095,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3263⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z6309 u80 80),Z1659,Z1659⟩,⟨Z2613,(R Z7386 u52 52),Z2613,Z2613⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z5576 u114 114),Z1115,Z1115⟩,⟨Z1957,(R Z6682 u52 52),Z1957,Z1957⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7763 u110 110),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z387,(R Z4346 u114 114),Z387,Z387⟩,⟨(R u57 Z1251 57),Z5668,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2176,(R Z6934 u80 80),Z2176,Z2176⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4546 u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6030,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2342 u110 110),(R Z7150 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3357⟩,⟨⟨Z940,(R (R Z5237 u32 32) u96 96),Z940,Z940⟩,⟨Z1735,Z6390,Z1735,Z1735⟩,⟨(R Z2715 u114 114),(R (R Z7442 u52 52) u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5433 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1816 u103 103),(R Z6492 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7530 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1155,Z1155⟩,⟨Z2033,(R Z6746 u52 52),Z2033,Z2033⟩,⟨(R u57 Z2916 57),Z7824,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4430 u32 32) u96 96),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u90 Z1329 90),(R (R Z5750 u103 103) u124 124),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2219,(R Z7026 u64 64),Z2219,Z2219⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4626 u114 114),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1499,Z6150,Z1499,Z1499⟩,⟨(R u112 (R u79 Z2431 79) 112),Z7220,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),Z5476,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1862 68),(R Z6554 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R Z7622 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1178,(R (R Z5624 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z6825 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z526 79),(R (R Z4456 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1347,Z5788,Z1347,Z1347⟩,⟨Z2240,(R Z7070 u80 80),Z2240,Z2240⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4732,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1571,(R Z6234 u80 80),Z1571,Z1571⟩,⟨Z2507,Z7278,Z2507,Z2507⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1090,(R (R Z5520 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1933,Z6618,Z1933,Z1933⟩,⟨(R u53 Z2818 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4204 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1215,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1215,Z1215⟩,⟨Z2149,Z6887,Z2149,Z2149⟩,(R u121 Z2978 121)⟩,⟨⟨(R u4 Z566 4),Z4482,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1384,(R Z5866 u124 124),Z1384,Z1384⟩,⟨Z2299,Z7110,Z2299,Z2299⟩,(R u112 Z3304 112)⟩,⟨⟨(R Z885 u26 26),(R (R Z5125 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1692 65),(R Z6330 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R (R Z7410 u64 64) u80 80),Z2645,Z2645⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z5588 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1969,(R (R Z6697 u64 64) u110 110),Z1969,Z1969⟩,⟨Z2893,(R Z7781 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z396 1),Z4364,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5709 u103 103),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2184 u110 110),(R (R Z6945 u64 64) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4556,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u90 Z1423 90),Z6061,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,(R Z7165 u52 52),Z2353,Z2353⟩,Z3376⟩,⟨⟨Z944,(R (R Z5242 u32 32) u96 96),Z944,Z944⟩,⟨Z1749,Z6414,Z1749,Z1749⟩,⟨(R u53 Z2721 53),(R (R Z7459 u52 52) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z964,(R Z5259 u103 103),Z964,Z964⟩,⟨(R Z1764 u114 114),(R Z6434 u110 110),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2728 53),(R Z7476 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3829,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z5594 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1976 u110 110),Z6713,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2902,(R Z7801 u52 52),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z415 65),Z4374,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5722 u103 103) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z6981 u64 64),Z2189,Z2189⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨(R u79 Z638 79),Z4584,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1455,(R Z6100 u64 64),Z1455,Z1455⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7189 u80 80),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R Z5439 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z6510,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z7578,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨Z1162,(R (R Z5612 u32 32) u96 96),Z1162,Z1162⟩,⟨(R Z2056 u48 48),(R Z6786 u80 80),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2922 57),(R (R Z7832 u52 52) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4436 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u90 Z1335 90),Z5759,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2225,(R Z7034 u52 52),Z2225,Z2225⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z745 79),(R Z4676 u114 114),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1533 90),(R Z6174 u80 80),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u79 Z2443 79),(R Z7237 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z5508,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R Z6567 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2783 117),(R Z7659 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4140 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,(R (R Z5630 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R Z6847 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z543,(R (R Z4463 u32 32) u96 96),Z543,Z543⟩,⟨Z1363,Z5813,Z1363,Z1363⟩,⟨Z2258,(R Z7079 u80 80),Z2258,Z2258⟩,Z3245⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z5102 u32 32) u96 96),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1594,(R Z6277 u110 110),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7287 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3780,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1102,Z5549,Z1102,Z1102⟩,⟨Z1940,Z6642,Z1940,Z1940⟩,⟨(R u117 Z2833 117),Z7699,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4318 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2159,(R Z6900 u64 64),Z2159,Z2159⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z587 68),(R Z4514 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1390,(R Z5970 u80 80),Z1390,Z1390⟩,⟨Z2313,Z7115,Z2313,Z2313⟩,Z3331⟩,⟨⟨(R u90 Z901 90),(R Z5169 u124 124),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1706,(R (R Z6342 u52 52) u80 80),Z1706,Z1706⟩,⟨Z2661,(R Z7429 u80 80),Z2661,Z2661⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5281,Z969,Z969⟩,⟨Z1788,Z6466,Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R (R (R Z7484 u52 52) u80 80) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3837,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1130,Z1130⟩,⟨Z1986,(R Z6730 u64 64),Z1986,Z1986⟩,⟨Z2906,(R Z7812 u110 110),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z424 65),(R Z4398 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1319 90),(R Z5728 u103 103),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2196,(R Z7015 u64 64),Z2196,Z2196⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z684 78),(R Z4598 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1470,Z6118,Z1470,Z1470⟩,⟨Z2415,(R Z7197 u80 80),Z2415,Z2415⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5451 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z6533,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7588,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,Z3879,Z251,Z251⟩,⟨Z1167,(R (R Z5616 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R (R Z6791 u52 52) u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2929 57),(R Z7840 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u90 (R u78 Z485 78) 90),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u90 (R u78 Z485 78) 90),(R u90 (R u78 Z485 78) 90)⟩,⟨(R u90 Z1339 90),Z5767,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2233,Z7039,Z2233,Z2233⟩,(R Z3205 u110 110)⟩,⟨⟨(R u79 Z749 79),(R Z4692 u114 114),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u90 Z1544 90),Z6202,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u112 Z2488 112),Z7248,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3743,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z6578,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2805 u114 114),(R Z7672 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z330 u103 103),Z4172,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1198,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R Z6872 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2946⟩,⟨⟨(R u4 Z554 4),(R (R Z4467 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1372,(R (R Z5825 u114 114) u124 124),Z1372,Z1372⟩,⟨(R u112 Z2269 112),Z7083,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3259⟩,⟨⟨(R u1 Z817 1),(R (R Z5117 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u79 Z1598 79),(R Z6298 u80 80),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2581 u52 52),Z7337,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,Z5557,Z1110,Z1110⟩,⟨Z1948,Z6662,Z1948,Z1948⟩,⟨(R u117 Z2845 117),(R Z7753 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4336,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5663,Z1235,Z1235⟩,⟨Z2164,Z6914,Z2164,Z2164⟩,(R u57 Z3011 57)⟩,⟨⟨Z619,(R (R Z4530 u103 103) u114 114),Z619,Z619⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,⟨Z2320,(R Z7136 u64 64),Z2320,Z2320⟩,Z3352⟩,⟨⟨Z928,(R (R Z5222 u32 32) u96 96),Z928,Z928⟩,⟨Z1726,Z6370,Z1726,Z1726⟩,⟨Z2699,(R (R Z7433 u64 64) u80 80),Z2699,Z2699⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z5422,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u103 103),(R Z6486 u52 52),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R (R (R Z7488 u52 52) u64 64) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1141,Z1141⟩,⟨Z2001,Z6741,Z2001,Z2001⟩,⟨Z2910,(R Z7819 u110 110),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1326 90),(R (R Z5741 u103 103) u114 114),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2212,(R Z7023 u110 110),Z2212,Z2212⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4610 u124 124),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1496,Z6138,Z1496,Z1496⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z7201 u64 64) u80 80),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3418⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u53 Z1032 53),Z5471,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z6545,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z7609,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3883,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1175,(R (R Z5621 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2083,Z6821,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R (R Z7850 u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,(R (R Z4451 u32 32) u96 96),Z517,Z517⟩,⟨Z1343,Z5782,Z1343,Z1343⟩,⟨Z2237,(R Z7051 u52 52),Z2237,Z2237⟩,Z3211⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4722 u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1564,(R Z6225 u52 52),Z1564,Z1564⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z7273,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3473⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3752,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R (R Z5517 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z1919 u103 103),Z6606,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2809 53),(R Z7677 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4201 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1209,Z1209⟩,⟨Z2138,(R Z6882 u64 64),Z2138,Z2138⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z561 4),Z4475,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1376,(R Z5836 u124 124),Z1376,Z1376⟩,⟨(R u112 Z2281 112),(R Z7105 u52 52),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3292⟩,⟨⟨(R u65 Z851 65),(R (R Z5122 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z6318 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),(R Z7392 u110 110),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R Z5584 u124 124),Z1116,Z1116⟩,⟨Z1962,(R Z6690 u110 110),Z1962,Z1962⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7765 u64 64) u110 110),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4348 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5669 u124 124),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2177,(R Z6940 u80 80),Z2177,Z2177⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4548 u103 103),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1418 u26 26),Z6034,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2344 u110 110),(R Z7156 u52 52),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3359⟩,⟨⟨Z941,(R (R Z5238 u32 32) u96 96),Z941,Z941⟩,⟨Z1736,(R Z6394 u52 52),Z1736,Z1736⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z7443 u64 64) u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R Z5434 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1817 u103 103),Z6493,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2744 117),(R Z7538 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1157,Z1157⟩,⟨Z2036,(R Z6747 u64 64),Z2036,Z2036⟩,⟨(R u57 Z2917 57),(R Z7827 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4431 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u90 Z1330 90),(R (R Z5751 u103 103) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2220,Z7028,Z2220,Z2220⟩,Z3158⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4630,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1500,(R Z6154 u110 110),Z1500,Z1500⟩,⟨(R u112 Z2433 112),Z7221,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z5477,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),Z6557,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),(R (R Z7629 u64 64) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3914,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1179,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1179,Z1179⟩,⟨(R u121 Z2112 121),Z6826,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2938 121)⟩,⟨⟨Z529,(R (R (R Z4458 u32 32) u96 96) u124 124),Z529,Z529⟩,⟨Z1349,(R Z5790 u114 114),Z1349,Z1349⟩,⟨Z2241,(R Z7071 u80 80),Z2241,Z2241⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z757 79),(R (R Z5060 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6246,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7280,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3763,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1093,(R (R Z5536 u103 103) u114 114),Z1093,Z1093⟩,⟨Z1935,(R Z6622 u52 52),Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R Z7686 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4214,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1218,(R (R Z5648 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2151,Z6889,Z2151,Z2151⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u68 Z574 68),(R Z4490 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1386,(R Z5872 u124 124),Z1386,Z1386⟩,⟨Z2302,Z7111,Z2302,Z2302⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z887,(R (R Z5126 u32 32) u96 96),Z887,Z887⟩,⟨(R u65 Z1694 65),(R (R Z6333 u80 80) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z7421 u52 52) u80 80),Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R (R Z5589 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z1971 u110 110),(R (R Z6698 u64 64) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2894,(R Z7785 u52 52),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4369 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5714 u103 103) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u110 110),(R Z6958 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4558,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6070,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2354,(R (R Z7168 u52 52) u110 110),Z2354,Z2354⟩,Z3378⟩,⟨⟨Z952,(R (R Z5243 u32 32) u96 96),Z952,Z952⟩,⟨Z1760,Z6418,Z1760,Z1760⟩,⟨(R u53 Z2722 53),(R (R Z7460 u64 64) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z5263 u103 103),Z966,Z966⟩,⟨Z1765,(R Z6442 u52 52),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R (R Z7477 u52 52) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3830,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨Z1981,(R Z6716 u80 80),Z1981,Z1981⟩,⟨Z2903,(R Z7806 u52 52),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z418 65),Z4382,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1315 90),(R Z5723 u103 103),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2191,(R Z6991 u64 64),Z2191,Z2191⟩,(R Z3075 u64 64)⟩,⟨⟨(R u79 Z640 79),Z4586,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1459,Z6106,Z1459,Z1459⟩,⟨Z2401,(R Z7190 u80 80),Z2401,Z2401⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R Z6518 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),Z7582,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1163,(R (R Z5613 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u112 Z2067 112),(R Z6787 u80 80),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2926 57),Z7834,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4438 u32 32) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1336 90),Z5760,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2226,(R Z7035 u64 64),Z2226,Z2226⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 Z746 79),(R (R Z4682 u114 114) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u78 Z1534 78),Z6186,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u79 Z2446 79),Z7238,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u117 Z1064 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R Z6568 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),Z7661,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4150,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1189,(R (R Z5631 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2123 121),(R Z6855 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z546,(R (R Z4464 u32 32) u96 96),Z546,Z546⟩,⟨Z1364,(R Z5814 u124 124),Z1364,Z1364⟩,⟨(R Z2264 u48 48),(R (R Z7080 u52 52) u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3246⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z5111,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u79 Z1595 79),(R Z6278 u110 110),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7289 u64 64) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3782,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5550,Z1103,Z1103⟩,⟨Z1942,(R Z6646 u52 52),Z1942,Z1942⟩,⟨(R u117 Z2834 117),(R Z7704 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4320 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R Z5654 u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2160,(R Z6902 u80 80),Z2160,Z2160⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z592 68),(R Z4518 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1391,Z5982,Z1391,Z1391⟩,⟨Z2316,(R Z7116 u52 52),Z2316,Z2316⟩,Z3337⟩,⟨⟨(R Z913 u114 114),(R Z5179 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1712,(R (R Z6346 u64 64) u80 80),Z1712,Z1712⟩,⟨Z2662,(R (R Z7430 u80 80) u110 110),Z2662,Z2662⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5290,Z970,Z970⟩,⟨Z1789,Z6470,Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3839,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1134,Z1134⟩,⟨Z1990,(R Z6733 u80 80),Z1990,Z1990⟩,⟨Z2907,(R (R Z7814 u64 64) u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),(R Z4410 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1320 90),(R (R Z5729 u103 103) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2198,(R Z7018 u110 110),Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z686 78),(R Z4600 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1472,Z6122,Z1472,Z1472⟩,⟨Z2418,(R (R Z7198 u80 80) u110 110),Z2418,Z2418⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z5456 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z6537,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z7596 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3880,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1169,(R (R Z5617 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u112 Z2073 112),(R (R Z6792 u64 64) u80 80),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2930 121),(R Z7841 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,(R (R (R Z4448 u32 32) u96 96) u114 114),Z493,Z493⟩,⟨(R u90 Z1340 90),(R (R Z5776 u114 114) u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2234,Z7041,Z2234,Z2234⟩,(R Z3207 u110 110)⟩,⟨⟨(R u79 Z750 79),Z4704,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z6206,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R u112 Z2497 112),(R Z7256 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3746,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,(R (R Z5513 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1907 117),Z6582,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R Z7674 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z334,(R Z4178 u124 124),Z334,Z334⟩,⟨(R Z1203 u32 32),(R (R (R Z5641 u32 32) u96 96) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2131,(R Z6873 u64 64),Z2131,Z2131⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z4468 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1373,(R Z5826 u114 114),Z1373,Z1373⟩,⟨(R u112 Z2273 112),Z7092,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3260⟩,⟨⟨(R u65 Z840 65),(R (R Z5118 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1599 79),(R Z6302 u80 80),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2582 u52 52),(R Z7342 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z5560 u114 114),Z1113,Z1113⟩,⟨Z1949,(R Z6666 u52 52),Z1949,Z1949⟩,⟨(R u117 Z2847 117),(R Z7758 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4338,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5666 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R Z6916 u64 64),Z2166,Z2166⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4534 u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1403,(R Z6014 u110 110),Z1403,Z1403⟩,⟨Z2321,(R Z7143 u52 52),Z2321,Z2321⟩,Z3353⟩,⟨⟨Z935,(R (R Z5235 u32 32) u96 96),Z935,Z935⟩,⟨Z1729,Z6378,Z1729,Z1729⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7437 u80 80),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z5431 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1814 u103 103),(R Z6489 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),(R Z7511 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1146,Z1146⟩,⟨Z2003,Z6742,Z2003,Z2003⟩,⟨Z2911,(R Z7821 u52 52),Z2911,Z2911⟩⟩,⟨⟨Z436,(R (R (R Z4428 u32 32) u96 96) u103 103),Z436,Z436⟩,⟨(R u90 Z1327 90),(R Z5745 u103 103),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2215,Z7024,Z2215,Z2215⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4616,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1497,Z6142,Z1497,Z1497⟩,⟨(R u112 Z2428 112),(R Z7213 u52 52),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),Z5472,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1859 68),Z6549,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z7617 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3884,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1176,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6822,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),(R (R (R Z7851 u52 52) u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4452 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1344,(R Z5786 u124 124),Z1344,Z1344⟩,⟨Z2238,(R Z7052 u64 64),Z2238,Z2238⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4724 u124 124),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1566,(R Z6226 u52 52),Z1566,Z1566⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z7275,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3753,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1087,Z1087⟩,⟨Z1924,Z6610,Z1924,Z1924⟩,⟨(R u53 Z2810 53),(R Z7681 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4202 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,(R (R Z5645 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2141,(R (R Z6883 u52 52) u64 64),Z2141,Z2141⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z563 4),Z4478,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,Z5837,Z1377,Z1377⟩,⟨(R Z2292 u124 124),Z7107,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u112 Z3293 112)⟩,⟨⟨Z859,(R (R Z5123 u32 32) u96 96),Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z6322 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R (R Z7397 u52 52) u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3805,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z5586,Z1118,Z1118⟩,⟨Z1963,(R Z6692 u110 110),Z1963,Z1963⟩,⟨(R Z2883 u64 64),(R Z7767 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4352,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5670,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2182,(R Z6943 u80 80),Z2182,Z2182⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4550 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6042 u80 80),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2345 u110 110),(R Z7157 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3373⟩,⟨⟨Z942,(R (R Z5239 u32 32) u96 96),Z942,Z942⟩,⟨Z1739,Z6406,Z1739,Z1739⟩,⟨(R Z2717 u124 124),(R (R Z7449 u80 80) u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6498,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R (R Z7562 u52 52) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,(R (R Z5608 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2040,(R Z6749 u80 80),Z2040,Z2040⟩,⟨(R u57 Z2918 57),(R (R Z7828 u52 52) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z4432 u32 32) u96 96),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u90 Z1331 90),(R Z5752 u103 103),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2221,(R Z7030 u64 64),Z2221,Z2221⟩,Z3177⟩,⟨⟨(R u79 Z742 79),(R Z4638 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1509,(R Z6162 u52 52),Z1509,Z1509⟩,⟨(R u112 (R u79 Z2434 79) 112),Z7230,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5478 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z6561 u52 52),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z7641 u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,Z3915,Z277,Z277⟩,⟨Z1180,(R (R Z5627 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2115 121),(R Z6827 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1355,Z5792,Z1355,Z1355⟩,⟨Z2242,(R Z7075 u80 80),Z2242,Z2242⟩,Z3237⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5071,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1590,Z6253,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7281 u52 52),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1097,(R Z5540 u103 103),Z1097,Z1097⟩,⟨Z1937,(R Z6626 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7687 u52 52) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4222,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,(R (R Z5649 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2154,Z6895,Z2154,Z2154⟩,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R u68 Z580 68),(R Z4492 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1387,Z5914,Z1387,Z1387⟩,⟨Z2304,Z7112,Z2304,Z2304⟩,Z3317⟩,⟨⟨(R Z888 u26 26),Z5136,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1698 65),(R (R Z6334 u80 80) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R (R Z7422 u64 64) u80 80),Z2648,Z2648⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R (R Z5590 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1972 u110 110),(R (R Z6700 u64 64) u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2895,(R Z7786 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4370 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5715 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z6964,Z2186,Z2186⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z631 78),(R Z4566 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z6078,Z1447,Z1447⟩,⟨Z2356,(R Z7170 u52 52),Z2356,Z2356⟩,Z3380⟩,⟨⟨Z954,(R (R (R Z5244 u32 32) u96 96) u124 124),Z954,Z954⟩,⟨(R Z1761 u114 114),Z6422,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2724 53),(R (R Z7466 u52 52) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31790 ok31790)
