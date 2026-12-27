import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s26382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 131948912263196) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 1022424877082640398) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 8191093043734633545754) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 102263507337244) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 1117019159478976542) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 1044959919931719728) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 8560118003799113007142) (lf 8121131061) (lf 8121131061))) (node (node (lf 151736094523416) (lf 1144013270459334708) (lf 151736094523416) (lf 151736094523416)) (node (lf 1107986675349635222) (lf 9150620987438333214772) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14967038159) (lf 6936696424625011425292) (lf 14967038159) (lf 14967038159)) (lf 141304224719037)) (node (node (lf 52229017165839) (lf 1144039658604183652) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161584323) (lf 927853679464792140) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 8560081961807954444302) (lf 66527500755045) (lf 66527500755045)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1144050653250650140) (lf 12550774955) (lf 12550774955)) (node (lf 14966972619) (lf 1022438071759241238) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 8191210137324945391642) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 113258757996574) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 131952938975276) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 1130524465366270012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 1153042462697816112) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 16644087928) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 1026922976333479994) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248788697) (lf 7231979437793722482700) (lf 17248788697) (lf 17248788697)) (lf 141304358887647)) (node (node (lf 10625473221738958618640) (lf 138546786844700) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217785703672605851654) (lf 1080977167783510094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 1153042460416114702) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 14362001438) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695889) (lf 140754333941786) (lf 1695889) (lf 1695889)) (node (lf 17248952497) (lf 7010591498306157215776) (lf 17248952497) (lf 17248952497))) (node (node (lf 927837190347636870) (lf 11543814188) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824099) (lf 131953073193006) (lf 12550824099) (lf 12550824099)) (node (lf 1777817) (lf 140754334285892) (lf 1777817) (lf 1777817)) (node (lf 13872496543863466164312) (lf 1153043563014766652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102264984453258) (lf 963883578881130574) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504365) (lf 126457662455886) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 7010438366023221690382) (lf 1859779) (lf 1859779)) (lf 1157564759124410608)) (node (node (lf 99517413499043) (lf 13825064988) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159881) (lf 1080990361923141722) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 7010483406417541988374) (lf 1941707) (lf 1941707)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3539325) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 113255738097694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832836819) (lf 140754333990944) (lf 14832836819) (lf 14832836819)) (node (lf 2007251) (lf 8191345248612301635616) (lf 2007251) (lf 2007251))) (node (node (lf 1319057) (lf 1026916381478387758) (lf 1319057) (lf 1319057)) (node (lf 1098981675520925860) (lf 12080332852) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1567303803656044572) (lf 6051171644292049518604) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 9445854497302006923448)) (node (node (lf 4093911069) (lf 1144031962022789206) (lf 4093911069) (lf 4093911069)) (node (lf 138551150198964) (lf 17046683738) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 6493974567954688507918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162383)) (node (node (lf 11745419427) (lf 1144026463994478620) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 1022407284762116108) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 8191246163922941165590) (lf 7315693613) (lf 7315693613)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 1035953265466703900) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 1022439170734014478) (lf 14832738445) (lf 14832738445)) (node (lf 7449927727) (lf 1153018271965249562) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 117656670355484) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1144046255204073502) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 1022424879901212728) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 7010591507102250238000) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256777027746147745798) (lf 13691314252) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119913) (lf 9372062981116543303732) (lf 66524279119913) (lf 66524279119913)) (node (lf 139652943757518) (lf 8560009903114404757516) (lf 139652943757518) (lf 139652943757518)) (lf 9445872513900345131228)) (node (node (lf 52228882915351) (lf 1135033558995271782) (lf 52228882915351) (lf 52228882915351)) (node (lf 8338874188302428700867) (lf 1117004865827717196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807456308923179341512744) (lf 1153022669206519822) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 927837185984806942) (lf 11745452171) (lf 11745452171)) (node (lf 13893165199) (lf 1130491477735243802) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 8191345245313766752282) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918828891648401540) (lf 9060433950) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961229026328744) (lf 8855355984270085161004) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 1130531062436134972) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 1153024871048380472) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 17046741118) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 113263388508236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248788641) (lf 1153025967607234572) (lf 17248788641) (lf 17248788641)) (lf 9445881521099733975230)) (node (node (lf 10805772432) (lf 1080958476085461020) (lf 10805772432) (lf 10805772432)) (node (lf 127008023109831) (lf 8855473096552094679118) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 5903651740395191353366) (lf 909421) (lf 909421)) (lf 3309873))) (node (node (node (lf 204817) (lf 3408249) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 16107044894) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915729) (lf 1022418281220735008) (lf 16174915729) (lf 16174915729)) (node (lf 958547) (lf 7969840204539308245024) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 963864887183458348) (lf 3288473615) (lf 3288473615)) (node (lf 4094107701) (lf 918829987535618094) (lf 4094107701) (lf 4094107701)) (node (lf 51133398212635) (lf 140754334302278) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 1153042463637340222) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102264984453258) (lf 1035941172919189582) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860077) (lf 139651802185806) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 8191029986742780477454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 15435874332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 1135043453861691482) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 8560009908611962896406) (lf 1958059) (lf 1958059)) (lf 3178821))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 1035945568885194782) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443482329) (lf 1022420480512458788) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 1153043561135718432) (lf 2023635) (lf 2023635))) (node (node (lf 221203) (lf 12080701492) (lf 221203) (lf 221203)) (node (lf 12819308695) (lf 138550545711156) (lf 12819308695) (lf 12819308695)) (node (lf 16980353229) (lf 6936651388628737638412) (lf 16980353229) (lf 16980353229)) (lf 1040507)) (node (node (lf 51131384602653) (lf 126452763508826) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576082975) (lf 138553766936676) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798886) (lf 7231844330904412749838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157)) (node (node (lf 1384489) (lf 1035941170838618140) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 846753702403866636) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 1153043560464629782) (lf 16175177957) (lf 16175177957)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 1144039658134208540) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 140754333843470) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 8191183115727181119514) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 138547391594524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 95669054717996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 855787289937690684) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 1153024870511509552) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 1089626) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 12482986042) (lf 12416622761) (lf 12416622761)) (node (lf 14967087265) (lf 1153011673955860492) (lf 14967087265) (lf 14967087265)) (lf 2089087)) (node (node (lf 34636696838159) (lf 112155286552604) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459221259681833026) (lf 9150621000632472748108) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136904835916005) (lf 8117423154432903200782) (lf 136904835916005) (lf 136904835916005)) (lf 3227943))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 33538124898341) (lf 1080962874132037662) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439694991) (lf 1130506870898262042) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419363505) (lf 1153049058291286042) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370651179753903570950) (lf 126452897726494) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 810743596478529582) (lf 1466419) (lf 1466419)) (node (lf 1549304248486395928) (lf 1130525565012131902) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783975) (lf 8117423179721670639676) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 963882479369502796) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 126457528238156) (lf 103916399648923) (lf 103916399648923)) (node (lf 2105505) (lf 1153042460281896972) (lf 2105505) (lf 2105505)) (lf 17249067261)) (node (node (lf 12013838499) (lf 1026919677798285340) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1080981565830021206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 7231817313704694988822) (lf 909387) (lf 909387)) (lf 3227961))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 927853678659469342) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1153024869437767712) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 1080958477495304236) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 1080959575597465646) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357895706) (lf 1130525567025397852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185305) (lf 1153049061109858372) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129505521691) (lf 117656804606038) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810909) (lf 136353804124246) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644037) (lf 6789095451536813932558) (lf 134705812644037) (lf 134705812644037)) (lf 3260681)) (node (node (lf 8412526040113757855876) (lf 17046683676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1777865) (lf 9298276032309361573990) (lf 1777865) (lf 1777865)) (node (lf 1663147) (lf 1153018271696814102) (lf 1663147) (lf 1663147)) (lf 3293509))) (node (node (node (lf 1646745) (lf 98964972404743) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1144031961552699422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134155184308434) (lf 140754334023716) (lf 134155184308434) (lf 134155184308434)) (node (lf 2056371) (lf 1153024869706203172) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 98965106933812) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 9371873829932193398836) (lf 12819259543) (lf 12819259543)) (node (lf 52232909938719) (lf 5903651734897633214476) (lf 52232909938719) (lf 52232909938719)) (lf 2089211)) (node (node (lf 18144022454295) (lf 138547391594586) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325103) (lf 138553901154406) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 1153009475066789902) (lf 128108608413863) (lf 128108608413863)) (lf 3326229)) (node (node (lf 7046766631) (lf 1144027563506122780) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 7010483408616565243930) (lf 16980484325) (lf 16980484325)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 1117024657037197340) (lf 3959791659) (lf 3959791659)) (node (lf 12322920488879339946054) (lf 1130506870629826582) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718439) (lf 8191201130125690634266) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797112474236461066) (lf 102263641554974) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 62125695688749) (lf 112161729380396) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 1130512370738184252) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 1153030368069730352) (lf 16443547829) (lf 16443547829))) (node (node (lf 270361) (lf 15436144742) (lf 270361) (lf 270361)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 2105567) (lf 7010609501709550452748) (lf 2105567) (lf 2105567)) (lf 14093884496544902398014)) (node (node (lf 86441664369572614550798358) (lf 125351036698652) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 8486466157483194499150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803273) (lf 8191246159524894654478) (lf 136905372803273) (lf 136905372803273)) (lf 3440941))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1135009369000722462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695949) (lf 1022438072027676698) (lf 1695949) (lf 1695949)) (node (lf 16175177905) (lf 8117360113933724549152) (lf 16175177905) (lf 16175177905))) (node (node (lf 783705509597364358) (lf 139647037456414) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 117659421818926) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 1022438074846249028) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 1153040264479834172) (lf 2023655) (lf 2023655))) (node (node (lf 50029725442059) (lf 1080976069681348684) (lf 50029725442059) (lf 50029725442059)) (node (lf 9224227824150620029082) (lf 139651667968076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811075) (lf 5903633721598635327502) (lf 811075) (lf 811075)) (lf 141304224751857)) (node (node (lf 55528894341157) (lf 102260621656092) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 9372081014206750490710) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 1153006177068728342) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1117004865827602462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 1022439171941974048) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 8560145022098342395936) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 11678048302) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 102266661453876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605901) (lf 140754334498910) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360920) (lf 1153043565162250332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537051025421) (lf 1080981567373705302) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 15435874394) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 8117261024846317568014) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195149)) (node (node (lf 10847144904496058220550) (lf 1026932871938015260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 1022399588180606988) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1153024868766679062) (lf 8389533805) (lf 8389533805)) (lf 3293511))) (node (node (node (lf 1006739467) (lf 95666437472284) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 138546787336222) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 1044959919260631078) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153049058962374692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3557007379) (lf 1080962875541815348) (lf 3557007379) (lf 3557007379)) (node (lf 16577257623) (lf 8486529193584326639668) (lf 16577257623) (lf 16577257623)) (node (lf 69825364418639) (lf 8559982881516640485388) (lf 69825364418639) (lf 69825364418639)) (lf 14020088513050675347516)) (node (node (lf 18144022421519) (lf 1080989263820882020) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044462) (lf 139654083887216) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 1153011674090078222) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395)) (node (node (lf 3825606697) (lf 1117010363385823260) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1130491476929937422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 8117288053041151606810) (lf 16980484269) (lf 16980484269)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 136347495645212) (lf 12416524455) (lf 12416524455)) (node (lf 14832738501) (lf 1022425976594284558) (lf 14832738501) (lf 14832738501)) (node (lf 7584210991) (lf 1153011674895384602) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 1089564) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1135033558256893982) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 140754334122032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 1153022670817132582) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 9298194940028278063156) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 17114587351) (lf 7010483400919983849484) (lf 17114587351) (lf 17114587351)) (lf 141304224653501)) (node (node (lf 52231030448159) (lf 1144039658738401380) (lf 52231030448159) (lf 52231030448159)) (node (lf 13624729795) (lf 9298086866831360507980) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1153018271159943182) (lf 66528037642343) (lf 66528037642343)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3506535) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 13893197967) (lf 1130525562327777302) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 1153025968546758682) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 117656670355486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833321) (lf 136350985551916) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 999902478013808700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 1153043562209460272) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 16643981319) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1080966172667232314) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832836769) (lf 8117423153333391573004) (lf 14832836769) (lf 14832836769)) (lf 141304358756543)) (node (node (lf 1297054836638056472) (lf 139646432690204) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 98531217821732469624815622) (lf 1117005965339344974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 8560289127390813863950) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211569))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 737310) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679561) (lf 1022407286104293408) (lf 1679561) (lf 1679561)) (node (lf 9445818464107210014896) (lf 8117396142730743578656) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 136351119769646) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1022438074980466758) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 1153049060572987452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403070090) (lf 963883579015348302) (lf 10403070090) (lf 10403070090)) (node (lf 33539064504349) (lf 131955220676686) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859747) (lf 7231799294908138962958) (lf 1859747) (lf 1859747)) (lf 3162371)) (node (node (lf 125905692565667) (lf 14362001436) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1117019159478976602) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7231844335302459260950) (lf 1941675) (lf 1941675)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3359103) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 1117005965339246622) (lf 1433647) (lf 1433647)) (node (lf 14564352197) (lf 1022408385884373028) (lf 14564352197) (lf 14564352197)) (node (lf 2007219) (lf 8560280130087163756576) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 1080959577006932014) (lf 1450129) (lf 1450129)) (node (lf 12819308723) (lf 125356405981236) (lf 12819308723) (lf 12819308723)) (node (lf 1810637) (lf 8117206980551277395980) (lf 1810637) (lf 1810637)) (lf 9445854496202495295672)) (node (node (lf 6241394717) (lf 1144031962157006934) (lf 6241394717) (lf 6241394717)) (node (lf 138551150198956) (lf 126459138850916) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 6789122473134578204686) (lf 1892455) (lf 1892455)) (lf 3211535)) (node (node (lf 15503515811) (lf 963883575726948380) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 1022408384273760268) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 8191345243114743496726) (lf 8389501005) (lf 8389501005)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3342685) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 1080989262411497500) (lf 15637749925) (lf 15637749925)) (node (lf 15906480269) (lf 1130525561790906382) (lf 15906480269) (lf 15906480269)) (node (lf 8523735119) (lf 6936804518712649908250) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 8926216220) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1135043453861691422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 1044959920468590648) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114405) (lf 8560118009296671146032) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777031044749778950) (lf 13825515598) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1405154423310975000) (lf 112162668904506) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967087321) (lf 1153009474932572172) (lf 14967087321) (lf 14967087321)) (lf 9445872513900345131196)) (node (node (lf 34636696870927) (lf 1135039056419192944) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 1144026463994593356) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 8117414147233648443406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 95663551791134) (lf 12550758563) (lf 12550758563)) (node (lf 16040845519) (lf 1022407285701640218) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171696) (lf 1153042461221421082) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1171471) (lf 125353251864606) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328720) (lf 1144008871808548908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 140750105632828) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 8191210153817619808312) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458905) (lf 17046683655) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 117661435084876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2105561) (lf 8117540246923703418892) (lf 2105561) (lf 2105561)) (lf 9445881521099197104318)) (node (node (lf 2617548835) (lf 1135001672419213340) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 9372062995410194464846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 6789095455934860443670) (lf 893027) (lf 893027)) (lf 3375413))) (node (node (node (lf 335889) (lf 3424633) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 16643981342) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974473) (lf 846764697520144416) (lf 1974473) (lf 1974473)) (node (lf 958515) (lf 8117414157129253093408) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 94566926204972) (lf 2214731789) (lf 2214731789)) (node (lf 3825639461) (lf 8486430111093989425198) (lf 3825639461) (lf 3825639461)) (node (lf 52232909905995) (lf 1044959922616074328) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775325369) (lf 1153043563148984382) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214830107) (lf 1080977169192976462) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860061) (lf 14362034262) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 8559964868217642598414) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 16107044892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646789) (lf 1144050653250650202) (lf 1646789) (lf 1646789)) (node (lf 1859787) (lf 1153009475603660822) (lf 1859787) (lf 1859787)) (lf 3195205))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 1080981565829988382) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449541) (lf 1022424878559035428) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 1153049058693939232) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 918833288956182580) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 139650057355316) (lf 16577454265) (lf 16577454265)) (node (lf 1826911) (lf 7010438364923710062604) (lf 1826911) (lf 1826911)) (lf 1007707)) (node (node (lf 4093878285) (lf 126452897726554) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705583) (lf 139653278580836) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 8117288046444081840142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227925)) (node (node (lf 2751782949) (lf 1080977167783411740) (lf 2751782949) (lf 2751782949)) (node (lf 927853687049044106) (lf 1022424876948422668) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980517101) (lf 6493974574551758274586) (lf 16980517101) (lf 16980517101)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1080990361923141660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 1130488178931875862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7010609509406131847194) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 94566925828126) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 783720899202629676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631447) (lf 882808887701962812) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072821) (lf 8560145030894435418160) (lf 2072821) (lf 2072821))) (node (node (lf 1253401) (lf 1106010) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 125356808634426) (lf 12416622745) (lf 12416622745)) (node (lf 1827033) (lf 6936768482219049484300) (lf 1827033) (lf 1827033)) (lf 69826438225983)) (node (node (lf 52228882882575) (lf 113254932398108) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758931139) (lf 9298194953222417596492) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803303) (lf 8191210130727875624974) (lf 136905372803303) (lf 136905372803303)) (lf 3309863))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 12482723870) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439662223) (lf 1130507970409906202) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194289) (lf 7010501426313609642016) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723237347941498886) (lf 136348368306206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 102266258800686) (lf 3959857203) (lf 3959857203)) (node (lf 1777879) (lf 1044959920871243838) (lf 1777879) (lf 1777879)) (node (lf 17114783959) (lf 1153025970828460092) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437673631771) (lf 112159112249420) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399583387) (lf 131955086458956) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153043565163249824) (lf 1153043559793541132) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 141304358969585)) (node (node (lf 11476983971) (lf 1035926877187244060) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1135024762163773526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 7305604289999667413014) (lf 909355) (lf 909355)) (lf 3277113))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 963882476215304222) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7231979448788838760480) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 1116987274514333740) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 1116988373153300526) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584816600607743361050) (lf 1044959922884509788) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956185273) (lf 1153042464174211142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378253) (lf 1026938371710943318) (lf 1946378253) (lf 1946378253)) (node (lf 68723570745373) (lf 138552827412566) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644005) (lf 6936669404126758780942) (lf 134705812644005) (lf 134705812644005)) (lf 3293449)) (node (node (lf 1368103) (lf 927853678659469340) (lf 1368103) (lf 1368103)) (node (lf 1908937) (lf 9372081032898448162936) (lf 1908937) (lf 1908937)) (node (lf 9224444023323630321834) (lf 7010591492808599076886) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342661))) (node (node (node (lf 1646761) (lf 1089543) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 126450683035678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154915823812) (lf 846767996055027750) (lf 134154915823812) (lf 134154915823812)) (node (lf 1859795) (lf 7969849213937586257956) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1026919680013271092) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 9298122882434240004148) (lf 12013854871) (lf 12013854871)) (node (lf 69825364451407) (lf 6936669403027247153164) (lf 69825364451407) (lf 69825364451407)) (lf 2056379)) (node (node (lf 18144022454287) (lf 138547525812314) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 139653412798566) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 6125057700878335901710) (lf 131407143297191) (lf 131407143297191)) (lf 3162391)) (node (node (lf 3288670245) (lf 117653784674332) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688525) (lf 1022399588314824718) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 7231844337501482516506) (lf 15906676941) (lf 15906676941)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 1135039055815114780) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339945998) (lf 1130507970141470742) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 8560136011600552755226) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121271134789642) (lf 1089566) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 62125695672337) (lf 117659287601196) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068439) (lf 972880880249536572) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007221) (lf 1153040263674527792) (lf 2007221) (lf 2007221))) (node (node (lf 466969) (lf 16107217008) (lf 466969) (lf 466969)) (node (lf 136901614280857) (lf 138550948364346) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826977) (lf 8117414146134136815628) (lf 1826977) (lf 1826977)) (lf 14093884496544365527102)) (node (node (lf 86441664369572614550798350) (lf 126450682544156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 1153030365788028942) (lf 136905372803241) (lf 136905372803241)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1144016568389681182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174932173) (lf 1130524463084568602) (lf 16174932173) (lf 16174932173)) (node (lf 17248952553) (lf 8191147090228696973344) (lf 17248952553) (lf 17248952553))) (node (node (lf 927820697673220230) (lf 783720902088310828) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1532083) (lf 11677679662) (lf 1532083) (lf 1532083)) (node (lf 16711885015) (lf 1022439174357893188) (lf 16711885015) (lf 16711885015)) (node (lf 2023639) (lf 8191345264005464424508) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 1117004866700378188) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 117661569302606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 6493929531958414721038) (lf 811043) (lf 811043)) (lf 17249050873)) (node (node (lf 10773132750418941878306) (lf 1080966172666970140) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7047028807) (lf 1035953265466703962) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 6493974572352735019030) (lf 1958125) (lf 1958125)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3441021) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 1135019264605519902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 1130525562998865952) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 1153025968949411872) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 918829990421299246) (lf 11879456909) (lf 11879456909)) (node (lf 1098981675520925874) (lf 112162266251316) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398229021) (lf 140753059471464) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812360888) (lf 1153049062720471132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 1117010364258517078) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 16107044954) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 8191048001141289992206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244301)) (node (node (lf 10847144907794593103878) (lf 1080976068271767580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107537483) (lf 1130488178260787212) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 8117423158830949711894) (lf 7584194637) (lf 7584194637)) (lf 3342663))) (node (node (node (lf 1812045835) (lf 95666571690012) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 139646433181726) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 140754334040102) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 6789194543922755797030) (lf 2007157) (lf 2007157))) (node (node (lf 1243022086335823890) (lf 1116991672560844852) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 855785096216887446) (lf 8855464075059188760628) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232641437727) (lf 1153006176397639692) (lf 52232641437727) (lf 52232641437727)) (lf 14020088513050675216444)) (node (node (lf 34636831121431) (lf 1117018060839911524) (lf 34636831121431) (lf 34636831121431)) (node (lf 4765294659) (lf 138555109113976) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1153012773601722382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408159)) (node (node (lf 7046832169) (lf 1135024762163740700) (lf 7046832169) (lf 7046832169)) (node (lf 12249124504285601153036) (lf 1022407284896333838) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906480301) (lf 8191075029336124031002) (lf 15906480301) (lf 15906480301)) (lf 3277145))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 138546787336220) (lf 15637749927) (lf 15637749927)) (node (lf 15906480325) (lf 1022438071222370318) (lf 15906480325) (lf 15906480325)) (node (lf 8523735143) (lf 8117360110635189665818) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 1105948) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 1144040757645852702) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 846777891659677752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 1153024869840420902) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256524826167014998022) (lf 12483354682) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989973884518550) (lf 9371981916323250487348) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17114587343) (lf 8117288045344570212364) (lf 17114587343) (lf 17114587343)) (lf 141304224522429)) (node (node (lf 17044242358287) (lf 1080990363332509798) (lf 17044242358287) (lf 17044242358287)) (node (lf 14161600707) (lf 9298122895628379537484) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 7010591488410552565774) (lf 66528037642341) (lf 66528037642341)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 11543085086) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 1044959918186889238) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 8191246166121964421146) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 117656804573214) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 138550008840236) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 1044938474623098940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1153049059767681072) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 16912523388) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1144016568389943354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105565) (lf 8191210129628363997196) (lf 2105565) (lf 2105565)) (lf 9445881521099734106334)) (node (node (lf 1297054836638056464) (lf 11543085084) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 118211393167559) (lf 1135020364117262414) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 1153043559927758862) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244337))) (node (node (node (lf 335879) (lf 3252619) (lf 335879) (lf 335879)) (node (lf 103915460059277) (lf 15301640222) (lf 103915460059277) (lf 103915460059277)) (node (lf 1974477) (lf 1022408385615937568) (lf 1974477) (lf 1974477)) (node (lf 974965) (lf 8191183119025716002848) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 918828890909671468) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711884953) (lf 1022439174492110918) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466033208) (lf 1153030369009254462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12483518610) (lf 113258623877198) (lf 12483518610) (lf 12483518610)) (node (lf 68723570860085) (lf 136353267253326) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 7305586271203111387150) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 125906229436579) (lf 737308) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 1144040757645852762) (lf 1646791) (lf 1646791)) (node (lf 1958115) (lf 8117288050842128351254) (lf 1958115) (lf 1958115)) (lf 3350935))) (node (node (node (lf 1384581) (lf 3383707) (lf 1384581) (lf 1384581)) (node (lf 26941189349415) (lf 1135020364117164062) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832787653) (lf 1022418281489170468) (lf 14832787653) (lf 14832787653)) (node (lf 2056439) (lf 1153042461624074272) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1116988374025961518) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 131953475846196) (lf 12416606359) (lf 12416606359)) (node (lf 2072797) (lf 1152999579327774732) (lf 2072797) (lf 2072797)) (lf 2056315)) (node (node (lf 33537319477261) (lf 125353251864666) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150149804) (lf 131956697071716) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731273252903) (lf 6936696425724523053070) (lf 57731273252903) (lf 57731273252903)) (lf 3260687)) (node (node (lf 15503581351) (lf 113255738097692) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 1022413881831981068) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1153042460952985622) (lf 8389500973) (lf 8389500973)) (lf 3359055)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 1117018059967332380) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1044959917650018318) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 7010591495007622332442) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 125353251864604) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 1144050653250650142) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 140752723574840) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 1153022671488221232) (lf 2040053) (lf 2040053))) (node (node (lf 14429659287) (lf 14362386518) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 113262180548666) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1827037) (lf 6936714439023520940044) (lf 1827037) (lf 1827037)) (lf 9445872513900345000124)) (node (node (lf 52228882915343) (lf 1135043454465704056) (lf 52228882915343) (lf 52228882915343)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807751488355205353373736) (lf 8191201123528620867598) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 1135002771930857502) (lf 12550758539) (lf 12550758539)) (node (lf 14966972559) (lf 1022418280818081818) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363561) (lf 8560289133987883630618) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43433863667727) (lf 125353386082334) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961229026295952) (lf 8855464070661142249516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1549287205854838808) (lf 140754334220348) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712130775) (lf 1153043562746331192) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942553) (lf 17046757502) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 13690945612) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777825) (lf 8191345237617185357836) (lf 1777825) (lf 1777825)) (lf 9408965512754617893054)) (node (node (lf 11208532131) (lf 11677319196) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9372081009808703979598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 6936669408524805292054) (lf 893003) (lf 893003)) (lf 3178809))) (node (node (node (lf 598033) (lf 3449251) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 16912449566) (lf 130304812916909) (lf 130304812916909)) (node (lf 1974417) (lf 1130506871300915232) (lf 1974417) (lf 1974417)) (node (lf 974947) (lf 8191201133424225517600) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1026915281966759980) (lf 3288473613) (lf 3288473613)) (node (lf 4094074917) (lf 9298086850338686091310) (lf 4094074917) (lf 4094074917)) (node (lf 104576584825608357357961290) (lf 140754334449752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283577) (lf 1153030369411907652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18143888236557) (lf 1144027563976278094) (lf 18143888236557) (lf 18143888236557)) (node (lf 33538661785629) (lf 125358687682646) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076771388835266596) (lf 1153003977508569102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211529)) (node (node (lf 8412526037914533249156) (lf 16643981340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1144052852273938522) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7010555464011580047382) (lf 1859755) (lf 1859755)) (lf 3227973))) (node (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 1117010363385823262) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269854691524) (lf 1044959919126413348) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056419) (lf 1153018272636338212) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 963869285229969460) (lf 10403111059) (lf 10403111059)) (node (lf 12416508055) (lf 8486430114392524308532) (lf 12416508055) (lf 12416508055)) (node (lf 52232909938767) (lf 8117243009348296425484) (lf 52232909938767) (lf 52232909938767)) (lf 1007675)) (node (node (lf 6241361933) (lf 131950321729626) (lf 6241361933) (lf 6241361933)) (node (lf 69823216705567) (lf 131956831289446) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777095) (lf 8191075022739054264334) (lf 131407277777095) (lf 131407277777095)) (lf 3277077)) (node (node (lf 3288670247) (lf 1117005965339246620) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1022425976460066828) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 6789122479731647971354) (lf 16175177933) (lf 16175177933)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1117019159478976540) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1022405086409916438) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 7969840201240773361690) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217805837) (lf 94567060045854) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1022424880169648188) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 1153025970023153712) (lf 16980549813) (lf 16980549813))) (node (node (lf 204823) (lf 15301910628) (lf 204823) (lf 204823)) (node (lf 16711622837) (lf 126456320278586) (lf 16711622837) (lf 16711622837)) (node (lf 17248805081) (lf 8117360102938608271372) (lf 17248805081) (lf 17248805081)) (lf 14093884496544902529118)) (node (node (lf 52231030431767) (lf 117653515780124) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369543875) (lf 9298276018015710412876) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404841) (lf 1153025967741452302) (lf 132506789404841) (lf 132506789404841)) (lf 3326247))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 927843783054671902) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491791) (lf 1022424877887946778) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303419347177) (lf 1153011675298037792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113811198713999) (lf 136348502523934) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482931) (lf 112161863598126) (lf 1482931) (lf 1482931)) (node (lf 14564384969) (lf 1022425980218163268) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 1153029269363392572) (lf 2089207) (lf 2089207))) (node (node (lf 50029859676187) (lf 1026932874152804428) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276699) (lf 136353133035596) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 1153049057351761932) (lf 827491) (lf 827491)) (lf 17249067257)) (node (node (lf 8338730055520019054755) (lf 1080962874132037660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1144031961552732246) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 8117261029244364079126) (lf 811051) (lf 811051)) (lf 3309881))) (node (node (node (lf 9740205152083657228294) (lf 3375485) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 130304812884109) (lf 112156226453534) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107586627) (lf 1022438072430329888) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 8117423164328507850784) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 810743599364210734) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 9298276001523035996206) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825607806998102042) (lf 140754334482524) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956054201) (lf 1153043563685855302) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4093878299) (lf 1035945570965700694) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474179749) (lf 7010456380421731205134) (lf 128108474179749) (lf 128108474179749)) (lf 3326217)) (node (node (lf 10846892702916925472774) (lf 963882476215304220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 138001326563388) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 8191183113528157863958) (lf 1941613) (lf 1941613)) (lf 3162439))) (node (node (node (lf 7379454317793767374980) (lf 8925724700) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 131948912263198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134155184259268) (lf 1130506871703568422) (lf 134155184259268) (lf 134155184259268)) (node (lf 1859763) (lf 8191210142822503530532) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1026919677798285319) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 9371909858729212428340) (lf 12819161239) (lf 12819161239)) (node (lf 52232909873183) (lf 8117261023746805940236) (lf 52232909873183) (lf 52232909873183)) (lf 2072701)) (node (node (lf 34636831121435) (lf 139647037456474) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 136355548954736) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 7305649321597894688782) (lf 135805189808295) (lf 135805189808295)) (lf 3211543)) (node (node (lf 3825541157) (lf 1035945568885194780) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 1130488178395004942) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 7305631313796454940698) (lf 15906676909) (lf 15906676909)) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1144046255204073500) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 1022424877619511318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 1153024869035114522) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121271134814221) (lf 1105950) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11215841098488869093392) (lf 11543461932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 990895278759051324) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 8191345257408394657840) (lf 8523817079) (lf 8523817079))) (node (node (lf 729113) (lf 16107044871) (lf 729113) (lf 729113)) (node (lf 1116994424494424216) (lf 139650460008506) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17248805025) (lf 8191201122429109239820) (lf 17248805025) (lf 17248805025)) (lf 115457101795695841518534718)) (node (node (lf 1318945) (lf 131948911771676) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 9371909873022863589454) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 1153040261392826382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 13690830878) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695945) (lf 1130525562596212762) (lf 1695945) (lf 1695945)) (node (lf 141303419314353) (lf 1153018272367902752) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7600842263877932630150) (lf 810742499852582956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 125356003328046) (lf 1466531) (lf 1466531)) (node (lf 1777865) (lf 1044959921273897028) (lf 1777865) (lf 1777865)) (node (lf 2039929) (lf 8560280145480326545468) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 1135019265209892940) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 13825163342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 6789077437138304417806) (lf 1876195) (lf 1876195)) (lf 17249050865)) (node (node (lf 10773348923201055662114) (lf 1144016568389681180) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5973286981) (lf 1080989262411497562) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 6789122477532624715798) (lf 1941731) (lf 1941731)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3473789) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 1144026463994478622) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 1044959918857977888) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 1153030366995988512) (lf 2056437) (lf 2056437))) (node (node (lf 1187981) (lf 963865986829303854) (lf 1187981) (lf 1187981)) (node (lf 1098979476296319140) (lf 113261777895476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605853) (lf 140754334580840) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812229816) (lf 1153049062854688862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51131384569883) (lf 1135024762768031830) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916332548268) (lf 16643981402) (lf 103916332548268) (lf 103916332548268)) (node (lf 8707908163813707907236) (lf 1153006176531857422) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260685)) (node (node (lf 11745435815) (lf 1117004865827602460) (lf 11745435815) (lf 11745435815)) (node (lf 6107553867) (lf 1022405085738827788) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 8191210135125922136086) (lf 7584194605) (lf 7584194605)) (lf 3375437))) (node (node (node (lf 1812062219) (lf 98964972404764) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 1035953265466703902) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 846773493613166640) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389599349) (lf 8560081975002093977638) (lf 8389599349) (lf 8389599349))) (node (node (lf 151734483877906) (lf 1116991671687872519) (lf 151734483877906) (lf 151734483877906)) (node (lf 1107989974287270054) (lf 9150611980239078457396) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364418591) (lf 6051252709085342334988) (lf 69825364418591) (lf 69825364418591)) (lf 14020088513050138345532)) (node (node (lf 52229017165847) (lf 1117018059967332359) (lf 52229017165847) (lf 52229017165847)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 7010555459613533536270) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 7046897705) (lf 1144031961552699420) (lf 7046897705) (lf 7046897705)) (node (lf 13758980293) (lf 846754801915494414) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 8560009910810986151962) (lf 7584211047) (lf 7584211047)) (lf 3342681))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 139646433181724) (lf 11879653541) (lf 11879653541)) (node (lf 13758931085) (lf 1130524462279262222) (lf 13758931085) (lf 13758931085)) (node (lf 7449927759) (lf 8191147086930162090010) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 112159112134684) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 1135039055815114782) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 1022420481854636088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 1153025969352065062) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 13691297868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 9150666023434607001652) (lf 1515577) (lf 1515577)) (node (lf 140202699579599) (lf 8191075021639542636556) (lf 140202699579599) (lf 140202699579599)) (lf 139104664395965)) (node (node (lf 34636696870935) (lf 1135033558861054054) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161633475) (lf 1080976068271882316) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 8191183109130111352846) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 11677319198) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 140754333909014) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171752) (lf 1153030366593335322) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918828891447050372) (lf 8926216222) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 797232803100295312) (lf 139649520484396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061472918) (lf 1044959920737026108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 8191201146618365050936) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 16912539772) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 9298276008120105762874) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810593) (lf 8560145011103226118156) (lf 1810593) (lf 1810593)) (lf 9445881521099734106302)) (node (node (lf 1297054836503805968) (lf 1035922479140667420) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 127008023044291) (lf 1144027563506221134) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 1153049057485979662) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260721))) (node (node (node (lf 598023) (lf 3375481) (lf 598023) (lf 598023)) (node (lf 103915728511141) (lf 15435874334) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679505) (lf 1022413883174158368) (lf 1679505) (lf 1679505)) (node (lf 958563) (lf 7010609512704666730528) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 927836090164428844) (lf 2214731791) (lf 2214731791)) (node (lf 33538661834789) (lf 139649654702126) (lf 33538661834789) (lf 33538661834789)) (node (lf 52233044189211) (lf 1044959921408114758) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956299961) (lf 1153040264614051902) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12483518602) (lf 1026933973664432206) (lf 12483518602) (lf 12483518602)) (node (lf 33539064438813) (lf 138552290541646) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731139018789) (lf 8117243010447808053262) (lf 57731139018789) (lf 57731139018789)) (lf 3416479)) (node (node (lf 125906229502117) (lf 15301640220) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 1144046255204073562) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 8191075027137100775446) (lf 2056431) (lf 2056431)) (lf 3547567))) (node (node (node (lf 1646725) (lf 3408255) (lf 1646725) (lf 1646725)) (node (lf 34637904994347) (lf 1144027563506122782) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832836805) (lf 846766896543399972) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 8560289137286418513952) (lf 2023651) (lf 2023651))) (node (node (lf 188435) (lf 12080685108) (lf 188435) (lf 188435)) (node (lf 12819308711) (lf 136351522422836) (lf 12819308711) (lf 12819308711)) (node (lf 16980353229) (lf 5903633720499123699724) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 51129505521677) (lf 125353386082394) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 7010483402019495477262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 1026933971449659420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1022418279878557708) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 8560289131788860375062) (lf 7315497005) (lf 7315497005)) (lf 3408207)))) (node (node (node (node (lf 9518817198302440800262) (lf 3514795) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 15637815465) (lf 1135032458745249820) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 140752723230734) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 8117396139432208695322) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 136348368306204) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 1144052852273938462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 140754334187576) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 8117414165925346115632) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 14362402902) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058262794264) (lf 117660227125306) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17248805085) (lf 7010501415318493364236) (lf 17248805085) (lf 17248805085)) (lf 9335178535360133824700)) (node (node (lf 52231030431771) (lf 245788) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459208065542299714) (lf 9150611993433217990732) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 132506789404901) (lf 1153024868229808142) (lf 132506789404901) (lf 132506789404901)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3539307) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 12080021534) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 846761398985261082) (lf 16040714383) (lf 16040714383)) (node (lf 17248952559) (lf 1153043560733065242) (lf 17248952559) (lf 17248952559))) (node (node (lf 81604190059559036492267526) (lf 126452763508766) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1080961228892078224) (lf 98967723868206) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691900403601495359512) (lf 1022424880303865918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040055) (lf 1153049060304551992) (lf 2040055) (lf 2040055))) (node (node (lf 14564139161) (lf 927853682350473292) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 125358016593996) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248755873) (lf 8560280119092047478796) (lf 17248755873) (lf 17248755873)) (lf 141304359002361)) (node (node (lf 11476967587) (lf 12080021532) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1026938369496268886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 7010456384819777716246) (lf 892971) (lf 892971)) (lf 3211577))) (node (node (node (lf 335897) (lf 3473785) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 17046683678) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080977173958426768) (lf 1022421579755667488) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974931) (lf 8560136014899087638560) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1035922481221517356) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 1026916379263713326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608357357961242) (lf 1022439175968505948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 1153043563551637572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537319477275) (lf 117656670388310) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810925) (lf 131955757547606) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132933) (lf 5903651735997144842254) (lf 130307766132933) (lf 130307766132933)) (lf 3227913)) (node (node (lf 8412526040113556504708) (lf 16912449564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 9298240003512342544486) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 8191147084731138834454) (lf 2056363) (lf 2056363)) (lf 3260741))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 1135024762163740702) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960776290500) (lf 140752723410980) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056403) (lf 8191201135623248773156) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 98964972716084) (lf 12013723795) (lf 12013723795)) (node (lf 16577405079) (lf 9298086853637220974644) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451415) (lf 1153003977374351372) (lf 69825364451415) (lf 69825364451415)) (lf 2072827)) (node (node (lf 6241624093) (lf 136348368306266) (lf 6241624093) (lf 6241624093)) (node (lf 69823216607263) (lf 136354877866086) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407277777063) (lf 8560009904213916385294) (lf 131407277777063) (lf 131407277777063)) (lf 3293461)) (node (node (lf 3825541159) (lf 1135020364117164060) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688581) (lf 1022438071088152588) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177901) (lf 6936696432321592819738) (lf 16175177901) (lf 16175177901)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 1135033558256893980) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 846759199962005526) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 8117414153830718210074) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997286160605194) (lf 95666571690014) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941189365801) (lf 102266124582956) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653068487) (lf 891816086956720188) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007269) (lf 1153029268558086192) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 15436128358) (lf 5972893719) (lf 5972893719)) (node (lf 16711622825) (lf 131953878499386) (lf 16711622825) (lf 16711622825)) (node (lf 14967054497) (lf 1153018271025725452) (lf 14967054497) (lf 14967054497)) (lf 14093884496544902529086)) (node (node (lf 52231030431759) (lf 6040043548) (lf 52231030431759) (lf 52231030431759)) (node (lf 15369609413) (lf 9372081008709192351820) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803301) (lf 1153029266276384782) (lf 136905372803301) (lf 136905372803301)) (lf 3375405))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 102260621656094) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092016033906830) (lf 1022425977399590938) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 7010555469509138186272) (lf 17248952557) (lf 17248952557))) (node (node (lf 113811198697611) (lf 139646903238686) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 113261375242286) (lf 12550840499) (lf 12550840499)) (node (lf 16711885015) (lf 1022435875822960708) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 1153030368875036732) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397643) (lf 1035940073407561804) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029098) (lf 138552156323916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843875) (lf 5682272792713718054926) (lf 843875) (lf 843875)) (lf 17249067249)) (node (node (lf 1351717) (lf 12482723868) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9298276023513268551766) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8191048005539336503318) (lf 614443) (lf 614443)) (lf 3326265))) (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 1080976068271767582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586579) (lf 1130524463487221792) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 8191210140623480274976) (lf 679987) (lf 679987))) (node (node (lf 1187983) (lf 11678031918) (lf 1187983) (lf 1187983)) (node (lf 846777897163571364) (lf 9372080992216517935150) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1810525) (lf 1044959923018727518) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 1153043564893814872) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6241361947) (lf 1080981567239487574) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021045) (lf 15301640282) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497435301) (lf 7231817309306648477710) (lf 130307497435301) (lf 130307497435301)) (lf 3178765)) (node (node (lf 88859811084653856798556166) (lf 112156226453532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 8191201127926667378710) (lf 7584194661) (lf 7584194661)) (lf 3260743))) (node (node (node (lf 1138699) (lf 94566925828124) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 136347495645214) (lf 97318524510351) (lf 97318524510351)) (node (lf 134155184308420) (lf 1022424878693253158) (lf 134155184308420) (lf 134155184308420)) (node (lf 1728691) (lf 1153043561404153892) (lf 1728691) (lf 1728691))) (node (node (lf 945853788618670227) (lf 1035926879268028468) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16577454231) (lf 1135006070466101300) (lf 16577454231) (lf 16577454231)) (node (lf 69825364451359) (lf 8191048000041778364428) (lf 69825364451359) (lf 69825364451359)) (lf 14020088513050675347548)) (node (node (lf 52229017165851) (lf 1035953267547095140) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 8560027918612425900046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277079)) (node (node (lf 7046766629) (lf 1080981565829988380) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285601153092) (lf 1022405085873045518) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980484301) (lf 7969714100451206758426) (lf 16980484301) (lf 16980484301)) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1135043453861691420) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 1022425977131155478) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 8117423161029972967450) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835723) (lf 113258623778846) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526737) (lf 125355869110316) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798002144061571270) (lf 1022438074309378108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8560280138883256778800) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 16107233392) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 9150503897146556252218) (lf 1531963) (lf 1531963)) (node (lf 1810649) (lf 1153024868095590412) (lf 1810649) (lf 1810649)) (lf 141304358953183)) (node (node (lf 10625473221738958618640) (lf 136347495153692) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98530627489893313900199942) (lf 1026933971449757774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063144) (lf 8191345238716696985614) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359023))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 13825064990) (lf 103915728511147) (lf 103915728511147)) (node (lf 1974479) (lf 1044959918455324698) (lf 1974479) (lf 1974479)) (node (lf 16175145137) (lf 6936804522011184791584) (lf 16175145137) (lf 16175145137))) (node (node (lf 927837190414786694) (lf 810742494416699399) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466515) (lf 126455514972206) (lf 1466515) (lf 1466515)) (node (lf 2040025) (lf 140752723673156) (lf 2040025) (lf 2040025)) (node (lf 66527500640313) (lf 1153042463503122492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590831888008332066826) (lf 1144026464598868044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 125358150811726) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 6936651389728249266190) (lf 1892579) (lf 1892579)) (lf 17249018097)) (node (node (lf 10773348927599102173218) (lf 13690830876) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7047028805) (lf 1144039658134208602) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 6936696430122569564182) (lf 2056429) (lf 2056429)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3506557) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 963883575726948382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 140752723378208) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1153040262600785952) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 95666437832750) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675319574692) (lf 117659824472116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718491165) (lf 5903597691702104670220) (lf 68725718491165) (lf 68725718491165)) (lf 9187586568371679461560)) (node (node (lf 2214830093) (lf 1135024762902249558) (lf 2214830093) (lf 2214830093)) (node (lf 1135011022429913260) (lf 16912449626) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003056068993060733092) (lf 6051252710184853962766) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293453)) (node (node (lf 15503532199) (lf 1135019264605519900) (lf 15503532199) (lf 15503532199)) (node (lf 6107521091) (lf 1130491476795719692) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 1153025968278323222) (lf 8389501029) (lf 8389501029)) (lf 3391821))) (node (node (node (lf 9597722763) (lf 98965106622492) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 1117018059967332382) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1022424879364341808) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 1153018272770555942) (lf 8121131109) (lf 8121131109))) (node (node (lf 151736094490642) (lf 1135006071070359604) (lf 151736094490642) (lf 151736094490642)) (node (lf 1107989974287270038) (lf 8855473082258443518004) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364353055) (lf 6493974566855176880140) (lf 69825364353055) (lf 69825364353055)) (lf 114852565098911132447113276)) (node (node (lf 34636831121423) (lf 1135032459349426276) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624713411) (lf 139654889193596) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 8191147080333092323342) (lf 62129454243941) (lf 62129454243941)) (lf 3178785)) (node (node (lf 11342766245) (lf 126450683035676) (lf 11342766245) (lf 11342766245)) (node (lf 13758980237) (lf 1130507969604599822) (lf 13758980237) (lf 13758980237)) (node (lf 8523751535) (lf 1153009475872096282) (lf 8523751535) (lf 8523751535)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p26382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ce5b4866d0cca171c379865d03e60c6c4b385970c86156436d855b041a038c0188075092e01042bc8927120a246463a8349068a230c0e388e898eb32a463a856519312da6332865d0b322c4e1e886d895c7038403a496783e632b44b386f31625259e5b4834b138d0c6e0f986710de619743c38597195a0c6c64782db05922b8a18dc59716d2165c18d47878cca197436c812f0db50c6e18d8345162507ce0f986650cba12fc36e475192ce259403a458d9e461d320f9c58d1fd61d440f9863f190507ce0f681f318f631c416a82e08ea3163436b85991fd61af43c3875118c2149c7a7c66f0cba11c23a8cc83019e3334090866f0cba11cc0188ccd088a0e641be8cc900720ee43a8498380aa3d3c3fd47878c7e1632152c2a500e91d4602a875110621fec258458d9fd619942e3865d0c4a1af432186d9041a038c1e8812f19ba260c117824718e207dc7f7858d104a214c3c381bd035631ec48a84969fdf0eec1df8cc919820104018807493071bcc1b149819302260c03a4feb8cda171c379865d0b2e3fac321855b048e0d7a7f6c12f00e9051e25b84a2828b051c00f8144973713cc5cd4feb8cda199434785970db60b542ad4fe985423f9e30b828e9fc70c9c7f184d488ef0c1417e80ed024e0442237c46f0cc211da7f2c38506fa11b27ccc6f10c423e627f1c7c30f8e20227b8c6f10d6218643934f5b8dde3d6a3f8c84d0fe120a62dc86271ee220a2415c6010b7220ac20c47ed901e1fb27f0cecf0a8e39da78cc6ed0276136c78c4fdf8f8e1f0a410c83b10413f761d485769fb7218c3dc87178dd21c5c32883229fb33c4442a4fd78c520a5414547e590ca1f927afc5371ebd3f5635186050e293f4e06a80ba9fa30e742b34f7f9f5a3dfa7e7c20d06393f361e780748ef321443bc4fcb8f0a3f267a780549f8f1e0c3d8c8450f6120ae41588590fcd1ed640687b4890b114c2424fb789663eda7e2c6f306ea1caa3ffc5ff0ffd3f0e3a587149f8317fc38a4fbf905a16e27aec6130e49215e35987248e8f1d1c42b474b89ba1bac43188670e961d1c42a88011eba16b437e4f6d8dd60f6c2f18f6c9f7b1d2c42a86f89f77089c2e94fb98de6089c1ba86210e5a19ac19e47ff8dd63eb43ff8f7e9f6f11642514fb58cc619dc23847ff8ffe1c543a5864510aa1bda7d9c8650ffd3dfe37584d1099e16c47bf471b8dd21c6a7d8c3a91dbd3ebe305871a9f5b1b9c43188670e961d1c42a88011f593bc63798ef09f5b134426785ad0c921bda7d5c0ed02853ea634984708557116c22e802a85530aac03582a89f4f1bcc1b9859e9f4b1bcc1b9872c894f12cc250c4a70cd212827d1c6150ba50f9e1f483e700553e8637486f71f3f3d947cec6e90d46181438b456b8a6e15aa7cdc53f0c360ea435b857a9f330dd43934f9786ee1c9a7cac20503fe156a7c9c53f0a86079a7c8c74b105216e27c7c6ff100f16e442a886510511d263a488069f1b178c26c8f8b89e61ba47c486f710aa1d2c3ff88631e0d3e2627983dd0c161ba432286490e2a3c3c2664f8790b220021f1c3e507c600aa787cf0f10013e160138142870f023c1c380f500553e0e1ac85f904b13e067b188689eff193c38a4f7d8a82150c0154f7b8de60aec19e4f798d4a13e438a47e190761f821fdc5dd07b202541fd4f778c523dd642b885910693dce77188329ee321944194f6f8bf63cda7b6c8670e8e2004431874b10aa136437b864909993dae2ff8f698dd21c5a7b3ce5b02be34a27b2cf5510c53d8e426881e9ec3085c14c82709dcf3b9c2dc4f5f873a15aa7aec6eb09ba133432486fa8e2b1ba438a4f5b89ca1a4c3844f59899a1f761fd87ff10ca1f727abc7ff1eab219442a47a190761e827a9c0c1017e007c03481109ea30c3c02a87b31e9f20c43a84f4d857e19e407882fe9e970df41d642e1805e07fc0d681cc85af0b5c33182e09e931da47a3c8530f013d1615b83369e871aec0884f41856a0bfa76fc6b91dbd3cfe1e28427089d3cf60d681cb03921a6416d4f3b835a072a79cc69b05b53cde37982210ba53cd630d83e10ba5125e01f820300e9124624b84910cf13cce09581a89e6301041e480749e5f03d40a14f2d8a7e1bc435886789e5709440504f298142028c2fd82589e4f0cbc0a04f2581b206a231dc3d30da618ec2d240a1805a0282791c8530f0d0c6e18d859715c51f5642887d49e43110c03a4f1f8dce3c7426883250ffe192c3a588550dfd3c7637387b90f821d2c3a48855100e133c26886490b5a1bfa78dc369015a066a78cc3290cae134a78bc6ef0be21a443854f1587a601d22d5c5ab0dfe21543a587b9107e0c8c2da86588b5716ac2d786590646210c42687bc9e2712fc2994f1190ca1ee2787c74710cd3bd62f38ef49ddf14d434385e11ddd3c3615b82de9e1714f42ac4f098d7619e2783c6e90c160f7438a864f09993c16374836d02660d1c10c83269e0704f41954f01857619e277fc1c71dfb14f41cb85609df71a142f2834f0df13be637982bb066d3bde43387bb90b21eea77ac09504793bce15983229de30aec11383369ddf06e42a64eed879e1692775c6e90ffe20043a5874710aa219c37b85a90e293ba62dc88671dcf21644154ee58dd604f41934ee390ca218a770c6930e1d3b7e29f861d03ca15ea2cfc6b50e5916762ce80730b3d) (q (ReplayFast.packedGroup 6 0xe6219bc6f3066d0ce6379833886771bcc19d4efb8dce3bea2aec53d0ab9158629e85608e1f1bbc387470b8dde1c2a384c6ef0e113fee01d8ffa803b00bc00e45598bd215627fac5ef1fe93e4e01f8f928e871d0c00750098172022404585d2a0072ddc5628299154940061d78541070a19e22e5c67901ee17342e580911ef93fee06b84231ff53ffe32f86670db13fee04580ba9ff3089c1b8828e9fef00ec01f828c87df14fc0f283ee9fbb1a2c2cb86d89fb717840dc82389f7b1ab430a853f0b263f727a8c04109413bce2a185cd039a096a743cd9504d63a1a6f9c3191be5394e356868d1c6b12dc36e496780460fa44b34cc988b211ca371c68d19911b86370865b0dc5348e691815f1ca933d60a5815f19e938ce09481270db9380e482802501da079c1824df3862e01d26e1c16302be34b200ec05d003a07326b4cd0302da39526afcd691b8606146f94d219bf237140c28d6a9a23006400d81429a1f1a345894ce18dce3ef2439c68304360dac4394cdd89ae20b2439c60d10c71b9c729482d80621bea3dcc6830bbe1be637386f88c13088412d405780ae18223ccc6a91fe1015e02b8ff5124a00c42ac802f05862454460834f03721e647fd479b90761e6a3d5ce7105963aa23ccc057044e0b0c7fa81f31ff11bee25f846e80af015c304cd7511cd153637386fa87e7086c77943ef8b261aac7f740579c66015a11fc23f0ba5015e018855900ae2452167cd0b02a637fa02bc6af124a0b0c030806503e60b3c15383f300ae0d7c01788c1069e06e4738405780c2019415385df0a6a1a1416182bb07de24a4460834f0372235c48b860d042e1a8c02b83671fee1724321857d0a96204440a8865109a206c3cc856904d208e202bc5df0dce245c35188d70c1a019402b801503ce14d403080110172226c2a6857d0a96204443288630c121c722a6c91700ae005c01780670c86185448583ad015a357a1f9c5930c22190a1f7c3731fe10b3e49281f307de0fcc167854d11ae0dac481454d8bbe14d434286e7005a00c446b89030c1a0d1410d82b306461ee43df88651076204442a882d1ffe1532167c1f30d5e343c0f9892507de0fcc2ef85350d0a1b9c030801100ae1af41b3887311ae240c1a2821b056602e41918ce10f72219440887ab0a9a152c16783bf023607f47a843f38d5e00b4017822104be0fcc68788d711063d5466e4d0f9fe224a266ec02d005e343a1f9c0610022015c19780b907e5182627b891087e700b40178e351af234448018e0287df24942ef85350d5e1a14373802d006207cc3048ff11252235c3068cdd12060d1410d82b306d60c8c3dc87bf10ca20ec42a882d0dfe16e426b83d70826241c1f983ef1a413376016802f0442096c441863f11ae33747aac36f1135396622984ef099d394e37c8f551fb51fae41d87ea9a4f13bc38a4cdd805a33742a38d2702be396266ec02d0062394c0af8d208c1333742c9891719ba15f41b389250bbe14d434286e7005a00c446b86092012240c1a2821b056640041915009805a00bc110863f04b5401e8028d0102a637ba802c14b02be33ca7decfbd0f71400e0a9817310e940063dc87bf10ca20ec4088855105a15247ffc6ff0b72135c1f783d70826241a7cfc6e71f3e1be27fec68d1e8d38ce03180610351343e719815f1a1d3fee1af8e709ff30aec1b88ff786ca0cda7fac02d005e0a8410e825a9fe7205442687989aeb1a3c6ba4d778cee11ca6bac02f056a35d23cfc8650f3d35d618a82dc9ae706e46344c7983d631e266ec68d19b9357e6b98d770aca35d25cdc0551736027267ec06100ca0a9a670ccfd005a00bc67080cb1abd33f6016802f19f93fc6309872699fb031c0628cfc9fdf18442bc4feb89761b627a3c4bf0db1337625f86af0db1156629e8558903f207c42687e88cbb0aec17e45598d16165c2ac41f38cba07ca666c4b7093d1976018866f0cba332240bc83b102d332625f847299831bc4379827d06f132a630285668e9f21143a780549933289c1b58a328b1b01542c681ba991f0b841804c7b8d06177c29a82dd05b606dc19f854b0df2309e40a884d10b51fe642287f909612da6093807484f309e40f348418fea1dce4288772898b2164420865883e707cc5b4844d0989237646e8a97068a2a5246ec349069e2b62262c6650cba131436e863f0b36237418c807491bb3334641866f0cca173c2e3803d007600fc0208c27182231ec1468cc9094a09ac23f88dc98eb1fdc3b4c8530ed131c63de81a697371b943a649898f06069a262c44d0dae166c2628075007e00f4332867106011d667a3875892cf0ebc21b4905807a00fc18248e98d0e210e42688430cb12366226807491871dfc3b0c8510ec11ef63fc88450f051e1e3c38b9b17651e1e27784f917491b964298758899704b406f8074863700f401f830083e707cc5b4866d0cca171c32e86430db61e1c10680e306361b9403a8497008215e4265898886370c6c372c02f00623374638854719810c6e34185df01c6197433286db0f0e14d418d44cb99ba31ec2b28cc88637171c3368665092e15e4106807500821bcc482891906360a84461834918ea0c541af431b8de224b4351860512261bcc48286e511b20dac10d831511d20d1415983230f7e1ef43e1883b109a1f1c416884310de16e432c84cb0e39) (ReplayFast.packedGroup 6 0x4092864c6b506e61c9a863c5c906793b9610d8ee4a1371394285850f16ee135c27189cb166604d42f183db09a21d2442f903f15ca42d484d8b74a16b1a6c35790b4a18b1a7485050c38d3619e285ec8090e923f7c43690bca183186c35b83a90aed1a1e0dc86870a9542fe1b78718a17b0db438d87190b66194419550bb86de42da85cc34507e542de306871aa04b0ad481248458d6a1884422484b86d2086c42550b5862a1b72859c21d04b90a3e10e828ea16308742e950af827a0ca2556c5df0bca2ab27a3c6a91e8d42b631083750e5942ae1ee860f083942a61988678a14f396c1978dfea14b3c3c26850a387ce174a814c6992051428637b8f650e31421e1a5813b210d427e3548728a13b1aac2bd509b8cfa1bda81fc685207d42661a58f1d1001409e2f19026a12f3bac7bf5095838e156a849cfad0e3142462be85789dff1a5c77f508f838e1582846c3510d0a1532139c0ad0c1e09ca7e5cfcb033d422e2e8825ca1130f74056860f0835421e78e8324a10b15f42ad508388e211bc34b8398a1031164238507f82660c9283ec2b705b541ee197814484a7094c2e95079838e17d42b0507786ae1c3a83ac6230ba541ce15b8678a0e31d244368718a0df1a7433e9056a0db219c3a386f6a0d7177c34186f6a0d30224060506784423d12832c22b20c708b415550618106028282fc1c104b141760958074a0b7136c26850598d62186439250579dd613342d685b10dee3d9438a50559dc613342d88714a03b0f6c09e901ca0a715f41cd8576a0a312a4360504f9eca1be2826c37d0755412e37c8fd90649412630c86b10af615dc10285a6a08f11642365045873211b2821c0ed1e8541067c384cca07f0d4437f4055871e1f4c02a503d8be21a443844e5f8fde211a72ece5f1cba11fc6e544c5898a219a81dc30705b140e604380b8a06f1a3426186dca06b1d1c4244f5387b23d4a411c2110b411fce33f85810d851fb61ee8453103a208c7c387ed0fe6135420e8185090d40ce3a6878d03a940c62728470a05f089c19b502da04e13423e1c36d0f8620026fbcda91beb37d423f8df6a057021c0605029838e0b62763cddf08fe3b1a813cf570dfd409634782daa0471a5c785502189c60e5c22c84b30d2e11b280fc0870175407610c8e58a037188480cc6a90e49405e3108856a02b188439550138bc61bda808c5f30d2e0e5c785500f9eae1532802c21b200940362f88f5aa01719f4804c5e309b23e3c7ab86f6a00b0d2c37f8fe39fb20c9a7e8c0d7017d3efe30f88569f2f17dc27487089f1f114c26c83db09993d8630f8f598a0a1c927a9c6e704360d2c7c74f3d9ae205ec6a64f29841e1682793c3dd09993c6610d832a9e0f187c39244838fd21fc42414f0381aa02fa779c37d075d31ee3738c7a9cb31bb47f1482b87b220aa701c6eb1eb116ae37385aa99eb00ec8044ca98a7a3bca4b3c01912cd21be15f8e0290cb0f6c78c4477920a11da42cc02f1e79214e0168f2890a31a9c7e8484d89e63c1a425c6ed1e0521163788f96907f058c67a483b82c240121f9c6ed07e520e629b8ca884f300fc13c48318dd23962417c6031ec1209e01e8f5290370204793481381023cba193c6ed064d152629a85488acf14dc2b34109806a0422083c035020d042e01a810a820b00d408240af806602ba059c033016502c601980b083af00dc0eb41d9806e07620eac03703a9076e01b81da874300e41d043a380720e8a1cfc039073d1c6637487188ad314dc2b447df90b21f7a407c8591025196643286588fdf219440d47d790ca1fba3e7c8310f9d1e2641887888ebb20c43ae47a790621e9a3b2c8310ec91f3641887d68f8f21143e64791908a1e423b5c8450ed51e763e3879c8fe7203c3f947e3901e1f8a3bec80f0ef9205641d8fbe901b20ec41c480b909a212a3fec84d10291f163e2880a8fa71f143e947db8f8a209a3e5c7c50ff91ea63e287da8f2720343d4478d901a1e4a3c5c80d0f15003e429800e8eab214c3e5474390a21d0a3a9c8510f19196641f86588b7320bc2dc40558eaa01523a6c75300a91d163a68054801f1d1400747c38f861f1c437871c900313dc1b6813d064a195c37483270b6e19442d9871d10ce216440084d49f5f1ba47d743238dda0c8a195c6ed06550c96376832486531bb419446f78dce1bda37fc6e70dfd1bf637386fc8e3b1ba438e44d18dd6134226ac6eb09a9133637584cc899f1bac26744d38dd6134a2a5c5350a951e6637887989fe31bc47f84fd380763f4a7f7c53f1fdd07ce37781f29fd308747f44f5d8de23d727e2c6211f89215e37888569e8700f47a14ee18dde3b827cac53d1f293d2e0208f4a9f0708847c14f798c163de27a2c6f31e893cee0ff8f3a8c77084431d41e7807e079a1d7c041075d0ece02083b2875b01041d643ab80820eaa1d8c04107611ca637887288e4f1bc4393472b8de21caa392c6f10e491cb6378872c8b3f1bc42cf41cb805e072a19ec6f306791c36377870c814f00b405340a3805a028a0dac54303690e262a08388817b00ec05e40c1807603022bdc53f0af5044601e8110817f00ec05f40b9807602e205dc03b0175029601680a4815300b4054455b8a7a156a2afc53d0abd15e629f85788aef14fc2bb41c9805e07220e8c02f03a1073601781cc839f00bc0e743998062))) (q (q (ReplayFast.packedGroup 6 0x369c2b18043008e011435f858b0fb61edc1874385861a00dc6bd82ed1b1200e46cd84950ae2369c1708d79095e0e146ce44af806e35ec18682e11af2303c60880391b3612542ba85711b4e0bcc257449d8072366c01b8d7b092a15c46d38575061a304460786630d2e0bb41708d891af212746ce84afa292151c6cb4495861a00dc6bd80391b3600f46088c0f05f20bcc1768d8911ea123c24a8e531b3a1a5c17084af1af212746d348f59b1200dc6bd80391b363bcc6cb88fd0d1a1a5c1708d79095e369c2a3c547059623d2257c205095d23f601c8d9b1de6362401b8d7b1822400403983c7079240dc6ce88fd05c2470c491c5f51e1523f66d38d971af2157c4be44af8792168a24ec68d070b1afc16588fc861b00dc6bd80391b363044607869b22661a6c01b8d7b0072366c6088c0f061a12740938129070a36246ce85710d7e369a24ec69b006e35ec6088c0f05ea0be41768f4d02210c36491830d0d360b0c01b8d7b0072366c001804318221af407f87710f96471401c8d9b0086011c23c848f095e3672186c0371af6127401c8d9b0792369c1e38d9d0586010c02380450d7e0c343db87cb096125f635f854712f9471601e82f905e60bb436d8571200112761768d88892b125424e8678a267125424e9132870b01c41d7838505f244ca7a1cf432265470e0d681c8a3831a4c7cb51bf81b602828dec2bb0d720bfa8ddc56104163c2a8dcc5fb04bd45fe33f917e8c73034c81c46338c7218cc2e950d1a1a213528dbc45309a946d629f86b721851036239840d08e1430e22c90c2a3671abc17f50279f1e136481351b1a09e1c528d7c6930e11214629b8850a35b184c86451ab824a04428d4cf5709a5469e37b8f571e4d46563589194a34b1bdc81a86c09f4b187c2828fa49eb3187c39a8f589e031ad478051a38ace1b041cd84a9093d468642e919f901a189a8cec3a90d6e127a693c6a51a4d26263a78988a3371abc78051998bea09728cbc5850d8113a62fb84e91dc146561b9915ca3271a348c8c4591e113cd629f8f349e031bcc780518f90d2202c3604efd8d2e3bf28c6c69b05b11e8e066829d012e1b943d1518b8d82397c2b3518985720b7a8c3c6c3101620da8c2c4e50e1d17ae2f58f5a9033184c42b47979f221e5a3f1c54907ee1f8c40c41d1841607428c0c66908b61b641e78398a11f21ac3f58418a11b1bc435a913ea0c715f4808503b8d7219e277fc7311eb52b3e33b916b20c60cea558c5fb1dfd2a4e2ec8a930d062ac437b4ac990d621a440b880b0a961b0c0db903a95272a4c564834b15652b262ec86fd1563137455d4a938bb22a4c19f86fd0df2135c26e84df15612a4e2ec908d09ae137426f8a930df22ac633e8acf15920e5c37d8ad29527137c26e835306a22ac455e8ab50d320e5c2f9908f152542362ec86fd0dee42341a9867b0c8a2abc54885d90bfe08847a283671ed221ac40691810afa18a414a8abd2307071c2fa8258a30346040e38abca30345a455e480f901e20d28bfc5850a9120f63ce883ca2fb1a141a286f89ee73dcc38a517b872e11d284ac5f5212945e67b986268b37166c02b8074a2ef09bc0ea41bb859606ea365c6d70d960bb42bc517581e203bc33c517380fe034405080a3224602e48a8c3e10c4645428b8c0d3035145be094848f022145b607380fea13b168484e85a6a2d70b04115833a8f6b03ec3b7c30b0f6a1dba8a7c3b706f603f48a7838ea2d317d42ad5167800202628b2c54f080a0e628b1c15f013945860af80fc98e303a40a580fc8097014c027804b18e212b28afc6990ac1457630c872ca1b301bc86c515b908a0aa28acc2ad041a083c37051578d6a1ca28aac65b0cd211c28a9c6b51e0d45462fd90b0a29f1f4c3b84f778bb23dda8a6c3bb0e9d452e35c861d03ca15e2181c5f90d2a1c3a17dc3030cd60bea8a4c46308d619e2079c0f30cf1451e259904ca28b186c35c8578a287039c07e514181fa43ac085513f856a19e289ec553039944ee2aa85a6a2730144026805303761e2c3b7875f226f03ec0038096a26b0bbc1728678a2670bcc33c513181d2054c07e512f884a12641d5512d8102028a895c08d028544a63c5876e8ec701e405880990dca1d8a893c0fb21d6041a892c2bf0055448e03f80d10175448633a866706011c5e3769121102a1efc4358716a243193432a911f9ed2447677b8322a23703740515119840e07327bbcf770ded445e10481ca9f9b00c47e6511590161b0a889c4ef20dd444603e80b0a21f1ae42bd510d83560762885c27d017144263518f9d1f0220e2883c6770945441603f80b89de70f0c7795103901621a2880c1ab037543fe12481caa1fb0d1c4d750fba1f60d041a189a4a1f72a5c1a689b6a00b04ec80250f984fa035415350f786a2269287ac6af21e9121e1cd8486a1eb1bcc15b868f0676173433c50f3844243c48674f098de60aec78450f18cc60cea86bc2bb21ad43be06c80a8a1db034c05f50eb8ed21dd2874c0810285439e0438142a1cb183438e50e3830a359a870c2bb05fd426e84d8b5aa1bf19f42a650c785760dcc86390c8a1bb0aec1b98338a1b71d743b650d980d20ab286bc37121ab089c19e50d38d3a1c62868c1310675433e2fc83590e1543360f28304a19703b4088486f90de079c010814284e7085c1395025862a) (ReplayFast.packedGroup 6 0x48e1e08122a3d3046c9284ae3807a2b8a8b0c11b23d115be102856ea1fb04648b04763818a1d8a0ddc1f50375426e275909a86830d0487e50f7869e43da3f9c69f0fe53d1e39a8f46a3db10b47e844b1841612c28b2c3d322c915b61e4856ca2ff0f2c925469586ae1a5289ec20b22790b4e10482d2a277082c89d515d879e47d2880c1eb220112762de849c981f16f4607512f8bae45fa428c60710a143fe1e2912ea1e70d648795079840e43fa556c5d91559042e08a810a90731a8c41c4279840209e27cbc73b1f2d17ae39e85ea81a301fc8f640458066011205ec0d101794136358915c8d331a6483c45bf878641320f9c5bf03e53d2e1e18f4a9e7700bc79d4d8782f205f46c3526586e63be2859c2a12165422627a9088a4c73f7c430854ca48f1aa492352619e220c8a92fcf0f0e3916be2d485af223d3fb61068fec814b0e6401180a4a4bb0374054525b8d2e157a92cc5f70e1d011e02384ac837b06ac0de468b8d16156a92bc61505591f1e06b842d203d12c62aa81cc871f03a408e815701f9048e09184b0800b1f1c3a78005071d495606d9230a4a7035481c5251859604023acc759034d493e06e8409225907462aa80510ed2493c11781d105860402927c6e504161554028804d076a44dc04e82c307da073401491f4a44b03749124f15841e3c52046c08f011a174a926c08f07d515b62b684270759487606e921ca49710142ab8398a49318541f085ed0ba50fde2f183db09b20fda571c12515c5491e3998f5ca0e71bcc839524581aa33d2921c3d907ed3e5e3448f96976b198433486dc973b0f141d64a67852229c453384ed14f50a461488b9d09ea2ed2148c4fb09e22e9a144c2910b920a22920c5370bfa3e4291fc591229512562f884948d2b3d1434a923d8b861c3a91cc16f1d81066e91c819aa477034c80f52398efa21b291bc66305fd48d61a18324a4670364918c081014148be2ec917ca45b19f48d8410581ce0412915c115228548a624c8110a44f1a348ba5225880e02928fdc3ab23f60eba079c0f501e5488603c9220a447167477ec5f31df94886062809889631afc258521f878a10a41d5521d880e028a8e4c0dd2391486e216921981ae02ea224c4490731098621480ba84af095c2e18260a07700940f382bf207515be2b781e70c2e169290bc0d90145485603d8098a41304640be9208a3af084403a4105822a475c0825213a2ea0442908c12f092d483e17882f70cf11e663998798a41b0f1c1d5520b8f02069a904c0e723a90bae03f80d101450b8e17582e30cf1481e1058f30916f22e445b80748e57187c395520584220c72429c08110a5453601c914ca407004400c8074a26f1b9489b520187ea02628ffc03906f60152169c2d3039947f610885a2a3f7186c2bc4c71823231c28fcc0f50291020e04180850ba547de24691f0a3eb15541cc51c383fe470a8f9c4e50d261c328f8c129219547be4c9899709e6268a8f6c0d1014147ae01680d900e9108e211842f0ba53efe30f872c8a0f19f437c43038a0e3efa13fc35b060509de13b827f0ba547a607482cb01f544ee1e7913a8f7b058c0d087bd0959154e2a982e0a3cf04a4246811098eb047407e8c750959479624980f10221478e21983aaa3c3079c01080b8a3bf07ac0d581bea3bb0844104855aa3b7116425b868d08e5476608a80e70312055c8a051d7a1d603f28eac1631e9306847a480fc9e2b038c78a51d3877a3f228e8c6950d2207328b1c25904be036c0514c878196458a634c0871ef931966348c65059a321a63cc3150d952e46339865f071611ca57ec115020b039c0824afb8afe2e4257cc53d0a7e2be457e858315f5318e6318c7918d9473e31e859ca39b3f243b680fca20b034488251cb805e00b412f511980f6025a583c53d0a864462580cb07160131a616482cb18d1472620480a298c707dc0f88c628b1b06ac2c651378ed244da8e3c0d504fa0ab28e2c2e7051d461600c8059014536262fc8d890cbe46126cdc6730cbe11ca05ec07f0179122e1e3848a9b13366c2958d888eef1ddc083514998a2052c61a51338c7e208a84ac625104540de03580690639369e0388073063930e60b1814b18712d8e2c18b629b3717e46cd8f5a9b3b04940d4449d80c212726cdc7050ae5210608388410959365e2bf8b6e9413160c2c28a08960f15fc5834d898bf23d6a365c53d0a861b2a616c6730cbe11b2615cc2d059630aa6bcc4290759282e5098581141532a629e854304160732608c42d2245303e030806b01ba038c654448b8a7e150424583ae90fb21f443f807490f721e443d80749627100c50cc3cb07310c6e3338675063526d663682cb191526ce5068a190afe28524d8c53d0a7e26d44d9857f1361260e43387bb064925f62a38c5c91fb058c0af8bee91eb04bc03a820d0ff7082412d47b78cce197c1e98b128d9708240e6457598920b2c62145738ce6197c238454782c6334a257c0811ef9127603580df01b232a224ac6910e1d0e162ff869d1ed10c3e34c9094808b00d40228d4c861b260c25640478f9a1fea022c039006e366c6bd84950ae215cc2ba849d008a1b6436586da808b303c60880371af600e46cd84950aea12742b8830d070a01146ce82f303be4524785855f0bea470a022c3850a8a00dc6bd82ed1b1200e46cd84950ae2)) (q (ReplayFast.packedGroup 6 0x4732990c3db10294b961a28aeaa06b40d43dc45b186da16c27ddc53d25c90fae3798fba8583057c1f5422b84560b02858c501260115ae351856a9e8f1bbc85846878bc21a1a169c68d1e8d06c60d882d2959319fc56452c980d6169a7efc5f91dc1370e6e18e6102da341a42bc5bb10ad210e281885690131ac496445b5900620244218fdf0b6a0ca298cc07126314c7e398873716ed4c7639b8b4ea63717c4963531980d2113a40cc73710314c5e5418583150d4c565b5858516f120662818818a24f039c893528d8bb64a32989cc270ded4c261be839892471a5c49144c989924c22988c5ff0c4d27662f185df13b1414634b9011072e15f4828846ca1471854851530f822e2102986c69b08e148d609d9234a61706b425853098dda08642ee8814a25f44bc8cb838b095211b28cbc67f232d4c1e1e68474a60b3e1c26848018c460a3a2d8c8011dee16c25d9c4fd17650a2e10e861705420a2a981c58310a14c0622c84b323394a1609d84db25094bfe27c8b4aa5fb0874146415982b2342a139c29904e546661109198a5f702b427f8d92a5f30d3497bc21705323912855c0ad21554bd62d7904ea5e7086c979458f8c221adc2c78576a5e70c8c7ec86fea53b161494e52f18bb21bda829c031005a104a0d2c3d90c4e414c20c41a3834601240d2460f8436183a8c1c21d23054bbe2c18566a5db1a747e052eb90624ba67878d26a5cf17fc69352e58a7e167466d4ff38bae0a643438ff31fb5485e0409216a5c7033c4c452e186de3da288fc36b0c1a086c88f498382660db44c18f68858b152c16286c29f2302ac149460f8c1e0f647c852af87ba4aba96fc5c904b94b762f291f4a4ef182c27f87149fc717bc12e456b8c0a15aa78ecfe30a990fce1a283f29dcb04f478e8ee48ab7175c40a41c9839249dc2ad512586d241fa772c3691dc90af615e9124a5b71acc33c4e37814e342a6e6c02f05bd35f671b8dcd02f235f296cc85f20253fbe35c8feea4c717fc2ec904e87e7498c1f952d79b1e06047284fbb8c2e3eea928c61724a1117e25184a108be0eb2153c201054d4b5637886211f754b4e732815f1a614b467608d8f0326376295ed2bd06790cce19985d2a59f36446ed81791ca94b361ac9266a59705ac67852c98c3215da858c5f91b1242c2963c031005e1582962c6b3093d4b0e0d6825aa583049c7e74f579eae41aa95fcf1125754af61108364a57716d432a8322a57315fc93652b7827a04cc503468f8d5e1a3c18a86dea56b054c68252b38d5615da335c6630cd61b7a345c5f30d154ac60c28d9e9ea7178c3078f52a55f183c40a52ad807e01042bd50ad8d66140c85652ab8262435a954c1ad03cd4a9e2fa855c9187230c0d052a58be61572944c2bb251149d61b99274a4cb088493252a389a616dc19352a18c02189a0a4c081029149c68a592711dbd4a7e038806f0b4d4a76897880f901e189a707c14b1c1d424609d8a7a9f7f1e8440682710c52074c8484e6783a60c1c17e432b8dda200c40488431fbe16d41954e59827a39623f6c39d0fda21426e4c5051f7d35be7338d6f0326372294dc02f005a095a94cc62106ee167a94bd0371e65391604a85e70475375e0378069054d36fe68d815f1c9535966b28dbf032639321f5c16b02da392a1bfc37f07d537566b58dc5032639826c3cd871bae060469f4d8782fa05e46c64d3d9a7a39146de81931ac534f66c38dd5030234f294acd0719be064c673529382aa37b2948c221056e0d5419d506786aa419a6e9c1711ba54a3e1ee84d4a51b1804315528b830234ea944c373067a43562e48fa6881f100420785d286eb0dd486a5287a1b246ea942c3db09a54a0e04180a2a47b08848c35163a2c6020412f4e05a47a0cea6b4ce0502c635a2940c6030c5149fe35585789de30dc47784f8580463e126f5c06d00e206a26b4c1571bd5348e69181631ad1381671c814b1c0949f610181e6a4f7037491852739e760a2c149820724e549e60948110a377037c0d450cd8d7243323cbc0950f2d3f4e1458fd305250b06160917d0679156e2d2855a9e1746ec2d28f0aa4ef219403983cf0392156a93acef90b92167a72fc69f0bfa160c2b48e5f0d853bb62ad8eed0ac149ce06a82ae90cb15848dd81c88b730f6c2dc88151fbe201443250419a4e114c277904110cd029e04080a6a4b3139c92c527184220f242d3505f843e417a119c817101a152c1198628836b0ad40e081b4a4df049c08850178afa18a20f0c503202d06d611281e1036949b62ef86830a953c862238f20a33f175c2c2919e9eff13dc26e81351efd49ae8be916aa4d308442d34fd78c3a452c0f2857d1fad498642a85b324c1499e1108ef8a4a308742f785d28b6313dc09e871b0e3216cc2d8864f1cb1492e76f914b245b0f241d5419b8c1a13fc056819b0e39461e15d833aa2fb00840128142a05b0f6c26c902c8f2f0a6410b8797047534368c3862890c302541a68d0c8f3b0d3c10b82991df63f6c3ce8860a09f413c7b448d98896236283fd17d1fb242e22cdc2b3068641fa2ccc5990b353d2608c8f488f7b04843de51ff876e47fa8eac11923a9460623191808f6b046c3da47ed89ea1fb2800c041200120ae2ed882a9c070f6c701503b9f2640ea8fac69d2459451e1e59146a10f137484347c389ee1f0a42cc1ff10b1) (ReplayFast.packedGroup 6 0xc54188859d27a22df46c481cb18da3624553853f16e61a7c29e8b6b0cfe17f42eb93d70b8a173472f8d0d03a60a5414c8235158e2fc4068828c903b2de49eb892d12521b446378d8916fe4f4418c93770da61b5440e8a4f185a0f146078df2985b199c33993cf094a317417493c6903b4f5c665853f16e617f429e8b6b16aa1a9c6598cc70ace3bcc40e933b185932ce5aa847f08f6309466b82e9219614746598c3f18ba05d4527537796f24f5c66d86d10a7a14fc41183cf16f231bc6c493d10ce61b8a637caeb0d964f5c29e8b6b0a7e2a9c0dc8c6d0b3a1b4c6374fbb95d606e463646d19f761b449bb4c8d98de0b2c64653778a7e14f42ce866726b11b4629286d0955b08147c946d19f761b4429f853d0e761672368c53f0a7a3eec2ce86d10afa19d42a1865f26ee4bd45bf8aad16d62a9c3418c2d071615243fe885b1df61ee4575833f05b14f2e21c8f4aa6ef2dfc5bc8fbb279614fc29e859d0da219cc32f85d916d611b4341857d0b9a14f42de853f07160f3c2a485a10ffa082c42d937704b14f2e29f853d1f760f4c7944fbb96f2199c32f93cb0db63eea9e5cb79279619cc29f865f27a614ac9ec84e508da0e2c2eb8b7316fa17f494e53d98a7a2daa9ebc53d0a7e2dac2bf8b72a7ab2b1c14c8aa6a7a72de439d93cba7964f463a08fbb8a7a14fc5b58b730afe3eea9e7c6670ce61474297849e848f14f42a18247279b081c0e553cb8cce197c9e5449d893a3cca9e5c4bf0dbd4f261e68470a1fb001c87e53c7996605fc0ba8c0d187e31a60768c68a78b1aec1b993bea77714f49dd4ff3842e3fca9e1c3d31ed14f0622c84b320631a4c81853bf8a061ca29dec0cb0232057c0cf53b782c64eda594c3db07ba2ca29ddc4590d2e3c229dcce771d4608d46995115a73a161488a885aa76f05b468551098afe44229dacabb05322a7295ed2bd067100a601481e307594ece1a7835310f94ec622c8fa8a75f1cec7ad511388a6444a99ac5e30cfa160c8d09012a34b19f48d244378c3e0f8421b460b8c164cd2956c6190d624ab29cbc61d03ca4e5c7a352b38b264aca9d6c3512739481e0179206a75703fc00681bea7531a248cd53a78d6a3d821efc3df09a9066e1b7819aa74b11ec23f8de8a0a7028c05485ef010517462e885c320a54e6e2fc870ea46b0acc91a4f9183a63e429c9c1272195416e1ed905a84eb1e8413a41c183824e4a389c34904320dac2f3c60d10c516ce9cd874909ba0d1c09d83db0bce4a1426887130b65179e10c83470dd64a142f386530b7143c62fc8359044243c438753a389b2404a68cc15f1a314e863429008a73f05cc6c9528f88a64a3a38ec6a509fa1c729bfc34b0f7e21749bf864b0df13d7e3538f5ea57f1a8c38e511d89ea13422adc5350ab5338637686f910ba215495f9368900f14d42ef88070f710ca667083288b57194c323864d0caa16aa193c21b064d3da629f853d0b45218e4318f690c9644727b4cf690c8a218a9cec5d90df14e6e1a485e504321f0442f84dd02761bfc9ccc64b06514e5e2bd8579070648b21cac6970a7a1ad437885c3043a08a4155908d0cf221941ca82bca5eb082c0e552619bb205e46c751918d2646427afc6071ebd421638190850c5141c626f85e3207d192683884d08b67195c32485b30b52338419145af8b5e4bd493086f8a72b1a6c01782dca72707149c8cf3b271f15ec1458578a71b1ad49c5c7371eb94e262c2858116d9163601b858c9e331bb478c5387962a086c55f4ff18e6e3fc2857c13d215e195c2675385902e49b29c1c453027a13529c0c50325313c6e7ec87b89e3313d478c460f8a6a183c41993749e3304f41ee93690f7e2014425865709a91dee09e83dd1e361dec7c387bb09aa195c78c518b8d420e74303918aa6eb18049ba50b38bde42ca307c6ed0c1d4dfe0998328a3471a7c8d1537d86962742153c0d504f60a9a7bbc5850c060a647bb537b87364de62c08838a6ef0cfc3dc518b8b02462a970c60d25c14dd62c28626a677135c99d5373847a033411c53718a5614b473450559f6641527e3c11f034e3f1c18551038d3a4bb48819196a6df42ec525536d8d4a27e2193c369064d4dae0a2912d04420972531c4f314c54da610d92ae9eaf3d5c267432b86561352825c34b0266413c328904a950315fc54053678bfe1c6a9b2c57f10a11fb635387eca6c704c426a4f5389be3d4a9b0c0e3089d399e2788f8e8ad3216c405885d10421a7c33d86630cb615a473386c285170f2410585a683bb0a2c2f782a103ba190c1e985a2a6bf17b41f551a58d3e17642c191a4a6bb182c2798714a4bf13bc92f8830a68f0f749a3535b96ba16145ab5359897e4d5e34686dca6ab05fc6d05353878e0eba9a8c6ad0dbd4d3e86d922aa69b08dc69851d787a6475a9a5c4f7026a38ba9a4cda502f237a2701c4db1c054d1e3059040a68b17fc8204e038bce025470153438d4a3f029a0c6af0dbd4cfe26e932ca67b13b4804533b8e8e41aa99cc4ef20114cde39f8fdca66b1a7438a414788b2051a92bd1031a4d16360f5858c815f01e4057525584964952922c0d5248a495c05f5333879a00c401d80d51fd94cc61ac8fdea65f13c48045075844e41d296cc74925b14cb622984ed1e4d4cae9368c2720d54ca61cb846ea64f21445b9532588de116c1cc532381ce)))) (q (q (ReplayFast.packedGroup 6 0x14f42a1865f00922fac016808120f249546358c9505be0b340e58c51023203ec07280e71efa00f460e41cb8b7a495432f924f0e1e04ac7e789b110fe12ba024c07f0dca01240e58c0100f2159404b41cb80921b5c24e8cbd076a01fc3b4803b0396021c63581f703aa314408c913701f608bc07280e71efa307467e86d1054e098c6538c7680931b5c07183b500fe1da433386730092032c06280fb18a2300407280e702561f1c0438c1d017604442968429093d1b5e07186d7019635ca36bc2c300fe1b942b28097000e1b5c7e78d9b0daa32fa396c27d20711b5e03f8769022603f22b2c22f0ac912be32084ae8acb083407182af0c8232fa1dacc35076a01fc3b4852d0a4e32dc1c78cb8876b314461a807f0ed231c21d9c529197d0c8606c8f32854b034c79942598a7a150c1178235222e31aa0e5c03b041a01fc372853d0a8600bc36581cb20f20b54161822f17d632540b591372232045461a8c691839075609591ba80ff19cc32f877500fe0bb41738c1d195e2bf40ca817b1976314428884748193084436b93c280ff31dc3c786670b8a14f42a18f69007a0ba4093807f0e5a32fc0648cbd03e209640ea81ab18d600bc63c82090396362446c874084b332bc33385c50e5a09642e6867504c609bc134836f06d6300463f80d5146640e419e40c9997e14fc31d407f80fe046408e8c510a2e32da03fc2e9195e1e3c29e8543054a332c03f8cbd0da234341da81ab18d600bc365820903960b548338c950642300406480c51ee90c8601e853f0a8231a461a8321162a159465a843309320eca1dad17703b20754600856504c602fc2198cb480ff0a941748caf024e00dc3c782111f7631ac0d5917703aa30041318269017231fc008807f24062fac1da8cb30e893eee1088c7927853dd65f5907918fd332e0f681f118fe332c65e42a5824e00f429e853f00da3dd40f581ed03e231ac63f8cbd054a208a7bac0c300da0ba465780370f1e14f429f87450da232f48fe8c7918d606ac8bb80d718013da63ba8c1d022a039c57e81091cbe32ec7b4851b180205e46284f698a3631440b887c71869397e23c853f0a8211f42408cb726a632d26b9cf3318a1343601b81f10e89332e29e853f197e1b4c8e74cb3818a300401d8f14994f00dc63581ab20651eb618382470f591b461da86d10776411465a42478cea197c12382db160d1eb608d81ef18d606ac16581d50ea61eb4185424b84960aa2645c531197d320618381d30206448263dc6cb0586057c08c80fa98df2d5c0dc8a9c9857245434388c08aff16042bf8b74962718a47ba939c92fb01bc0d4492ba56e42444d1484f897e3ffa424c68326791fce9ea8b788db71b6c62947b78a7a150458946db988a159462e46d1877e0f0465b4599963a4df45bf449d8a7a14fc1e99132889314f42a193cc84b309642f586d084b309642cc849d0dae24a449686d10892366a2cccb7f0a7a2dac34185df0a7e2dcc12c849d04220c1c339865f16fa168c2cc83d50fe621243a38fc70ded12765bf849d04b21b6c29e8b6b154e1edc3658fba8f6f14fc5b9853d16d6127412c83070cea150c32f831506222df40e582df0fe60cfc81a449d8db614f432f8b6b0f6e274424e83551e1a329c0db816f2655127612c89d10db6127462e897d02be052c5f8924f187d1ede12c83070db619d429e853f0cbe2dac5b987b7062a2df43f9884f1092205c3a3926d0f7206dc19f82de8f6f2c7436d92e506c2329a2ccc53d0a7e08441e785a2895f16f402b87b6871b1cfc02b431b97ba311c11a8c4284b30e3433a865f05ba0962151c20503cd0966494838d0b320a8c12c831b0db617342de8aeb06c20d9412d8a4f125631bc61580ed095d31be4e889b5826a2d82495c6670cea14fc2a182ff22420cbc1b881e7040a31746128171187d152634382d98ffa216c77d42598cea14f432f82d916d609645bf42a3871a0a8c32f867505b2319457542a38b320e3436d86d112560a8c637835515d615d44da89d102c619cc29e865f16d62dfc2ef8683207e217440b8549071611cc37183d51ed131be368892b071a31ba495c38d0cea197c16e83648b3316646598643824a46ea146c28d06f11666298831b0da2199c33a80e10b32367418045998b7a171432183d30cce14f429f865f0b32081409686dd0b4516662e2853d0b7a14fc32183d301c208142cc85a2871b1b6c3688c7b160e32a41c6454787ba44721c6c5c50a7a16f42a08c8b0c863204222844b03f20e64686852b0a4a2dac4958b39197a31746658547071a04849714c7b8db631ea686c5c50b7a14c43214c7b8cea14f432f8b6b18f62dfa36dc6d10cce197c2be8d0d1cbe1cfc36d42598b9a16f412c8aeb1ae62a9a99dc40707314c4e339865f08e90a9629e8543005e081c15281caa08b14fc2a0848f075d31be333867505420a8c1258f9318de0bf26b9c34f1ae53f1e26b846c889314f42a083cb089237ca686c57d0b7a1b442e28d0d0c8619cc29e85410cbe111422585250a564112686cd0d1cbf14f45b5853f16e616045be4d0d8da219cc2de865f125a343401880570daa11ca686c6d10e7e1ede3db80e31be532ce33386750a7e150c17f8279224131be2e685bd04b60a841bc4c6d87aa4272616d3130a9120760678fc68da31b441838b790a7a14fc2a193d7103a) (q (ReplayFast.packedGroup 6 0x11240248009023215d400e809d079a119c25780b30a820fb401882792442026403b8001000e4734245920900f200f48228f7d01da30da03cc53f00f209ac5f9448b813a007429f848b04d615fc61b448b9806122c604457f8a7e09ac3e38cc48acb15d400e809d079a119c25782cd016615041f6800900622fc413c9221187e303401d87c718d2335c9048c24889300e40048119003a027423384af059a038c2a083ed079a00c41dd80490aca1d148e68769000e040404c82c317b22c1c01e8be11fda47a45f34049803a027416680e3079a00c40fe81f703e201245f3921117c5012600e809d079a119c25780b30a820fb40049221190e08bc2248c6300922fea2bac01d013a0f3423384af059a02cc2a083ed00122fbc66985750232032c6618039077615fc9108099190e3014003822f009247342248c628aff007404e8467059a00245f780cb023215043ac4575803a027423382cd17de12bc2a083ed079a14fc7a5826b0916411420a8c05199e30840c9876284f3032c63890db04f1150e08c8543245515ce08085438ed2482a2a0c01d013a119c00488fd0a82495400e809d08ce00240b18161193d150600e809d08ce30e4004439981aa1cb218dd0fd013109e60a69214813b00743db8572813708447e6407f819e032c5f24079984a0eec60f40738a7e2be403f857f0b0a2bfa004c09b001214a4339865f0a5e11c2004c09b00f20074339865f17ee00243db85cb08e1002604e80090c8231743db86730cea197c2388073266615d416e89b080130f2c06b829d0f6e027462186730cbe0c6c23880730011027662e803b006219cc1e587b701ae027410486cb00ea04bc986409d8a7e09ac62983bb053a2f7429e8543189202741178449039e3cec62382c3188a0334039811b02021da4686409d989207f429f826b18a60eec01c853d0a820f2c1cc83ed053a2f7412380730236311c0668b9a813709e462f40098a7a15041cc83ed17ba00c42de876d0eba1e2404e809b019a002462381bb266631222dec03b0b9a16f429f922b23d230546249045025223d424b86db134d172e14e83cb0166172c5ee8c47019a14f42a0839907da03246248073023602743ad876b02020b0c65485748b9714f42a1822f25ea0c6a135c4291e9501fe29f8b0115f101e600e807904f201fa07dc5d7253901fe29f84151e96314c20b807f18b101e607d801d00f209ac29e85410b96314a135c01d0a7a14fc2a083cb073218fc21c8531088a09ac4f489e7109e15fc663463f8a7a15042e5c3cb07320ece29f93ca80f303ec00e83b300f1163607081a88acb0454991426b8cce14f429f865f0a621114296859d10461b72059c53d0a7e163203cc53d0a7e15041e5829d07322f741f68079018a02643ad87570ec202cc1318565155a31141358c470b1b18fc79445658ed600cc62e83bb245630542b28c49023607f43a7456585da311413782e9189d12be339853d0a82197c9e48398876b177c3418f9e87671edc296857285b7045c23f830c859b0a7400e42a7854e2e0c26e8b80854f136c26f8ba4853b14f42a083cb267503ee13c80fa84f704b479242798ce6197c13c852d08e109e63db801c839b1a0c2ef8c2c833f049486540fb803a01ce29e854107961edc1cc8c55080e01ca03fc6730cbe1edc289847080e705b45ee401d803a322c8a4807317d631440b180fa80e700740af816d18a20ecc65c4049840209ec7c9401d80fe30d40748049191200741618072803b012403f8c3501d2322400e8073833e1ed200ec07f186a0124644819f0236199c33986750cda14f429f85430a82197c16582c918d632540178247039a32a400e81cf05c2094463f8073197a08bc63b8beb019a00dc88c875b0e9e45343688cb51af2172a03fc2a70092322408d807f019e032c0638c7f17d63004123802d24aa00ec3e38c6918ca32ec60e8e5f02fa449a03fc0491912067c29e854300fe0b0c16582c918d63254017801d039e0b84128822f18ee2fac13c809700ee3df40768c81183909e63ad875f0f2612ba0cfc53d0a7e07a40fe81f9197a31fc31f83d30b4101fe0248c8902360ed40cf807f195e14fc2a18541059a1d6c3d2829d18d60b6c13c8c770f5a098c9298c01030205e465d8c1d23ee43fc65b8cb5077232fc2c68641045e0aa216dc0490cea197c16e8c6b1912046c63f82db0aca49ec5f54565846a025c89b88bf001244e43a242db8ce617342de865f04b6493c23a429d809214f42a1824718fe0b6c0e782e1045e303c63b829d04c609ac81c8c0085b70124644811b0cea14f42a1865f05b60c2c3da87b301ca000c00380e71f92206c60e86d117d632f404b822f25e90b3602482cd19110ed60248c890f061e143d3825918d612bc16183b4895f0124644824718fe07e408d853d0a7e150c2a08ca9039e0b840e68cbd045e31dc039914d053a32d413583ad085230021dac04919120964635824718fe07e43c182cd8f62046c18542598f061ec40e5c11b03ea0b2c185407f830605fc65d87c71801012632f867308ea012463f8c8b18a2033c0e58119076a01fc3b486e50b9a16f49278beb04b2025c89b8007058631ec635825b059a32541b28705197d12760fd914c809301240e582a7991631420e5c3b502be058c5f580fba49e32e2024c49d197a0ed403f87690cea) (ReplayFast.packedGroup 6 0x121401891db0bbe09e41f7c06500c6018403380c90afe217442a880d1dc63f542a483ef0bfe4d0c9b388c906ce08747eb43ef890a0fbc48d45498afe233c4aa8ff526862612119c4850062476c6ba806500c6018403380c90afe08cc2a48fd512aa23dc3528f7926861a1438a8949130a10ec49b90090dc915262428d7510ce1d1c77d88e6846717942428d7500ca018c0308067019215fc1f7923f229615f42a4886b10ce1d1c77d88f911e617fc34182330f7115263a2854911f24d0c476474592f24d0c4a946e5890a15fc2ff860512da0fbc4b446c5890a16ce272882c8ab3121401780310b6615642b085f511a11b0635585930db109e6242857f0062476c41686e309ae138c272866920d625c44ae893d07b641042ff86051316261c2c9867481671c44031806100ca019c059827909fa253a33ac68d097e1cfc36c455d8bd2157232cc35110ed16ce33a88cc890b1b0432c85b30dca1a5c362897f03721a6c1178485005a00bc448872d86ca21822d9c72d090a1b04488857f110616cc481472d8cb21a6c33186c1045e1b141b28227002600440a1833a8cb315fc32c84850dae1cb448884d922262432396c6c512491b5e0188459096611ca360c6c50cb212142bf871100ca019c488874511823fd43a085a70d821d5c3968f8d09b2444c36b4757805a00c47688d3507ea3b6c286851f0a4e3b742398e6b09de11640af88888d830194033857f0cb21b143a28485122223047fa85a70e221d04492867b0afe1a747c684d92746444c42d880b0d821b5e3ab85810b0a26144ab90c10dad1d5e4bc894712a6160c85889768d831a6c33d802d005e00c47688d351cf23b6c36086c30a4e0ef40fa82cb023a39ac43880cb06191d1601780310d2e15842fa88c08e5b25fc2c2898a8d8b00c4272846f0952019403382470bd6169c9e086590e5a24542bf869d0cfe1b144ab84ef229626142c0918f1fa91b162bf806300c2019403386c48e5b15fc031806100ca019c4b2896d0d8b0324881467389de409a32cc4850afe00c432c84d709ca25bc4c6888f0ce6256c22c84b308e619ec9d188551f663dfc45946738d4a114c27785bd20ae17fc3418b750da225ea32cc4850afe0b344ad867312f6091c3688659131919ce166895b090a15fc339898d0bd62dd44b785ff07b6410426d888e8ce71214166895b0afe1a0c99c896e8cb32dd42ff896f0b7b0f6c26c9040890b15fc017803100ca019c242893b1dfa138c2de897a890b15fc017803100ca019c24283b3126a091c92d86970da224f42be85a50ce624e433e85ff0b0e135c49991131f1624c4858892e8b0f1a74018846f059a12a449886c124ae24ca1d9c71100c601840168017005e00c403280671dfa138c2378445059a14ac28984390b4e25e44a983ab076634cc9b88edd1d9e3b5408c80cb0b0e47fa242c57f005e00c403280670a8a121427185bd88de1114166852b0a2610e42d3830b1fc23b72185c7110615121633f85350afe1a7438784a9096612144238855232e1b1449c83071fea17ac462893d0bc21bdc77d84d70b7a23aa242c9310afe1ba477187d712660c6c22984850e323f5432c810306ce24dc15890cc8e1f19fc018846f09ae1394499893d2226177c37b89311f16217422c892f104211cc85885010cb624dc9bd849e8dcb1a6c34988fe88ef435c15d8fb103ca1ae423b46dba2f24bb236bc94b1fea231a2bfc57f12511b4601780310d2e17a42b046cb8a6a23a233acff512f119ce2ea85df0bb24b1c4bc466d805a401a32fc5d90df9190633e863f8bc640b22e6c18d030a371a2e5cd6d031234e22bfc57f2532143c422457f8afe4a622dec0310d364e5433b84748aff00c42378515108915d601885658cb619a423a454191162244443813d07b63c7a257cdf121c63702253d2b51bf11276397884489170d8c1354449856a4e521e6c5df0bca23321e1c95309de259218dc93109de24ca185c30b06350ece4c084f9128d0c6e4a784f912890c2e18584ef09da2532185c96109e62502166c031053b12cc2374279816613dc2788960848f1a4498d40c9819201d4123891084d71a6c15a8dcc848f032403a824709ee226a123c4eb253224a2064c4eb253200f402080c912ea22dc27884a712c506ee0dd88a509f222820ddc4fd09fe250a064c041007a13ac25380c909fa13dc4a840c9914a13bc45440b3916e229c27788a2813b0f0c9844099837644a48b0407f958e01e61b68ab280e73c1c82c83b0809307e440e401d97220002004c7af0615001e000838b2625000600481190002007404e8467095e0fb414e807f11fa012403980790f021e0c0038be5093a2fb203cc009003a0274233829d11fa000403f8119034d01ce00e809d08ce0ecc25740498012007404e8467053a23f4000807f02320124039920b0012007404e846711fa000403f8119095e0fb43b4800702022f9c16182cb19522f82039c009003a0274233829d11fa000403f8119095e0fb45f880072415012604e80c90a56336a003c6e50ed20c6a000c01d013a0f3423384af059a02cc00486750cbe000406580c717e22f5c999824705ba2f9c5f082cb088a12fc03940018a8200043ad876b0012046408082c3160e027429584c1097e3f3c6464001803a027423384af059a14fc2b2844900024f2c5f640018aca))) (q (q (ReplayFast.packedGroup 6 0x15c01786830bbe00c437f88551f663c449c58911113613ac85740318062015a032c01104d60cfc03089030466235c10d8057005e3c6c1914031888a244426c8906805f01844818011006200bc34c8914805f0044017803100ca457c48a4065918201940088d7500ae0d243ab805700221a6c48a89210bd219f448d86f90c060a641ad885c847b14141d5406580ae004401780310baa457c1e64061802e24a44888057002235d4490867d0466235c34d802f1e1a0d5446082170bca220c030833f0dce137437f885d0f3639144838279122a14d47bb92af07de246a030c37300221ad434d802f1e1a0d5411988d711820a647f8891a802b35d4008c247124a12144838015118208cc46b88e7002215f4133848b0f3a2452008c01112361d5c24288e7048e180c49289070d0a176400a88c1069e0a645894015846601840328011055a091c11e80148ab73604749826f1cf91566342834525e512160308067002212141f6844e8a831a149784485802e121449444d38bb24492245c01112351216008891b00ae0f0c473823311ae17641b3907f06e6240a1e1c6b51b910c760bf81911b750b663548f5880c71ad47d2402d89e2402a00ac361253500464738017002224a2009c45309a50046032806300220c7402b80130da22452009c0130afa019403385450b46005448191ad0c7a18d401688c105b230aa016c02d005e182200ac6b10909004e00983c31205004e35a861300c6004c00a89170aee0dcc7d382bb24520bfa00ac233002a01942b181e706bd0f0e35a83c3122a12162ef823311ae41fc1f8c3671fe10f0e01780310ab90d7e35a83730cb9015e12389248023091c4928011048e005c49489070e661212008c5e307da091c1e1873300ae46b42f788dd06be491c275879906ce091c00880310dc620b48fc84d70a2219b443a854111010f0e00b892887671c242fc835c871b175c307431b842e06e41a68ef4848f16cc2f58246859b1a6c8464247848e0c6c00b806500c601840338981059a0e3427285751ec2113a1c6c2cd23810c6e16682470466018c030806500ce0c6c472887b0bd6169c1c691c111b50e3611985eb11c6161446f802d09b63d6c27285f91a5e025445d431b8bd60c6c29a8b750bae180c4b786eb111e0b348e08f5b23e624ec2fc833f07b61e5c469431b859a220c8e0806500ce091c2f585a7059a08cc0308911120e246c15684db0b0a3d6c2728e9f0bf20a64460430b8dd616e2166c0170e6224a200bc0170b660c2a00bc9210d3a0e34435880d046601840328017055a0c2c12387570c1a00bc48d89150bae1614314829911820b3494d8f8311ce240c19f831a871b15fc3ab435b901a00bc01892c70abe175480b4017802e17ac492431b8566447a185c01712490b36119806100ca0d6c156929a84cf00bc01892a4847b08cc030802d005e01942fd8221055a096a0fbc36b0bcd02ce19f8256802f08f4312802d002e00bc018806500ce02cc13386d7059a11bc416830b06363bf42d384390a56144c9b883ab1dba39dc6998ecf02323b540fb80cb23fd0c6e01882cd08de12a405982670dae0c2c416823d0bfe00bc49d867d0b0e440c2be925b12690b3605984e3120d099e059868d0d2e099c271846912761c3c49a42678d2e1a3434d867b016608f4016802f006211bc16684a904ce4e7419f830b063624ec47d85d11df646e4469431b8d2e1a3488183b312690c2e18d84390615099e11e885b10aa202c77182670d3a465c1e192ec84cf08f42ff895b1a4e25ba059c23d01660e3433d92f12746137c44540b3922202cc1c6869707b60fc442a8ee310ba203411e85d90bfe1ba4119806300c20194033887b111a223c2ad8585070a099c31443f1847a21547d98f7f0bfe16f47c6838d0d2e198432d80b310ba208448684b3113e42c4280849f073622cc4559379115d0e3611e85ff0dae1d72059c03123b61b8c416845109ae244442a8fb307b602cc266423d92361b44245838d0dca08cc11e88d5117623840dc82331176235437a802d005e1cb443c423d871a122c3b186e5047a233445e86590f72215477183f1119219cc46543f18062476c46988930d3a4b8211ec48b006208f43628efb10aa3b8c1f8869d0d4a25ec8ed895287e34b84455423d80c6018403280672766085c30686e50dd2018c030806500ce1ee4403885d102e08f404a83f11dde21f211ec7b910ba1e6c37282170c1a1ba440383db0bc608f40dc88ee89170e3436885590dea122a2acc69b005e3c3419f86e50dd208cc48a88c111ae085c306880707b624421c6c02f071a1a6c2ac83551e1915661c68559120600c434c86e50bc608cc48a887311ad156619f826a871b1b942f1875f0eae0e3483f88e6871b17bc1c6833f23960884481438d8ec61d5c306875f0bde1b942f186f50df2413c42a869d0d4a15641c6895a8ab33b8c2ac89208ec71a0c34286c48ebf08cc7aa88d68ebb24342de89108eb3184495945e78436179a3abc23311ad1d161a488628dcb246c22289068d8b1b4447945598ab21a8c2bfd2e11135156644d90bb09ee13fc4b48fbd128915261b590b8890b17b402b43ef8876242a13cc02f006217cc2b042338d8a249413c8031090a476c119868d0ab217641f78d750a920cfc77888dd043a472c2fa89148a93337437e42798466) (ReplayFast.packedGroup 6 0x5cc2e6459b8b363bdc38e488f9caa052c70f488d820634840b881791ab1222e4958a3a911338441658e008df7139437d488781aa01d2441c8831a5a055c67b488382a605b47144881807a00fc17d4205807e081403a487f829639a243ec6030c0217f4565487b888210f403a4879a3de13dc27f89e490ef13bc27989e290eb21d4681816b1c8d21d60b08d1890e734740af8e4c828f1ab40a348718bfe1e12431cdb702f2356a140c2811ff6174a430c38b08a211b2428c69b056e0d5c702484f862a4d62423c4e51e2520b61b99156905707e44c440018cf211b41c5800090470ad418a82dc8d8719fc3fe880b0a961b0c0db83072319207e1658e6e88ef1874113837103ca435c23b8fd3010e0a4a40ec3bd0721206e05a829f25f9201e98384708fdb083410482568fc7176c406862a8f9b14dc1ce882a81f716142eb80fb0f9a2b1c34e8abb26ba1f5e435880d26211f3639887cd157503ee55b80fb158e1cc49d340fb95761a4c27285ff0f6e2ae422c84b308da0e2c07d47cd8a8a1f348e08ab48f9b1f3426d89ac8f9b2af42c285d70cfe1f3456293a310ba20343078ab7274e4c4456347cd957a16142eb867f09ca3d6c2fc8a910f9a13ac289869307b61f8c1c5846d08a2380c4d647cd957a0f6c3e684b315721edc56393a720b22adc55f84ed048d1f36272869307b616142eb867f0f9a1e9456387e30f6e0e2c8238ab88f9b1394334865b07b611b41c589ad09b61f8a3dbc5ff1a4e467c43547b596660a6455a47b38e7640f2336c6450c9e137433640af818a230c05747b186d643923d3c6570649157630292be875315741d484eb0d6a2dc43d2c7311dfe16ec392455d875213ac35a855d09e213d43d2938b16de4a6439a82d9213e2e645658ba906ce0dcc25d85d9162a42d483f8aec8f4b157427a83a909d64a643d28fa70c3e2d023d2c67d162a2afc9c383690a7e27222aeca47075313ac94c861920b241347d383670f4a1e9c1d484f1144e28cc39a821b149619f44c7853f827613742ae43a9a09a41641d48a41209a41641d486191f4e2c3c09e873516a219f429f929915720d9c98e85d920fe2b7c16684510f5a10e459547ad87b64e8c26c91a887533e6c1d482f50a5612823d3c7a509d641643d384f10e624c045a947a589d641643d287a709ea1cc45a347a78e6229323d2c4eb209a0d9c82c86191f4e4a643d287a7147e289c39a87371496292433e85d919c20d2c4c747a789d618647d3904d0f4a0d9c82c853f25321bc427884f516762adc39b8b430bb241fc1918adc8f4b2c3427a8a328f3307fc954459583be16547f7479785324a023c9c6eb26410e2615583888f0b0f6c820477b8d5a12ec99b47778386124423647658d1a12fc39a86a90db91d8e06e844e8ebf0f2c227475d9fb24e723abc8511f023de2353c34b064d09fe272827e890717d411083552522071c5589162872b1a9c1ce860709da0f7422984830831004600883948e67004485142bd80220af2396c0111e411c3e00888d88e17004457146ff80223c52372c01120c91b8e0088ace870f00441c346d7802237ca265c01109950f9e00883e687c700441f142ab80220aaa24bc011092d1b460088f30805700440154075802201d2362c6f3028917a630685e88cf713644e246738de24b6a336d00f099d1976310861903cd19668e8870a8ca33cf40c8817f1b9506ae2f281aa8ab30acc2ac463d8d724e5a314c3690ef5183e2eb93748c1319fc8c545e98d4a497a2f3c6eb26d11746379907480f30dbc03c45b98d0a4eb21f4c6070fd9098606b8260805f0fa401745b381aa442a23bc37108ed115635993be87bf11541ef40af818a02ba2d3c69b20f9168e34d907285bf1a6c16f43ab88b20eaa2c3c69b227915fe34d8ac88aef0dbc97d43f38d0a0fca2bac6612301159e2a985712001154e34d85528163064c08a80e7090202c43bb455f8abe396c73481971ae1157e2af8ecb02fe36922afc18303023652168c2d106a60d4454a455d86963c72147c3770c420a3a248c011072e117415583e3013e104a245c30505fa03c4937448586ae3bc2193c133064d11266f281851b4110d60b98d468863116425b823287e3039c08a914e87df137c80943cd86ae12521d5c041007a12dc35684a4873f05fc0bd8d48835708641a493990df102660d5809886f710d421885d286630d8c1b2833105bb1a6c16e435b824e479489a4323856a0c8a1a7c01123ad0c8e35d90c2802b005450f8bc909b62e5200ac01509be136450142d1a1ee26ba058c7650f9a02c4005839e855b0dec1db839084f348748e4846e849f4974051824f010509ae22c86ad1999099e37982b72369091e3508601073a160c2b3881f083108e600886690db22ed4108905c84671a34238422988a613b426e91a6834b180440687eb0349041e0438966816f160c98840918d5a1a347f540678bba085c14c823880cb057c68f40618bf6088c04f825a80af1a6c8c44031822e041a017c229016e024200bc011007a2da200ac9dd09ba2e22008c0110892005c49486f1002a2484008826b005e151434d806705a21ad401886510d3e1a840328917121a0d9c1f8853f20921864248859e80630c1c00a801104d60cfc4908057005e1a0c0189115123500c600b89290d6a0044135833f00c2240c11988d70436)) (q (ReplayFast.packedGroup 6 0x14ac28980b11e0e10dc1ca803301b61bc4289852b016207ee78386670c3e093a058c4bf072a00cc4c2852b0a2641642548625016225740fd840724aa036c918894d117e245a0fdc0b1130a12fc29585130c4a41644ae84a912c102c625e803280e706040be8d4c8067147c1ca85130a5600cc78384370066144c2958f070cce187c1e8839501ba4164378917311d500ce1e8852b0a260e5425f898501ba01cc82c862504a6448c227803311ae0fb44ae8407119224bc058855f12f207ec067898720f624bc067811912d2262221bc4070ac901ce28f852b0a2641641e88437110e01ca21bc52b0a260e5406e90590de20f443048f070c3e199c8b9843711d7259c051460987a214ac2898395097e261406e905909521894891844f12ba101c2058961028a48c411080b10c120cbc2b287288c1348c4040862512d2214c475860892c341644578960930f105c2e588e7023247fc49e498584f60e524c0c663060123d647a88b292f70d8c1b0825105b925a60b1896881633b6c7328ea11b42379476c8ed312f2033c0584561838615821cac4a90a56144c1ca852d130210e44bd49818a3e24e69db92d2919323246b7492f9b9639a40c98d70872b144c295915307291e964a590151e050e561ca84bd8c4a12f49b043958a5a12fc295851320b212a428f839523e21ad43d288af125d0e561ca852b0a26454a1cac6250a3e0f44296852b0a2612a422780d720b20e5449c897ba0b222ca49cc97b11fe24e44778fc5028924e682c8145266224e21cac8af072901960328e5087670ecc1b0497f82be33ba46cc5d90bb6277a46bc8d711b24a2c6e7497b9b8625ec6ea817d124925ee0b1816d252925e61df83bb1d9915664e789af135a15644db4395872a172c20b89779b7205f471749719c56054c698496f868e0d2c552496da4c2394249cc39512724b4a4b4c16f1ca125960af8d1692c34044304495d87aa1694105922292b705bc0b181571bdd255e0a581611c39253e2fd82450ba522be457814b02c638aa457c8af1bfd0b3e4a782ce92ab05b40b78cf292a717ec12e494f8296057c67d494d84924a9a49cc93909be24e426d8a7888931124715494b84fa3c0a4a4c1731b290e564c98997132a0e544cd49478146095404148e79abe239c0b981711a85236e46d88df1aba05e46dc48df82e605c46a6488da76e251a253c8df1c1110d641f84a6849b093444684351a41251e41f8e64928b38a40b88de29287362c0a78d588ae315c418049419b8a06446b5492f939e272433d91a513992326464892f1a9524f6712817d1b6524e652d84dd14a923fe47f8163127124ee0a5815f19f124e60af8d14916727244e289c1072a270a1c4c3e311660e2249bc32f06c524d614c89a492670ad479c493182aa37e21f9c9b7135a26bc1f989ce806700d4019492f82fa368a126c88d1b6908fe126823e907720ec8038155259524a6519834b1499221e7798564841f083c443492582be33b247ac8f512430d0c1a88b1a91eb23d41a58ad891ff23fc71c4917922e18264cd8999132a264c304899e92370fd448bc91702c2058c75e49179c9e05bc73145c18b82422a48ac5bb25bd0b0648b82c11229245e0b081631b7d0b060b782c11a0924561608d00922316142c18b8c92171894485490d9a12054c6fe490b941226ca129c3c70761090e1218252920f057c0b18ce292070ad416e48ff82da33fa0d7c1af039d03ee07d8abc91a3234455148fd8d2e45a247dc37321c10e261c4802a91f30b2c33848f78bb2468447948f595de2c0c57b839515e523ce342939c91d71a5c78581c308ea4ab41554033807200ca1fac8eb16c62d9a002c3f5000923be5138299144923b63da8a98917f23b453f858314f912be45f84ae91db161454048eb8b0a365a474d1c312460b82473cd5702f236c23a7cdb70b9b060469b44af895e17346a781911b51002e0b8817b02fa3882002c00511ce1d3c3ad83f52402002c02a48e78eb6459a472c37705f5238e8658e0891c338f46c181791ba1237e71e81711ba119463288d951cb605e46ef43cf879e027484e48878076221a45fc5cd117e05fc0bd8d3691bb21149d390ec89c3131c27048db9bfe35c40c28dca91b305e40be8d7e8ae704642b9420d840e083416e476f87961dba46bcd611b76064c71d48d59496161452248d3968e2dc41f48b5e8edf03743b74591879e0df404e85910759234614c8ac2919f101c8ae403380663512466c0e702110b6e01a82da91972a7c14c8abc919306040bc8de68f4709b43d1476fa406489209fc18d00fa04fa338c11b0ede0402085c10b21d648aa332c6710cca0bfa463c66f0cca049409684a2918b231446381fb03da3a02463c8c51cf607c474548c583de07f40fc8e7c91873a0c0f68e8c91830f6c72c48bf9b5e37c40bc8d548b9b17340c58175030e34e22e6c4af02e605c46a044178b9617340b881771a9102c620b80b0917b26dc4c7813d1389172e45e85cd0b9522f66a78da9032637ea04bd34f012d22ee0fa81f91cd922ce1c9802a915f055c73248ab8a66229e09580e1069d14f629e85f50ba519ee33d89be8e8b08643a2461d8c3a3d1a389c5e50e2512d622c84b508e5228e5208a4f09de290a44fc01f0171226e08d82cb2755224e8ba91aa91231a6c83b400188b21a4c25980008b9b) (ReplayFast.packedGroup 6 0x131232bc6a10cad1c5e10d836b0e2d05367288d1f029a38725eccd3102d63afa5ebc66908e52f2626e84df16590c2e29b830a82073b7c08190cc977f3acc287851d1d6205447234ba98b2e19d25c6c6af26b1070e77e9051038612425c0c60b1eca437a1d8c3c507612aae78792ec95271374426492389da2e023d3c8670e8e2a4a37cc38b15562efc2be89228caf114c09d84ed171a2e02248c5fb09210b1640586810bae161416286ca8b6f3d8c41b862687070e0c92644cf8f4e4a8a243c5f3090d0ca637c88551f6604ec26e84d1099e16dc32b83288b6b16d426a4b9b8d0a18fa432c60d1f85121e1cb88648207040c24348658d2e21925ccd27d06092e462c28686971f3ae46ec847d1d8106962ed81a4971b0acc34085b58dda16d25c0c13b251d2da6229928495472a8c16745ab8b563d4a5b3c15502c237f25b1ce1b0296393a551c3950e0a20ea3c2c4db0f092a561ac939a903f207c753487f90fe38ba439caa310e525a64b48a951d7d2a8e0b581611a0d251e4ab8e5088230aec8d940a98556466a041c083128e02a2041c41101051b3e55186cf1cad2d065718df1032a36a2589c88109152c1e0f781f91cfd2c0e15d86e506792c069928fa895ff0fd45b2938916e92bf610482fa95f729345208a43147a4e845174af995f22bdc0c38d488d9b1b346b1495592aa39a257cc18b15ed125e24b91fa95471b3c5514af79b2638840c28ddc8b2711bc1e590828547164c15149818d5e260436e4af39d7e4d347504aed84c2008c90f4acb959605d49cf4acb9c4205fc6ad46cf9596002c6db81831b5d1b2636786c90cf12b8e0c4818f1b812b3e6ff8d710316396a366cded03163902363c6c70d9a049c9094acb82ea05c46ee4ac99d9605ec6f44abd9b2637740bc8e5684f3020413c4aad81ce4c3a2bfc869101621ac40b85850afe19dc89749618b0a15fa4a0c96112824b3a2b0c5f50ac12a961c08a18954737ec0c38dc6952f1a34687866908d918260b08608952b25a40b08e649523196c91b49ab8bb217744d54a8181ba44b253fc06d259129f60f282fa94771a6c89f4a098cfa43124f4c3db09b64d124f3c5ff25d213524b7c5ff25d50d0687d834115290b4616889cf154a0d345744349869225bc54b835316350d264db89a50692273a4d9c6610cd21b624d8cab3158a0d2c4d6421f843e00aa4d3c66b0d5e1a3c64749998d0646c24c6ceab059639d24c5cd6d0322371a31bc62f0c6d261e2f78fa2930b34cc0af8e68924b24946e2497f9c5e054c6994389813e0e22483c9071ad525e64bc8d0702a637ea4bcc15f029633da4bbc62f0ba504be0978fce92cf378c9588e288c6f18dc2e9496192c205ec0bc8d9092c3376c0bf8d4692bb367c0b98e28898b1ba435184c51fa921367c4854d10aa3ecc771884c92b725fc6e5430b84360c2a42bc8570e1125560ba8eca8fff17643ff483f9baa20fc6f181791b3d253e33182fc929b06346b342699d0e09a41368d7a928b06540cb8d4c90c734a40a98e228b9b1734431818703163532431cd5d032236e22e6cd951bbe061471145cb86460d8220bc4170b96218c0be85cc927b24f462d8c29031a2fe249ec93d187a06045fa493d82e605dc605492fa62e2a2a039c92f00e64d22498c0ed21d1233691587670ee71dcc466448b857a0bfa112c6770915004611280109237361c6b244178262105a423c73b108d245e27a90aa8f2f17743cb41eb83d64432314c4f50c51244608a916c919b045446648fb8d6a23ea0dec1eb037923d63018fbe91d71a4484241dd8c2e0772473c36d2095235e2fe933491933a54704818f1d4522ce6308c4102ee3362443ced91cca05dc715487799a2315c0bb8c3a863b35f418e8d3b02f6358241fc17d0302351a407c1770e5306046ac407f901e051203cc07f00f20da458e408381061ca2407c6f321511e960b68ce68e9f05b466f4729929e0282333c16d1a65152e407854a8c3f1a5c8bd46099c9a05bc73044f98c1221dc4f284f913e518264fe8a0709da27c2058c9110161171608c80fc8817102c2e2815102ce33da2e2cdfb02b6341a2b2c9d1097b271427789c2886f10dc4ad8161126110de4ad8e4b0296385a21ac43502c6055c6fd44359c52052c730440b9a5a38a40a68e6087e30fc40a7816918750fc6650815118610e5621a883f02ae05b467842539ee618aa127c15712a9092e125894502ee05f46da424b9bf237140c48e6083f707ec6ff8dcb031239a2124c0d7207107ee4bb817102ee37a2058cafb171d026641681448067147c295884503f610e428980330a560e54127915723e204a408880b105ea03bc00f862503f64164254824b238246fc117824104920cec02b82e90131093e0588033072a036c09481a8813323d44578e711d0a3aa404c8e1c816300cc094803d072a14ac2899059095218940fd80b112ba0f4429680dd080e102c03a8565204610e43948111003e0ba417a82131e56246c45941fb872a14ac31283d1274e1d8a058c033025214ac28986f10d52406408885c5244d00ce28f83950a56144c0fd8033086e3c1a019c625097e14ac289905903f625741f680b1072a00cc4c282530f4a101c12788c901b64164918894d07e9093e12684170b96239c0b1893d07e21d3a0fdc3950066036c29585130de207ec25e40b1872a))))) (q (q (q (ReplayFast.packedGroup 6 0x31742b449a1943628144d08b27143d267e2b48a0091b3265c4d088d9133d197e32f8a30943b309454349d593aa2d842788b548b232ecc50e44a5800e14043568e5301220d6c2c884a487df0fbc5c34bd19faa2b0423b8b6c91a7234c5a94bc182662ede61a8a32976327147c689c09323275c27b8990974313dc4e24b85939a271488989c290b7216c4eb4b8393ba280c7c689ec93c727944f1900b13a52c8e4ee8a031f1e27e2568d38510d52b361cd86bb093d29d627b8a748c832d2459c8b7d09ea190231fc1350c7e2ce2538c13516f61a7453885470e9221b485f8ac494eb1a7433e8eeb1efd29c65d28b83159a04d41ed90a5217d295e512835314991eb65388a8f151a29ec52e84530cfa222c3d64a1d977213c45e64a1394de13bc53c49d5914626e627b899589fa2d2a4c9cbf914cd20c615a830089a313443a4886d158a0dbc2f490bf0d3a2eda268c4d110620f6c5c248e7a04e295c31f43a98752469423d869e90b7278488989d48b032dd450e84f722263e348378f6d13ee27ac2288fd50a02467450943ef8bc629d45ba867d09ae1a741f7885d10b62154410880b1dc649dc5d0909b132613f45d88459233a2f0430288e716461aec9dd85812345264e53a869d25c22b445048fd506da2f0423b8b228ad3001c501867d25e2215477189970bfe1a74976838525c231441b3836d135a11644dc847727763c244ff890b0ad1236633e92f110b6202c42e8821132223644d189950bfe3e2c3228459132613ac8ce8c5f13351a7e34f8c02972b48d458c4b9394b60f6c2ff86b7233a127c532839b09e6423c3054b2789ee4bb44358867101a3e1c2a384d10b5a0f6c5c1919d016e2e4a56acbd3172a13dc1ed84d10e9242f44368b271faa42ec5e8847715a9318627b896f25da2e1443383db2609317e2c186bb2345317627b87fe93d3296454689e914d9309654785ff1849222e09a888a94af04d4538485f90be41ac5b68ac1247e2d92518ca5720e228c262dc4f7149131667c5864513a531563c28a3c98a731444fe84f1140d314627b84fd13e526564cb8991134226544d184ef0c89313e7cc89ac976713dc5d94c2594f229bc3c28a5a980717f49774b63856a0bac20b82e912f624ca0b2c2eb184a246c6018b6305d21afc0b24bdd86962c5a5a0c2f525fa0de21bfcbdd1535002e367837f1682002c6d74c458d3a4db2612c2eb188a246a565c183168125364a68acb031e060c0cb8d4e959725345658dfb031635b24a6cc25189e25346f84c4f82ee06046aa4c259596395a5dec98f06da26da57cc007241d2b8e003919a8c0f181c6924acf949a0d4451749e7984a394a440c367159d122e440848a913713bc4f347778bf61dda38bc60d0e2d193e0988af8896b0f4425a437f82ee2b8a112c66904490216042837e82b31cec0ac464589b23db47e0864507b6193c96c84cc8acf0f242b342398cc208e216dc3b905b51d162f287448b3707d444d401d86da166a003c01d000d16062c08bbc860b4b04182401d8a3e0072626c929131d31264e289c9131e270c1f489c0988f0dbc4c74409881203748c2834e988b03b40a443f181ba1024829415d87e2315c614815d1899310e15a8f4118860bea099c13502662c4224dc49b0926168a621c6b925520b72583c2ab08e1230e58388c2959f2b3c0bf81751ab923be4778a48987f30fc0c3817b1bd930fe6de81751b552e665cc82fe811f023c0a14c3985f646f40f3490780d2432c47d426d84da1d3e48381630e9d30de0108019003e088c3994c358276290a0aac155128d15be2b78300829f053c0a64c2b8d760c025ebc65b17ad11ce1558472881f001c2074c25828e024413583c9002d30868ed859104d5181e0af8e5682cb308430341598d5a1a2471a414f829e05646ff414f829e059467d448b8d76122a5eccbd902de30aa49dcc2502de24ea616c22120c130ae0b68d1e984b38740ab8ebe92af493c032415592ae05546ff406580ca05840b58d0a896b11641e283cb093e196c25a4473872e1a5c239493b9c56055475f490d9c7a1b560b18ea0880324ec486426984d23a5473f826f1b0504be36a812e836706cc961437f88020dfa60fc16b1a5917b660f9080845b17b437983e5045a25da610c16125250cce3798332848b091412a85d291a323445ba45718ae24d0260fc65b0cc2128a0a9cd1b02a6385a60ec1571be130562fc85f7014d300e6018e48868343ec1a04c03829638525b3cdad02a633a22e0cd890b8124864908c0296c72d9c5b146098c123aea303ce0b029638fa1a0c34115b1170611085f9122a17042e9440f881e11ba20ec607083a2012607c35909d130369da8b5a98131e145884c05a1de22ba601cad906962ba22a5c5d70a952fb65f68b7e93cf114c4f34c0197222d5a5fdd2ed16ba4b9c9768b5097f32aa427984ef16752fde5fb81631c1d2fde6f681571c852aa697f8b3c8f6b1ed45544bf3872a0cbc6914bf189ca3f7a5f7c36505521fcc7484bed86a22baa5f5c68515cd040e15d810297cf19f49784be58c0e10761ce87eb104210747c88f5e8eef1a3425f84e31dfa0e5c3bb40a98d1a02a25f1c67d16121a145e94b6985521fcc68a47dd8bba2da426d83db012a1f725f0c0fb15812f7614c8ab881f703ec561423b8bba0a6410b823a8caf0d0c32b44c58a6e) (q (ReplayFast.packedGroup 6 0x472416743ef8a1a149426b85bd13ae281c4f28a03132e178c34e867d20da49da109c3ef010600b4222843f09ae084c4f98a0713ca13e44cb86a51342219c93b4213887e1134286852516c2290c554821310fd0fee27e84ff16750a1e7e8828705010fbe04185250c7d020e2718083093600b428685250b0215a2041c3fb093600b4286852508b2160404186bb093e0f14227876301ae0b3c032907b0abe290a041c4590a1a149422090b107de135c2cc86bb0426127c45981551e7e107c04182ce8b3329dc52a88d714e50fee24d802d0a1a149426b8b8b178e0fec5e585818b7a11042cc43fb8bc619f446b9013178a217485887e1101a2e9c1fd92430c1e1be4950449b89c600b424d89c48ad3135c5008569140d126e24d802d1485126e28685250936172c016850d0a4a1104109899510fd084e927821301da22fc0324213828a01cc81c83710425126e98c849a84930924039449b893616040fd45cb805a2d82109c9850426256a2c0c111059e007c88d449b88ae432c039445781ae407a109c1951ecd00b601689cf005a143429284d704261134225843f088a126c22c85bd08ae2e0c4c888790cfa1a7426b90970262435c9dd89ad13b2311c850445788f2135c4f089f11442178c33e901310ba21543f08fb32486115c27a89a288af3c9c76b8457077a31d224dc9d109362a245c1421389c6084c016850d0a4a135c4cd89d10b0227ac2cc899e8b03143429284d7088216f44cf84d71cd211644cd858111b227340ba8a088b7b0244729821113cd16666108090842700b429284d709c627442cc8213146116664cd84f913d5126e27c885b1f1a278a016c4e30059109e27b814d89e62992016c14d005a143426b8145084e11645bf86bb0b7a3edc24f810d078a126c2e5870f0b2a0eb401191c912f2293224dc459087e16645264427805a053424d81450a1a149426b8b7f084e1e1c717442796fe10f421f84411512109a4bcc4f712f1126e09a813b1471001e003849a950b001c61b4333800e0cca122c007048908b6003822c8153001c0544083800e020a364c0070d911b1e00386c68c6f001c31b4987800e261a51dc007147529c600393a892ef001c4bb407f800e01fa537c0072425299e0039282847f001c11f4243800e090a140c0070501224e003889286b7001c1ad4323800e0c8a1bdc00706f5174600385d0943b001c9af49e9800e44d2339c0070ce524be003905290e7001c8c847ad800e4912399c0070e650fae00383ea811b001c04646db800e4b5236cc00722a11ade00392508cf3001c92445a3800e168a211c007084509de003827681e7001c07942e3800e0b8a32fc0072185190600391748c67001c7a145d3800e45ca166c007059913460038f088813001c67a43f1800e3d321c1c0071edd0c5e0038f3684cf001c2e941dd800e19e20a6c14d005a143429284d708120c5c26884590b96293400386f309ae13dc538861707e2099c9dd832306e23bc40ee836484cf001c22c86f304ce1adc24f887312f20e0c92883648b9716645438a8b14ca2e4c27985ca89a3109c22684d114de4d1c53244d1800e1e1c379813509a2089c86b83711f0a407c92686331fcd0c5e29283170c7f11342258a88862f001c01685250a1a297c3468a1d0d5e466c9ac86d908ba0c5c18c83d3022201d406b807288130534016850d09ae10fc204842708b242c42e584f71499172e5c38427166e16645438a8b125e176c36d4599826a2b545938b76884f287409a8ad518c22dda204c525042710f42208a88829b2dfc016c4e309ae084c0a2802d0b320534525911317a6290421f90b1084e28f20a6c1450b3224a4292868d216a1abc1b093590db20c64204814c8b331434292934a805b001c0a2850d0a4a222c2cc85bd005a1eb462085ca805b001c2cc8b39116600b42e5c5cb1c3916f6292868d216a1abc1b093590db20c641a7c4091075084e286852509ae084c31f834f179e19021a7c0070d1a464c357919b26b21b6422e831706320d3c088870f01ae01cc2de8a488c8328f47c68a3e8c7f084c31f8a4f000e1bcc09a865f06462fb432048bf828641ec043855e8cbf00b459c463f800e084c28685250d1a464c3578a6726b21b6418c84091309084e00386f30a1a149426b843d087e11041098a89179e18fc22c919d27760c8c567865f10ba203452485d9117e4c4231fcbcf149227a48898a40884f292c52488d7148d084e0038441087e10f4379850d0a4a135c5448a8d08b21aec8ce93bb06463edc24f8a850b3a2fb45f1810d0852107c213887b0abe0dc417482f50c7e2fbc96b8243047e084a546cb39149e00b65aa802d16f92a2636b8b8c94bf001c8c945bd8bb217fc7c58a510b7a297a542ca5d151a2a2446b8a8497a724a45498a3e979f04d427b8a7517a62f3c7d6936f158611dc58c4bd3826a13dc53a8fad1faa2dba5e7c13521310ca61a58328976704d462e4b878bfe18145e74b85939e270c4e2898f09e226fc80589cc9647001c780499b8bb2178c4ed499189ae27345de867d1322275c2f18a091f4221e48ce89fe932319f45de8b2310f2264427b919d0bc63e844cd4b238d3a22f48494a31970a273a4cfc8d909ee267a46cc8d9133927ae7c58c5913d526863a38f871646216c33e90128b0326845188a0113b616044ce4a3191b2) (ReplayFast.packedGroup 6 0x396c4a48e22894f0aa4001447b88b21aec0ee442d8456121a184c48924f108161ed889a83a31a34261880708de26cc04d8bb4829f21e48f78a0709ea27c208bc5d3029d000e0018117023a3a6a08bc003022e046471e41178a2e045c25981d11192129c7508e091d46131c8ab8a7b02ae12f208bc003022e374408d82e91d190746001811d1d3612cc08b8dd1094e067c2164003894e10b4001852d1d3504fe1e98204800712a42538ea1022e37440018127027e38f4299890d03a21dec42d8f490f7a03a4286413f8006048e0708f328007000c07081171b3a3742052c4590b25000e0528e8d094e12a408b8dd11c7a14cc48681d10b8a1dec42d8101000615b47e580c58f060c243fc40a58952129c3b48781014a38f4299890d0ef615b2052ce8d018a345c3b887cb02463a943b68789022e374409280d9027e0f4c385820503d2082c73f8e6d006e0b2c8ef91d32202151474b822f080e029209fc0c51a2e045c6e884a71d421dc43e587c50ece1de402684ad08f2067c704815701d2129c750851b1d46131c27083ed05d604fc6c140c58ee21f2c3b487810c66013406580c5095a38f46c184790a362bb4751847b1d3118ce2538ea102da045c6e8856d0a8638f22b6c1d10341150e092858c8a1b11e447144a7894e147c74d44a7822e374401e84a90a4e026208bc1171c7a10b40e8850d0a3e3a8c74d847d01321adc45241178a3614b42938ea31d363a8408b8e97077a129a08bc51b1d4614b474d847d0a4e3a84641854306fa47642538e09078218cc7528d1722ca15b40b6808d022e064c1308d828c67101c90b45438a363a8c2968e9b0a4e3a8474c83b9094f11f464180e7155a31d40c9816d0c66360a216c42d1c79109621285be885b1b540e8898e84b30d144db41d1833a320c0e888e1085a06740e888e1094e37440be8ea3010e09642a146338ba6345a0e8c1d11d4606040bb81831b06382474a863301da0ba40438e8d02820cbc2d38e91059226ba319cc83085b174c4b241d183a23a6c216847909323a643bd83b900720464319830c8ef7032c0638d171822360a319c42d09261dec64187e11d1a230c0fe88bb1d4a154c08686328fc310b42498c83024e0d6c17682e50d3639fc0f88ea50d924812216c7e1085a47b442285088fc3074474d885b007a1dec08887e1024e01146c180c702fe3a5417a88c31051216e1de83b91d2e3a641be90fe905304644c447e1833a0264486477b81da38240b98d83085a03b470481731b06007c90c41d183a247dc8f38e09003e05cc90d8d8284b3030c21680ba83a31dec74a87e119063a8c0c081771b063824076916f05ea174c68b80cb11863a3468b89651d3200e408c81a713121e0412c83bb076e39b475281d11d2d1f863bd82e91d291dee0ba81831c1247dc75146d18bde2a1225cc2110da1128e08686bb0972128a14cc217053223d2252cb2b09e22972135c77b0976111439f81f30d1a11648ed809d094a09aa3c9c05b00b206a21dac8b9076a22b23c3cd991bc2061471246758d5e19d23b1c9cf0e4f0d144d744b7896e4d42392c92b16491c3e28186f88e1b12ec01946f9813214ca11ec50304791b3e7198a6e8a17144428580828d6f00f47a846598f32208a31fc6f30645183e53885750df5172e33e869d24c5030634e89610709022e834808b018116f6356868d08b207722d5c58307d1166629a85851051165637783228b0318c4133402d8e0a1484016421984321a4c272852b0e1247042c0852d127116062fc8c151809086627286930a561c242fc85bb0e1a47042f584b30b0200cc50089f713b626a419f8219219226ea10cc45304321ad43938725133a0d9c27588c08b0314ac80685eb097e12cc25489d10aca272c4e69103138d15a662289fd0d4228822acc1250bd913e626e8bb2880b3bec6138b90843f088c10f43fd880a0ff41334117822e039c8a044b589ea13dc5d5449b925626f44458b2488832754451441f8a1602621fdc9551c5d0fce7658e5b02fa377a1f7c4bf0131002e3678acb00150a461fd8290862f17bc18b43c58d6e3fec7f4434f86b61b72045c08b04cd06662788df5033102662728098861742fc10b8ee885e33bc45604207a4d617e411090f322c61964035820726d5084e4ab815482cb086c42586550f250266016850d271a107c041802d09ae149428680990a4a1434271915706ce211437884d7170a0c8c1f94099a13e406c1b390b5139e272c2ec85588107084c016850d01060d3c9c684e3013214942869059105a21140b28a79150e296c5168a39150624a443e85db061505967e8894d082e2dec17482f1059e1d8c5b1897b07a624840b240998a4a143404c4083842600b41a7841f09c614349c681450a4a143426b88451fa211044948a4b09361d8c1e28083075b116496240838cfa4164041915721be0d9c42a83ef1f664cfc1d6449b828a0b3a220d319082e0b3c06e80a30ec6007c25a81108107294c536808314d50d3e1098525005a107c0a290b506c2138c286924726320b4c1a78764883f1434292882d00590fbe5308a55146e28ac1a585aa875b294451a8a290bc64012109c525274e00b2041c8d714d100b6041802d16bd020e1098083088a10fc226802d07de084c041843f0896143429284590d763edc24f810d0e1e16541d680231f0a))) (q (q (ReplayFast.packedGroup 6 0x114c27784c481632fcc034c74f032e370a00ec5d7138d0006274835904fe01a419f8f9707da000400e80b1063e0cfc1d383e514662c3409983dd113610069e08b0e87cb16c451f84f30cae182c3728a41204229121d3cad90b6228ba18fcae10d3a17fc5888a430566260a058cae716ba0e9c058831e874f292c1b68b18863f4d9c43387bb172902c625a8a6280d30d6419f80b0800300740008c0f13a209fc5278b61028a0af47cb80690c4a2c7418f8b0515e22c242c183e909ea38b457a90210b390c7e5be8b490cae4f045aa42bda7821422000c001181e2c7214fc609040f05bc48d4001803a24ac18f814509ce000410c93b1132614241034001803a139c35c86ef0c7a3b7c30e83a707ca0af40004207863e0de403c8e20803b10e400e4149911e058c60e40b18986263a034c88b0e49007613f801d0bf201a41ac822105760cec8b18209040e49ac8e88525152901a64df801d0c4a17e437780690cb6198c34486911b4e40dc9348f3302920a7c93880b1028a100214fc37900f2348c3838874829340dc79985d3225a028c533829f0042007c30d8379147a2e644a681270a020442034c01d0bf21bbc37c85d3053e0de451e8069225a3ccc25781270dfd01a62e9806901b240dc35786ff01e6052237fc4af129a47944f4429f8c46299c14f91c50e091be600e86f90c46051437f8aa28e0b188c40d46ff82563ccc8dd80d3238a4bf237cc37900f21be479990370e76051443146f99a4621d43828f6682b30864818401d803a09fc56d401d803a0d645f8401d803a26fc1a18b0a803b2ce42ff85f90df200749d789dc803b17e400e93af163d007600e93af14b100762d8801d165605645c446f98bfe1a744df8b0b0566260c51e46f58a02127a372c5850bae1f5a371cc5b16b501e603c8c99149d1b5e0ff8afc8ccf1aec51d425f8126097a2f2cc0d094d16e694c851d108915fe2e485c301ae10221e6c357079a149478b44c189820102288c69b0afd006600c85108a1b006428641d18032074220fc019083d157600c86f8838700640e1450b8032142a287c0190e1d00b600c802c843f006410f40838032020a04cc01901310fbe00c83ee8a0f00644534473803211ca265c019160d124600c87768153006405443e780322c0a1c4c01907110f8e00c88aa876b006443d409b8032026a1d5c019092108e600c823880230064008438780321cca15ec01905790dae00c872c865b00648f542ab80321bfa126c0190dc9084e00c86e2833300647e6414180320e1a064c0190dad028600c84ca80eb00641f3405b80320f8a02cc019055500ae00c802a8083006403a403f8cfa176437b885d101a00f62fe85830c4d00ee8d085068037084c4b44019913a032400d8019007600f43c9832d0756143c28a803f028209344428041007a055c0b18df6807f03241d5850f007e1e4c442805900323444050403f819200fc28a83aa807f0dac49683b506d6016c1d587410192143c196879309d62214020801b003200ec01e85ff0d4a1c54433886d1f0e1d1c3be8143095e09341b3855d007e25cc09a8198807f22147bf85b9007e23c22aec0c909d622140b489270e96244a1dac05b123d0eae3c9803b007a344446d432d9a220ed41b5832d076a1e4c1b5805b007600f446d83ab0e81028687880a107290ed69e0890e86d71e4c00c801b028600ec01e80c90e4612ba196c0c909d6016c442895912a2258c4af813509ba1ffa064c793019106ee3338ed8819300ec01e880680bf06446db405b8f26344402d405d82fa359a02dc7f9105621e4442803b007a227420b88db0a1e093426e896b12ea21e4442803b007a0324450833f03760aec19e8367113a236c20b850f049a137426f84eb0aba219c3a387b9121220ac02d805900ba017c21d850927761d420ddc8a1067e0dac06482bb0ff220ac43c805b00b200ec01e805d00be088419684af120a22dc45888b5112a1aec30285e523ea10fc0dd436b81920aec442805906d60cec616883a86d70324442803f007a00ec3fc882b10f20cfc1b5841709d60ed44808685075625d422288e7127d0ed648c803d0076105c27586050d4621e44428fc312250dae357882906ce1fe4415887911622ea41da40c990f21bd4450836b10fa03221b5c8a1105621e437a803b007a12bc1bc883106c503263fc882b10f2221402d805900ba017c45b88b1113222d4302834b0cfa0dac44b883101924b7444a436b910a0dac10d853f11512286442883b088a4612415d38d255a2214020801b0032140c2828737028620ac45688b1114a228444c88a9073a04ec71348ad8032006c0a1873700b6016401d803d0352236a43ec03f06c121e62f5892684a717fc129485b9dae4e9476a45af8d3a16ba418c21d0542185c7fb482b8d6a0dcc414c2bb120900fe01f803d0d5e0c5441847238e46236a403cd11082d1fe6020803f0c22443a04ed155210211bc24f869701391f8627f84f517991f2e39890588f7b396c71181771d951e2615487f300051e0e4e68b7b06962c623bdc93513591de646884a684b3248412c89ce8c67183438e42599242096431946d58c020f6420d46b7843a0a8485991231fcd154e2a981dc8c6724844d745118a22107a2b6c11f019e20aa2a2cddb02da33aa286c3e5003e087c4bb44c393a227142d889b68953) (ReplayFast.packedGroup 6 0x14bc655404f97aa14ec29b852d18960144235846708c627a457c8c9d190a24cc6488163017619c41658c6700a607640278c7326163292029c1630f1e1d4c3b4877f18e230bc8fb8ca30306068a028c52d18962f5429d85370a6a324c028807d02020bb44f48c7308d232740b1805303b21e3c3b487550b8a0ab4072916f192d0406649807d00a214b4625853b0a6e14d464280bb02021a5c2348c9d02c6044c63981d90f1e1da43aa8c71055a30bc64b848f23e1044e17088f918cd040603e851f08e902ee5ea81ef03fa07d46398ca518ce0bcc17c855280fb03c4184405383da31f40978caa80a314b4625804317aa14ec29c85370a6a0b0c34d893305da27a46398461193a058c08087670eda1d4c3e781d900a60e42027cbd50a7614dc235846313d232140fe81d918e60bcc17c81dc8087010c08c8c4a8087010c08e8c9a8087010c08a8c168087010c027853b0a7214dc05d8bfd00a203940768c2f00fa046c0078c850f1e0bb40ec8c7280a30144027853b0a7214dc8d5916f08f2325c1d187d90f1a076408940bb80a2013c29c853701a602ec8d5916f08f2325c1d187d90f1a097c089cc7305da046c64240bb80a2013c089853b0a7214dc013801f021e227c05d8263082a046c64282ed05de31cc0eb87950f520e8464b83c70972125a12fc53b0a6e0762106c20d055d091e123825f02fa060467585d31a81097e55e85d31a49091e72b8dc11a06064c2e98d668463009c8f1421f95ee071e0e3818d031235020e3cd55032636ba0d2c6cd02ea05fc6a840b38ef6272a055c067107a1e5a049cf791385015e02b89d104622ec44e7405780ae0b4c2ed89c10afa4a8404980570e1a08c430080ab0a0602ca055c8330fca20d47c3868d0d521bc41ec89fb016613ac20c841b073602ac39a898f140a1b3c28d8e5d11be46da049c0570e1a024c059c76505a61cd41bf83e28127015c38689c10bb60b4c2be92a1106a3e1c3ef84eb0d1a0f6400c89c509b20fdc43084cc80af024c1188a1f00ae13ac4e081a5135a140c4fc81c70fce3e1c05941c789d60f64300841907360e7476f8a14834b069428189f8834b1b9c27583d90c02176c0d28a150f9a0e7420c87e90fca3d8c4198f5f04ca18aa0d2c4eb0d6218640d2880501673e3c501409380ae08c44e08093135a02cc27583d9038e285c123850313f5071e31084eb07b21ac40d288050a0628144c789fb057a071a059c9c109d60f6430085db0a06263c059885d10aa1fac4068fb30832189c1cd857d0b0620244fa8e6713fd02ce33e80b2838f11dc1d3409380ae13ac4e080930cfa263c05686d50fce1d1c059d3a31389024e11889ce80af2704118805707da273c4e6867b11ad015e02b91951391015e4db861d1392098c1ec85db0d621864826836700ae0a543bd89cf139a41fc33e838d135e271c34c830f038e0e2c2be92a1106a1f7c3a383f9273a024c059405784361bb41ec86010bb64a3447a883510661efc3ef8ee70f3e14d495d8271138e0cfc3b1834903a617d434c81c70af60e2c1be805707f2087c12f43b3a6321632118c23107661cc48f94231889e27341d9844f1382139430586e9092a1a4c9cd83d90c02176c4e3849d134a19fc2c285990462152a305c60f23e50ece34984e5067e113c4e083d9139a127430583b30e621f2c42b89c9048e270a1d9c9c5067e12744e683d90e62140c384903d131e270c2fc89c7048e114c4d2858513921ac47b8836707660d5c80e89b687670cfc4d783b31fe6313a305c9c1089e0cfc24e89c509d613b44e1873110ad12764e8849d09e6271224ec9cd13a21a741ec85db0c16094c435849d101a4c442be85832296272224ec77b135a2a5438b89b6889f4ebc272849d0c4a0fb439d84bf0c8e211c070844f0ebe0f4c54b46478862142224ec72f0bf21894323849d0ef6000a323c72f22b518f628f837e8c3b4a644d6460f8e6227422f4c16d2455175e6778ce502f2342a195c36907ba13d409e8f190ca6191c3268655065515d64e0839d1391027622c809c86ff149c04c42bd89e24e0a0acc159042608ee2f5833f26621a4c43990d709ce0af42ba837f149e263c47782a91492289c51288a317f6000c435851d0f363a74703815b04750dfe15e90d70bd64cc42eb837f181915d653887b30e761bec7cb857486ff435c34984e726621fcc0ce887306fe2d3c4e58ac10d4a04d41b785e90336136c31e8b4286ff435c34984e726621fcc439837f0a62403430788cb0f6e23422ebc2bd0d26139c2f5933121ae0aa443988510bae2754001851d1d3a055c703460fa382183a2ebd3310c390af634984e70bd64cc486b82a910e621442eb82bd1ad218764d6833f139626944d789c313a217fc1b782170bba1c74435879b101a3f6c03389c7036e23ac81e42bd8d26139c86b8873266230343f984f70c3a2d3c4e58ac1086a04d41b785e9057a136c31ec4390f69187686b9331181a1a4c27387f309ee21cc2ff877b06fe10d415e8785087223b22ebd0d70bd64cc447793310bd6435c1548d69131d174621c899289cf0dcc1f38b2285fb375c8dd41c98576435c1b8847722fa07240378f9523ba0bec82182fc87c30f842e844c5983e3aea25ac16b1a650f9609a905a874f2114398873527022c6458d8b0f0cfa28cc9978b1086b311c42ba846e863f)) (q (ReplayFast.packedGroup 6 0x25c200dc06b12f9003600d800d00863942006c51b0036009c02680491d7200346ec80e7022a2e3c9688840804f32b42e9801b009a012475c800d1bb2039c28d8b8f008d006e006801b004e01245c7851b083e25a200dc0270036012475c800d1bb2045425687730fe9006e0248eb9001a37640738115077a0f0401b8eb51d86006c28381090eea1da401a87ab122100d68ae88cf08062f62013c027001a23346ec402780923ae40068dd901ce045401a8479171e11fc75b80fd0eda00e48e98026807300340248b8f0072146c7284039801a37640738f49033a012475c800d1bb211fc75b8b8f12da05c40bd84331c3a3acc01c902a809301242968e51008600346ec80e70a3e475475f40498a5a39440068dd902e23874728800d1bb225b40be87c71d8100e64a582830092000a013c4251d690036013800d1ca2010c01c805100fa06843c08769009e00347288c7100a501f600681191ca100e6027800d1ca200e4760817700a747c470e4051809e00348f889468087032c0218d1e809f003401c804b89661572013c00d00721572006c0270a5a049401c852700963874076904321d2347c5ec8eb90a4e0474237809d08b20e4c1f6836b0872127c5ce81e92476158c0ef8d8f1d0a48843ad876b0f2203f400681d88097149c098893b0072149c75f8ec1098e2712013c52d1d7200e4760819f1c3a46ac01380f10a4e3afc49d838f0ee21f142c983ed09c101260f68e848073146c01c4045824a45c201cce51009600e49c98e1d00fa01444c7403980723adc0258aed00723adc0248eb9009e39440298051008a026a024ce511d52047c01c8eb70096014c028812923ee387402481a10efe1d840578d8f222210549068027022102be1e391e3004e479a024d1f71c3a0f1c0258e5102e6479c1188d8e807301447288cad007202bc09491f71c3a02ec75480bd02e605d48f391e51b1e3acc012801f01de0bdc0ee85b3000615b402483bb0f56161c76140bd815e47dc70e80e91ca2014c0288f48817702bc8fb8e1d01d23944029805100fa3d22057ceb90772394409080390096014c028809b2726387403e81a10f021da41c780991d7d01f60ba807c81373ae4728812113123aa47288121034e03142b9407d85d23aca025c0511ca2014c23c848d09323adc01c8eb90772394475c812100960c32029c0cb018e347c6088d8e80a305544988064809f00dc87f40478a4e2f6463a4043995a033c0638e911b1e0bac06885fb07fe09042118277017900de1dc83bd1d6e0df475a40158d663eda007c0371936014400a8c1701ce013c64980350a7614e402180310eea003c03e8077243a2fa2021c0371936014400a8c170086014c625851b1946064c0c48bfd185e011c0438261192d01f601b8015182e1da42f4837f193900de01b804f1926119c64e8015182e14b42898c4b194612049048c97018e451c2148bfc806f005460b852d1896014c01b810a80a311e403e40478772011c028407d809e324c00a8c1708fa11fc6518425192d014629c853708fe0e8a027c5390a6a013c028881d1935014602785390a6a0e441e8807d189604b4070804103d20efc1db8051194a325c3c78507240e3c8c64280e518cd01f603e8053802a014c60b407d806e00540828c1680a705c40bc817d185e2ff43e38ca2809f013c62587d30ee2005460b8043006e450a027c7d10f1a013c028c537077a0efc1db8c9b194a325c09680e1027e481c63981eb18cd013e02780511935013e0278ca30a3a32aa027c7550fee005460b804308fa12b201bc15f0296058c5f48c2f249e327200ac043002a31cc03e812705d232440298c93006e07a40f881ed194a31f40cc80df01aa036c6258bfd17d2057c0bf826f015d00de03e8037041214ec29b801518e607643a9877f00a6324c1748c9107961c2c00b8c4b01ba035c5f48bfd02fe4ef201bc53b0a6e005463981d90f1e3c8c0298c9300fa049c0278c9b0a6a319c0de822f006e0f0465282ab042231f43b7823517d100de29d8537002a31cc0ec878f1e4614d463381bd00fa0b9416f87950fb61e340298c93024e00dc021874d0186026c652858b0b121af414d92c118f9014e0278c9b077a01f41748c91024e005463980430a7614e429b80530fa21f243e9878d0faa1dc40ec81db03e207b4131826f194a31f45fe820f01aa0f2481c8c97185e0e848988415017a2fa203ec01518e6013c64d853b0a6e32140f781d90f1e1d5405d807d192502ee642801518e607bc29d853703b21e3c3b4804f19361e543ed80bb194a24cc79180e518ce03fc2588025004200dc02180f9020203f207cc4b10aaa0094010853b0a7214d407c800f028630bc8b58139026e2c8207fc4b1004a008402180ff020303a40a18c2e81cb14ec29a82cb037d01f629c8535103900561768c8505f20bcc0278c9b126600543d7882500fa324c05d8ca52616072c63340bb8a6e14d435f81fd0782162a03ec04f05da0bcc17c8933190a0bd464d8bd50a7614e429a838b077a0e443e887c90fa61e2c3b8859b18ce06b442c82e111d2499c34b81dd199201642b38077192e00e43a180e9028a30ba00acc8519362f5429c85350ed23c8c3aa859b18ce0b8434b81dd002a207464940158d2e321464d839708ca155464e8495194a1b7c35f801480a714e429a839080a3) (ReplayFast.packedGroup 6 0x4c2f58a4881d33ef47ea8a4681cf263c0098a491486137405a4015949e004c5248015016b17ac526401581ce13ac05a8a3f0026292452188191482005451e900b1092292c0a98a4481cf02d451f80131492290c40c8737148241642768a47073a0ec476a40b5802610fc524403d8026292452185eb096612fc5268a41149619f400a8a3d267a00d621f8a3e802b004c2228a488027004c10c8a4d148605c45268013148612cc25f8a410066292c8898a4e8027290c0738a4d006a29040098a4f0bfe349c4338f87002a28fc99f898e802b004c52780e7149a290c01a84410c8a10e451e4013802a20cc0098a4b01ce29342ec82d305b215f49508a3e806b004c52586ad08b2005442a80e7149a176401a815f0df900d60738034802b039c00a8035948605c452640159dc63ecc0098a4b1486005452092e7265a293c16c8a3e802b004c525868d01ce29342ec8a4308b200d451f8f8b149e1bc43b289e9002900d60098a4b0d5a11643f78ee30d1a039c52685d914861bac16c90b10dea293c523839b074a3e742b5883906ce074c2be84b7087228f40bd83db00f249040648623042a02d4149401381ce05d442a80e91e223ecc42e880d149a19f42ec8a43002628cc4c78c4d018e137419484cf09d60d9c826803d148d004e0738a4d0d7a290c4c784dd0026138c01a8a412042291446a846f0716073201ac67d0bb2290c114816a8027039c5268a43131e13740ba885501d23ecc42e879b147a0f6c07581790d360adc01a8a41002604c47dc9291144e289452b92f682f3039c526817510aa03a451e80eb1486263c26e817911ae0274523852520b105ee22c84d082f3290c5268a3d09b205d442e882114820ea457d4175949a19f42ec8a430dee05c626e898e81d3293c34e8a431dc61fbc976935d09d6110451f84592162291c566869e81cf1bbc52180e7018e03a451e91c109d21cc4527800106ba0c8c5208171113503a6073898f1486136c27280e9018e1cc40bc8a4e81cf039c272815881cf263c0a28175149e1cc434991c1219e28f427280e682eb263c09893c102ea29020bcca4312de4f0452041758bfe290c3c2889b147a05c61ee816b887228fa0afc98f159e168c62641538b2e19d2082c73f020a1b82075c4eb0a06290c8058a408063149c28d815f026200c4441898e8063057c096816b006214c4698403182be054c075847d00621dd43b4838e82a7057c0928153131d05ae6958157131d057e0af81890a62146c699415f824a14c46774155998243e48e3827d0bde1eb20a9c15719d9052e56b80ad175904fe0e38195032e063c69b41398d76441c17f41379f4e19741af412f9ab2064c6da410182023a3a093c4c502da347208dc52912fd041e80184dd181904060b68d1280cb08848c382210012485c93380d9035204b41908d9d066a0194180865b0cd21032032c5a710a6020417081ad08e5002603284bf0011019600480650202041c29886e0820f048c080c06500121bcc080866b0b7a002403282572332041c34782e0820f002403281010442046c21e825723322454335833b24fe041c7d589a6823708840328009020219ac19d8fe312a6466412b93192196269a080c065001249941108fe3122a466412b87ed03620cdc1b3809902360b9c18c927f076a0b04080411b8362088419b82e9028d0196004919904ae082c1e982211fc616843558065013214cc36985a70012466412b820b07a608847f185a10d56254c0328099122a0b841e7846e80cb141c29886dd24d6161a004c0650b4e0022089c6e316f102ee08984a51715002612b919905c2088408d8fe3122a0024105913b051631b45eb4009845e46641108fe300ca046c05d92650e82095c17088c30d72002208dc06524ca08847f180bb122a466412b822f0b4e0b849c7859d118a1d04004caff000600347578d35024e03340b5811b226e0022093c2c9001904864858a0b16e90196091919904423f8c932825703620cdc19d82e901763bc43a080650492263a08fcaff169e2d0c5248b5b07d22db208cc59114262a3a08ac52d08dd044e59584fd09de2952088c39d09f61e1a085c4bf09ae1cfc222810b22aa3f72085c68d06b1042633d89ce820b113422580c882070a0c8f0410193a2272c4e389c9138615d488440ff8bae08dc00140fd8bc2266207cc6a508a6415442a86fd0b5216b4820409f8bf61a6c82f809f0446132a04fc5fb20be097404f8059261903c64ef8057143503be2bd922d0af103a607385f9235d039e1f680e7033a03a4073819d127103a605388ae81cf0fb4074809501ce38dc45740e981d2136c54e40e99cca039e1f6903d1bd6086458040e58bfe1a943e140df855202cc00140db8d360b8c49940bf817e185420440d5819e09b447f406d80da0742067cbf30581032e0138942818f2f0445e40c586961c9a061c12d0ab102f626e8a7481771bcc2e040af8b9e15fa04dc4590945009615f802501da2e6203ec6ab0ae101ae1b8810280a71ff416240519e9e103a027c6631aed0136330866f0cee19a422c889305fd012632d894e808f093c0a940158a060052021c0271876301c0238c5702e6010a023c53119a9010e3798bb6804f009c02185d30de62f02021c0271876174a01cc9930a12102a01bc42f050215fc211403588b219ca013c3950a62)))) (q (q (q (ReplayFast.packedGroup 6 0x272a046c08d00c6004c35a80170e6e149439a80b31b920d9c0778b5d16a22c6427880cb0c96421c4e640ef8e6a149439b801700c6023405980130cfa032c5878b11265e10e458540cb8026018c04687350a4a1cdc00b80b30a0a4a6406586030bb203bc4e2810f10ba21547888165087226fa087c73125e210e408440ef86961d7435340cb88722ae455d932f156902ce2ec80130d6a032c30180f3021e2c445a58b3d224a086c1b480ad09f62b8405982cd0c32116c4e280ef26fe074c13a410f8cfa1764009810f161e2c3411489b6821f176410d8369065614fc4e040f396ba2c641958b448197176437380330026032c5ae8b5115862c645a284f10c420ddc94c803b0c020f745b782bd0a6e201440a821517c9032e019867d01964a6401d84eb0165032e2ec8ab715722aec11489ac816719f42ec80b3162a2d6419489c8816717642fe858301662d2c59e85b7260502ce2c1867d0bb202cc5878329138502ce2ec801307d22c341948c48811b018c01980130d6a1cdc29287310e6a2dec0468ac506ee4a646e4803b16e2160c469408d8e62018c5a980171636004c2928145018e273c5af84f1011a0c9c19f80b3168e02b43148169019502ce29287310a0a10e471484db166d0236009873100c62d4c278801716361f043a4892307ca05e2031c013002e149439887350de2140c94c8063064612cc1d6839b011a02cc5bd8ac515d20acc5af884b0f7e1fac41089170d3e2d1c8588b708167140c25983ad073602cc5618aaf056648bc1a2885d10aa2084788869f157e41341b38325027a2aea059c4d315ce19f41b4821b15c214fc4d7408d8de20c8c39885250e6e005c03185032532004c98f8ac115ca44942f185df166640845b240638a064a645598013013626dc0a2858d02e900ee9258edf02be1a5c7f2402b8bb200ea00bc7310a4a0dcc00b8307011a23ec15d87370e6a1bc4059904d0c32145401592bd01da432c7c2912b011e01c411e833704ce41242fa836480571bc447d835f03c6018c35a869b14de01c42738619005611ba059c73106e6005c183808d06be23ec15d86b50de202cc39080f3020e1e64090837481e70aec95e80ed00de439c047902f1ff208fc1b240b38e620dcc00b8307011a0d7c47d86b525324a24037d0cb00de21ba046c35f11f642b4281810f045641347d3928924ea44ac09b87990b7624c4100825b0661017e327821f00be356a00bc08d056e0dcc00b851d209a1bc435a82cd0b724a240598b9900423cba059c2b70cbe067a046c0170a3a1cdc39887350b723e9c94492750b76006c94b928706ca04dc47d835f126206ca00bc0b306e61464826808d002e004c94c80f304421ad41af8fa70f3216ec0b9820110dd05ce69e893104b503ce28c817c8167023400b837300261b340d28e0d02e63612046c01706e602cc07985050a06209c815808d002503ce0bf928881674a6486b90ad002e1414483901e811b30fc7068dd31c8100ae35a86f10b7e4124404854f0aa2023459180f3070200aa00bc519016605f439a83730b3e17242dd904d25324a2415d86b5004a40dc6d3814322fa02045cc92c10ff6005a0bec0b324ea1cc41b240b382fa1464059929906e6419c39b852511de0aa44c7927b11fd02ce28c817d016605fe94c80632055041e15b82dc816714640bf817d056e0dcc39b85250e62041c16e8373209a419c34d87370a4a1cd417692990b3e49d418882a90b7624c4776863b016202ca083d29920ce0aa44a08107063905fe0be82b706e6419c34d87370a4a1cd4378817f209a186435881c11e5a4e4428a80f3028244ac133855708dd05fe1b9817d02421e640bf871f0a0608942d1417f8f3243547a282d506bd048694c837320ce1cdc113862124e6071429285150e3e168c0a0846f0aae1b6a059c9ad016604842ad417d86e60adc19e837520ce1a6c39b85250de205f40bf806320d105fe154894d095e0d6c5fb81a501663a220bec2b706ea0aa44c788ef1ad105de0c4818d1a8d05d621a817d16be05d40c6817702ae009c6b54175886a05d426f8b2d08723f4459e80ad02c6353a0bec13509ea05d426e84db02f32d1c21c8b3682eb009c3948df882e302141224107820e02ca0b5c4890ccd0586555905a82bf1ac437883771dbe07948a5927111ca012494f83f12451054e563815302be2ae42778aba82bf3e7455f815321622adc2798aba82a73e7455f936721a61c647d78ac115861a9455b8fbd1571045e316863504cd035e0b0800c808301042d340bf8de63fec06b83eb017d0106226844b008103ae21f850881d300649c540e7985601061888313008102d6858844081230d8c006404f851209a44d6403d822e236a01ac881095100161de8004802b030c2c64013931e039c00a803d0026292452180350d1a013c5209347147e02443608a470876181462a40918026292439f8034809f290c0098a49002a00d405a898f01ce1164356804f0e7229340af884d0e9603a451f404f806a1ab422c80e7007a004c5248e53012207cc7ee86c90afa2914027838b039a4f0452640b58e2209ac2204035802a004c5248a43016a13cc01a40b5802a292c07380131492290c0758a41222602d2075c01514961a740738a4301d6293433e90970262031c3798a4d131e0054521832321ae2b3c4328a2681d7) (ReplayFast.packedGroup 6 0x1ef41fd8183031e37fa0bac4b3013105ce174893282db00041a4416780221acc28188191086078418190590b761724259845902da0b34000836102cd05b600893c482cf37ac943808d08be097406c8d9c82b737746ed816d02b6059c7c2854501b20204799827b22aa2c4a0b6c1671bba377c008852f0bda314a0b3cddb1bba306c00582471b823e140c081671a82021c7978457087a10e484184b30a561cac2b2415b983604fc6d785d302b633aa0b2c8272056002a0a8c1511852056c5ef415182a2059c5ed41619f5a42ea021c6c50085057e28c812082b300045d287b9173d05360008b7e829301e40a4413d89ba2d82090c0010a02142c09080130a3604ec006907b1272448c498865082770cfc4b4413780022d7a090c013000204842858137004e112209bc1210a02047c891851b11b50486000850b0a8622ba08fc15702da33ea089c931115d03ee26e8bce81cb0044006408d8002023206dc011274d02de3209278806f00dc14340a78b02097204ac14101b5015e000836480a711dc4e4400189ca000481e805304321a4c2388aa508dd015602b89be80a700048e040339e1e0f92000c03300aa1cf429280110e7600043498873266202dc5be8b61154e039459c83db00a62dac2f8849513a2136c04a823b0392029c5b4405396aa1a845b084530dd62bac2c28053100620dc3cb8ac721ae11049b140e5a6622a9c4398b5515d617dc274833f047645f4243931516d63fcc5c88ac710220f8423b87ef264e2d2205bc0010a4a4cc4439803300aa004439d8159026202dc56f8b5115360394595844125da21ac8be8817090e2e445a640e5969611040b089c2816f01542ff80010e7a149499888730d2600cc008873b016e2b845ae868101ca2cb407d935b16ae31bc2a540fb953a2d7457085f108822714976886b03921e6c97c8aba81cb00042929331153a1cec5ae803315c20564439805500221104976886b22fa205c2438c00816f1494000815902620154019873b040a226c1ee80e5016e2cd421c8b4481cb2b7421c8ada816f000434980550a4a056409882050dd2114c2ff8d2710d21a9402980b70a4a125492c8b2e816f1ba422980550bfe349c43486a50a4a00040ac81311136014c1eb85ad040a21ac406933100661c0c199832f01ca186c21c80b7166103961ee8b29085a2cfa000c00101ca2c2c02a8011163a17fc58889b70f0a1002072c0010066015429280110e76044c0728b7d15d6274459c8b6105661a0409d83db00264f045aa86a108a613c42da40e58bfe03ec34e80e515c2271415989830025044e19f8fdf068103ee5738b5d139a0d0c072c5b10025000601980550a4a00442fb800106ba3b82019c2b5002209fc02a873d0e7603945be8aa70bba00cc1ab83cd090a4c545b580fb0f2e20dc36188730d422d52019c0e500222d8439d801101ca2df42ca8b55163a09fc553801300aa1cf429284f1027a08644e881450fba2ce499493150a3210d40198e2c81cb004c13f80550dde0394089811f0242219c3dd8323161e2a6c78289c282431a747b592ed06da13dc588411f81ca1cec377811e8227015413f873d0a4a1cec37783570d2a22441e6848506ce16ec2ea80fb0226047e1918b5082270ad434e838510d625844068b4d153e1aec3cb829915fd039602a85ff00260ad413f869b0e7a149439d86a509fa1c5443587a1101a03941ab88510d2a22441e6848524b204c41b385d501f6044c4b08a9f04e620bc3cb8b3f03a615f48a28afe82272cd41028b5c81cb044c35280550bfe004c27e871510ce1eec13f869b023e03947828a9924b20cfc2d88a9c81cb015434d89bf138a496419f80e4823f044c58589b700aa2c445e0889b07ba10e4586411380aa17fc0898c09136d044e02a801304fe044c4e280c70409044e35285ff09fa1c5443387bb1e0a1e1454e40558e7a272c39e8055162e00445bc8013023e2b941a18112823f004c39e8055162e00445bc827f15420d1c089c5b116b5015615d8525026e053439e815f1666272c0908ae5026e4b34550834d0022044c0098b790e762dd434e891d02622d6c8be811f25c20dbc10b886b10ce205c3cd8f8707be08644398487169e2d940e781b90bc23f6c777868726e639cc14b83bf0956015208fc73d02be2ccc2fb8137259a048439d8ac105e211dc1f08701039221cc08f415f8e7a04dc4e5801102262de439d8b750d3a14940af813116b6004c82d83db09b61d24324886d06de2f420afc2bb029b08ec19c41378e7a272c008811300261cec5ba8b7906ce434c4338f87026e2ccc1f28b5a826f149409b823b09d104de39e801102261cec5ba8b7906ce434c435879b06e22b040908ae50a4a0cbc09b84e9166504de24a8b6513960c6c9988aa08243004439e8b790dd21cec5ba869d0a4a1a6c13f835711220f342429259154217545b28be11666004c08985350c1a0c2c1ed8b5a821f043c3f08ba5084e2eb2087ca79029a2a3a077c0110e81032e81580268167067c5cc40919bd6006c2d2408d86920242031c063159239a2031c1950306372a01dc3fd08dd00ce53f929f0351005e25980328023018c00986b5002e1cdc2928735011a2dd498f8b17169e19f45ad813d09e202cc560862106ee4a646e48515168600ec1ee811f16da46dc008841c81672d6c10d83690a7e)) (q (ReplayFast.packedGroup 6 0x7cc04f82b3022a05f40238e190a52055c75d404783e6004c02385430591011e08a81f3013e0b2c6188d530ba614a402342cb83e6027c00981890b1a049469f8c190ba62d9a164c18d032636b2162c12d0b190ace0be851d021f07cc00640c582be142204fc013136e26bc159809f02ee043c0e38685068a0b1450180c5140d0b1600989b7135e071c1a2810f0b622742087c09f04fe003a062c36d0b5d027e007809f021e26dc00981c7018a130a0bbc26b001d037606e8388825710d4441801b1bd60cb409581768587137402142bf80ae3bc213ec7eb04fa0e6c20c42bd81de0952118c6250765012e118804a81b3036402542b98d6e012a074c0e9009508263128208814f029c02542af8c4a4a1a156c6250bc9024631280908217042c0254117822e012a020c04100950416082804a81d703ac02540bf817e012a106c6250419037e31280de81e3189407842ab862e012a154c6250f11008e011804a84d709ac02542a78c4a4c62151c3c500950a86368804a85373f8c025422d845a012a14cc2a300950a5e7f3804a852718dc025428d930e012a145ca1d00950a26497804a850f1d640254283a166012a140c387009509fe40c804a84fb163c025427ba48e012a13bc679009509d631290d884e718948ac41d98c4a0762138cfe9009509be7ae804a84db1cfc02542698c62012a133c62f0095099630b804a84c3184c025425f8c22012a12ec5ef0095096e150804a84b3111402542578c4a167212ac43f0095082e226804a82cb05942bb41c58cfa2faa0a9c1d10f4e054a0ccc37302c30aec0ee40e7856a039a011c5fb004500b6294802c80e300445be405d832a0172036c07100d9048600888dc81bb117409040b386de18ca011c0230a19012e4e580dd038a05840098b5b033213740258b171dca02cc56040dd81ba2de20e2c0dd043e2de20b0cb5b0332058426e89ca82c3272c0b0804b80262d6c27880dd16f2012c5a7416183320d4c1a8801316b604d406e816116f22b9455086b50906168c5b284511ead05865ee819881bb03745ad81990026272c05e8b75026a137427b8f7f1f5a1d247ea885e81bb004c5ad89cb026a066426e84f702c1032e0658d9e80b73bf40e2901104160e5c2f9861f08de11741ea805b08260374260424f908a1ad415a83150cb20c02124c019127105968768164848f03b407a866505f62a4481d42458d3a1a945a8424186fa45fa11fcec71d8908f662186d7120508ee057833c84731a148fa91b10d4611dc50a40358ca247dc01a41919d9636940c88de8846f171c2e7828c846b122c53e83ae81df1894077423182be111404e42298de63bc436c805680c7018c1f942259bca3b640c48e2a8447075c2d180568097004402540d98e7e03620fac6030fc5003e00789c282ef0ad40f08932825f259c0bb812e835706ac6fc8d6b031a39820d5c80f12b9003e11189b7038e274400789ad03561c4c4d241ab844611e42b289c5001e26b44db81c70446274435287b110ce1eec2a489af1f0e21ac7c789bf1562271c29a85df0bce05b621c89c0801f088c4e886a5038e11e44db89c50aca07d44e592e70bb2191443389bf0e8e48bc4d7800f1562271c3dc906b067e135c28880f9a04a2732007c22303ea27144e889cb25ce219c3a387bb10d617fc23c8565038e26dc0b681d7134a03e400784c9035507d611189c513a226dc0fa816d044907d611189c513a226dc0fa82258b62263a0fac1c70446271415084790aca26dc19f81f52306271c3419009088a26fa111c0b3131e26b40a280c70022036c4e080ad1fa235720bfd06302fd043e008810e842f00444e8404b82ce140c025410f8976085a04fc625021d005e2718017013d07de34b83970ac20eac236410f81de05f4087800c81e727345618625002603bc0dc85d901e6087c5be84f916b907be0db8ad081e706e40f78b1903ee2df49d380f2843f0dcc037421b845e0846312821081670ddc037c011108a004c00883c31fa202cc01a8651028a004422a93930d6a3dc4037835e8167004405983c31fa205142a185cc81671ad40088f7108aa08ac15d80b3218d086673293551d91085e0b3850e842b09240fd421181de1de2107c00d027648cc5ec41fd83fa40ac19e41c380ae07a4006418589c6070a090c2b901ed04560f9817d0019036613580eb0a65028e0919356804338bc6f481851b49007e45781210a3622bc296811f115e036449d90ef04aa3d3c53391551f6a0454051801f0042008c1288593079628648d5823911fa0f8c2b74121824212cc04e411f823e25c2104c1d9094d01760c9805c83fb089c834410f83ea26da000c001021d0466000811882130004084414b8002052a078c00101e107d6000876283e7000412c41f18002142a0f7c0010f05020e000808283db00045f641eb800216420f4c00105a1079600089b083c700044d541e1800225ea0efc001126d077600092bc83b7000415341d98002400a077c00101dd075e000836283a7000459b41d180022b120e7c00115dd07360008a1e8397000450241c9800227ea0e3c001139d07060008a16837f00044f741bd8002277a0dcc00116f506ce0008b708363000451141a780022d1a0d2c0011771068e0008b52834300045cb419980022dda0bfc001141d05f600083608193111c22180c882f3) (ReplayFast.packedGroup 6 0x7445498aba809707b40068b61018a004c077852500963aec6c684dd0295005600989ad029e27444e090bb10d61fac84489c4800300a400e83711fa2087c00a89d10002087c00a8013003a0dc44d6800900520aec110833b029e0cfc4d780710a1242ec433874700c207343dc93bb1419018685d88670e8e21a4405869d00c101c66d280ad138100560008029003a0dc410f80130de6031400a80710b1a0494010809b132501c610f80290002031443f821f005200044c98175115d00562e990ed059d000615d8221067600a400e837106ce087c004852500e603140008993002a033c259829d080e0272000c6f300120aec10f801d06e200a4110833b067e0d9c0398001018a14940778013086a067494b90ed058a16340928883025e094403884dd16c211bc38c808502e2219c08b825f0e8e23f43dc8159177645547db85bf02222eba038c0c5002601c40e88137026a066c44481ce80e303140098b61029604d46ad4001818a03bc12e852500ee000421a858d0186091403886a1034901de29280ef002601dc34e8b61026a19b4025c9930966012a03bc0c50a4a03bc0098b7d0d4603ec5e18ba315a6097c05684ff0116032c0ab8d5a80e703bc19f89ad029e085c85b860d10d6219c3a380730ad21a7435181cd140627b450a87b907ba09f45064073842e053c85b88670e8e21a440589af067e01864e089cd038e1a045c087b9021206144e3403f840e20fa016c2af00c900a600e8371043e002401484eb0a02095421c8367005a042402485ff007d01265b084dd09b6068201fcbc9007d00b6009802d00c201240a9406196c22d545be814d20162ce2024c6032176219c3a3803f038a4bc201fc1a3026e1e140e9402d935e26b44e890bb10ce1d1c2a081c9039621c40de402980520952015c109086a046426f80ba805300741b88367043e00a44e8802b055e0194079833f0b96071a015c63d01de157400e83710052004c21c821500560424443402b896647c2014c0ef003a0dc400984390c7a00a410a8113127100a6157801f065e0192012ce6910fe41ec06b401d805200ac13182bb04420cf400986f3005a007435d90b10a0200940a18087054203bc2af401d805a00a400e82bb04420cf4379803f03e245f47c2804900c203bc28a828d04ee05042c94061802619442e98938809300a40158263003a0aec110833d0de603b48658931011e439c06a8275051900fe0168029003a0aec110833d007e47c404182bd0a6500fe016802900260af4031402d8056098c0049297003616340928076805300ac131801d0576088419e8ef9043e004c004803f06de0184148802d033a4a5c6f5801b058a067c02482fb187246f459d8add0f3200a44c6851d047d00b6004821f003a0aec015826303fa004c1108ef9067a00fc030829106de04c403f802d012a0594039860715ba4e4c128898c812b007410f80c480ff3b2c85381f102c63b2203bc22b18710186009836f0576098c0fe806102be157c01680b1126201ca030c6bb252e163408682fe807f087c01f814c80930aec13181fd002602b46b385311b2900fe01f821f027a007201fc009043e0aec110833d00262d240e281311df20cfc2a688551f66151c5b0402b807e00ac0e8803f0056007400980fb157500ce27f8b3c8057004c00e803301f611dc1108ef9067e01245ac802b16b900ce23b801d043e1bcc03081370026031436c803280c311dc00e80130de6018436c8137006713dc0d981d300663f52030c13708ee004c27b804901de069c0d981b90b56160c0d18edd2776095a01fc21f158e00fc0a640498de60a8a01fc477043e00745b086f309ba2df45b9803f054500d62ff85d904710076024851900ee012410f82bb04420cf477c80090a3600640098219003a142421c8108803b004c32880ed028600d400c8f850d760434249807f0b260dac03082010039018602781ff00c101de02482bb04421f1c19e40498576088419e8f85043e3be40048049252e37ac03b80870c7248ec8b88045028608d4114812d091603d42b28095005a420a04ac85b138501de024801b00124a5c15d8221067a45f410f822f012a02fc321819f009e04ec49880ed029e050c03b80c082774c0440081e68183000c7568ecb1b4a34cc0fc87a2817f004c17f86bb0aca064204ac0490036002494b82bb04420cf48be89af02623be419f821f00261bcc07789d104ba09c44d682470aee0252024c2bb04420cf48be821f001226bc0988ef9067e004c37980490abe03bc01689d104ba09c44d68c470aee01cc076809582860a04116814f13ca06fc5cd89d280e72af402e815a80930aec110833d0026021c0a180ed00c603bc12e80be803b196c1828048801308841aa800901de007414d85a7252208841aa8f450d361bcc40982e2803b00240778269055608841aa8f4525221bcc8be809480130d54004801d03aa169a00ec3550012146c0324009803a01cc00c800880e700741aa822125223d141cc80130182006403940c185d2169a004c22106aa3d140048ef1220a004c0b98072803b0d547788041001a087c1108f4506ce0adc24180f3027600744e880c1138d04561cf898a805717f42c1802a8017002c0094047828a011a087c7a5124901a60348d22813f01740c181971a71011e0be810f008e027c2928436808f))) (q (q (ReplayFast.packedGroup 6 0x3e1401c800301c600ee10680228073144c00c801d04b2029407540378a2609e428c851b0491005612d8015020a0a644c0403184ca096c5a082708057008c04681df008100a60c889451b2a064c6ef4027808e000407781c2804700ac023401f8002051400c8c410db2007a010c1450009007613f801104c21bc410f86b5007203a428d800f028a082c12c82891119002601180088017297c02340058c7a0014005801c800b002c013800480170094077800b028e0044010400b8a86002a012c00b00521a6c01b852f0a4a0094840803a804b00140148031006e14940128013025e0c8c0254037806200760058013003a00140c4818d0b1a04946a64031800a00c4008863d004d00c600580d3035204b40228021006214942f640318042001431e8048804300740108004805300740028037002600740028189031a002c0188045005100de13d826b004100c6023800100ae07a42a18d3e8043004c62989b913690016005854300260074002800b0042061c2988eca804314c46f44005800a002c00985310041001600580250ba6001408d8882800b002c31e8531003a002c01285d301a606a4018807b00a20a9408e801b02aa004c75680031bd2089401b81f9019a025c00282db27723b3c1208ed480a3002c02885311dad0146296800a803b002c298801d1c5d009e00580250ba60124013811f00a1012600580d3035204b402280250ba6059c2508429023e053a013c01318a60124013404b8022004c0248c52803b002c00d8deb0e16007201dc69b001600948aa889280731ad4137401d8c7a00e400e800b003637ac009803b01a604840258c53029e039c85881028097002c06981a90242009c0618048807700e415a869b004a004c097804b007611ec024801120b1012600989b90ba20122025c2b50d360094025801280a300444168167001d012e23d8c53001e0044416403b802604bc01c82b50d360094005847b137200ec02480110d6a036c118826e80771744008824f04b2024402d83f51c6100e60238013005200e40008199028e110201cc05703d20b246a94029808e0aec86b8199003a002c00d80d3054a43b405c80890676015c00086af060202d4081401d803a0584023401d8016004c00e82a501a606a4096813905f601bc01282b51266240c11e8f41035a435c142866903ae03dc12180751325009601d8c3d00720094378800b002600a446381eb13722d8431e82c280531bcc023866f002646ec0d480d300522fd40c98c128077009437980470de2002c24d803b19b21494095403b802626e4463858c8073002c0098039196230f40c581871816011461140398016004c01c818f031a062460d804517fd00e60058013186606540cb8c13008a2fd2012c6f30de2004c4e289d1018e13dc61e400b8072004c00580250de21bcc21c814f018e30f201cc013001600e443b893d004a054421c91228073004c01c800a804b009401cc5251165009649e82eb10ee0544084400b80760264299800b013a10c40778258801700ec04c80130016105c4a68039046600940b98213008d0096009800b129a105c174803b01323ed401281e1072a003a012c33f00721a3401d80990026002c8aa894d082e0ba436f857d0356042c299801121ae0094948804b088210d2025c217135e17fc47b81c6804b0cfc009800b082e00ec04c915500721a344a682e90dbe15f40d5810b0a66004401280571326208c21a81b7134a02ac4d640398026002c01d80990a6600440d580ef04ce082c12c8255051200e4084403b8026002c20b894d0076011c0288521002212fc259800105d249e417b864100ae07a40258697086e06bc4d78c53103d0146009800b129a105c01d8047097e00aa01dc1290d3605ac17b8a6e805700040e14025887200aa005c03b0016011c34d802501324202012c4b30075002e31e8013004a002c29581fa804b00ec01284bb00020142012c03b0c7a3fec2998025052610c4077405182d60aec02b8025067500ee01d8047004a3dec028833b006e16ec7fd804700ae017631e80010a7a0e0c25f846f154a08ca028c2bb008d00ee2e9869b00ba0e5400780510a66017c00586c7020e11c401d803707cd00ee238846f070245fa005c5d3072a004c005824b006e16ec2e1803b0211017e02e80511ff614cc2e98395001e1a6c238824d01de0a4a028c05d0ba60e5400782b70d36014405b90d705ee08ea028c05d0ba612fc1ca80130496014412c810880bb149400981fb0a4a026434d8013016e0bdc0bc404b8cc61a6c346804b0675014607781fa8097000402b403381de1942014c2cd0d362be417a8236804b089c0574023813e01746a081811b81007609f805e802b09b40004009822a2af2000c029003a0dc410f801300120004197902b002a012c01184f70065008e011821f003a0dc40148001065e00540628051004a018491c84e31db1018690b84b480a3087c014801d06e200041978015018a40ac077852500c2014412e8f8500260884379924d014e24c490b883e80a3087c29280ef005200741b88001065e005406282210c1201442624061843e008c014801d06e205bc00a40238012087c00e837100520004197902b002a012c062801304421bcc6c6800d01de149475d806103b6008c0a180ed024e0a7c028c2c500ca09a40284061815a) (ReplayFast.packedGroup 6 0x18f400a854304aa48ec01440158002004c12a927b08ae01a2008c037028a087c36280ef0022008c1b880170c7a005200bc0130aba009c0314015828a087c01b80ef00220dc40008013003637ac919852d01c21c2c79981bb02722752008c0010026084410482a9017a0ab2000c0110056004400081451de2005c00d8deb003a0194016926b03aa02842a18014803b005c357851d0a2e028a00bc011028a12fc04c868d00220004571881305810046000802f21ba007c01881e5008e00840028013003a004400c80db00de031c7e881731aba009422480ad055e005c0ed403180020394017c001247a000400f800500f20de40178bbf1c2500be00f837900f200140638e230a4a147470f81691be1008637986f100f20de40638c32803f000486b8047004200bc018800121ae011c0028013204a007a018c00121ae011c0108031018a0012018c845005f40940774021800a000401082b906ee0312010c2650002096c86b8047043a008414b92fd05ce24ca010c02100020a0c86b8047036a001421980dd05d50086000828321ae00bc0109122805f096c14780308043087412e8005000201141bd801902b90006000802f0065002e0028019115d00060058001004200640178035115d007e099801e806b002c000851b004100be005802b80020512005c02b00161474015800b0a2e1abc051400b8056002c0028021065e067c0918410805700ac01784bf0ab900be01782bb06aa00d401b81dc806b00bc00c802b065e22ba017c02b0d5e213c023402b8d5e1494008802b056a0d5418a8021028a031401a802f008607840a8403586f20522017ca3b06aa0ad40da81e1005e0162015c02b00671464002402b808e0cbc0198081010e00aa019d17d015100ae29280130a3201a2005c00b06aa05140af8004804f05ac8f84025800e00f4009400f9b86060c0ca810e800f071c0198027097a003c3798711000e00d4113802b10ce3e1c4e28f6d138626fc229828b04ee0f5c28484d50262009201ac033000e26b412c89c51386004c01380b310ce3e1c73389be80672714019800704d600044d28027002613dc015803310ce1d1c77d863f135d00ce0138007008e05dc34d89cd0d3a19f400980c709ee425c25984d72101009e003801d13a1001e0e38033001e087c4e88039002613f49a188670e8e00ec26b8109000e00cc007833f004e3bc406f80010d5e409424893591ffa00d40369094800f23cc3dc8007135d00ee27e934310ce1d1c2ec85410dfa2f9c4d7833f01f100e64e180338066297c01380330002037c4e28013007213dc2ff8033038e1764778833f23ea273201cc033043e2742019c047004e1aec15a865f0d8a031c62040278066087c00786f10646009a019c0270066270c29280ef0026003c0e38c5300724a444d2803b00b6085c2ff86a5138e03f419f821321e900ee019801318a6071c4df89d10c8a271201cc039021204c401989c3042e271444d83dd02d900e609880330026314c0e389d10ffe2712019c0ef13a200cc52f8bbc8067009c07784bb0d1e15f418a89d10bfe004c0e38a5f056a26dc3a289c50986269427b833f20521c6c16b81ef138d009e0238033008226b40138039039200ec0e081cb043e06c4973886b1042012407881bf26ca05fc3ab4049843e06c437986d9037a4aac102403b808e087c01381b1007207243528041135a072c97384ef08a621a43f8806a8073011c01980390001009e02089ad008e00cc37980270db2085c4df89c500761912013c0470066000401c89af004e23cc42a8ee3042e024c4e04041804e26bc10b81c711e621547718013174242ea019c0ef038e26bc01989ad004e23cc42e880d0f3626943bd879d0f2e019c4e3857d036e07d434589be80670afc0234027804e085c01981c6807713dc0094027804e00e6292843080671494019803593861a9402381e90442009c2ff86e9067e087c37989af0882271438a84bf0c8a114c4348867137e3e1c2fd81f71e6a271c4e086cb07ba0ac48684033935e270c35281e9008e087c29280270d0a17fc4e48441138a1c5425f8645063e21ac4df82c7102e07dc95c89c68057004c85d8fd500a626b2003c05b138d000e289851b0032001c02085190006001c2898bb5003208ca001c007019200dc0a287c70a32000c01582210d8a0a5401a8033054e10ac210805c806b2a0410187ed20f6013a019c3b500a900ae00385190a26003685a81c2800f00dc0018145000200ac01a821f021210e428c802324f6004c14a87c70a3614244d2800701fe00cc83d800c806b051428c801d04aa008c34d817b0a1100ae0a2800124f6004c0018295006e14643e3851b0032086483d8af31349000e28c87c70a36006401a8013028a00e4000800301c600ac10c8335007500ae01582188007146400140398a26146c00c80390083007406c4039828a00d428c87c70a26146c00c800301c6004c1398371043100d628c8003006a0514071810b0a32144c01c837104e500e636280130a321f1c289851b0ca21abc346834e806b01040378037028a000400985190f8e146c275813122fa3e1401c8651000603b4071912b009200d419f8ef8806b26bc00089a5006a288450381b1173610144f08487142100d600081e304a61a740e680350435012615a820c808305140008519066a)) (q (ReplayFast.packedGroup 3 0x2c02b81df04460c54026400b800a45f40068001000648cc00d80090d5e051410f82bb1de2409417e82c50246150c0f481010602079c007800b050d003e346807c801b000c00480010a4a148c006400380120fbc00280090d5e0004001808701a2050c07a82230581000e00281450002004c001927b002d00160048001000a006428d85190a2642d402b84368017000400981d927aa13e49da40098012001428d8009000a14640058009828a00dc0088525002a004c007801712620024197803e802f02c4160400f8002004c04380d10286033c076800e802b14c4008c63d028a0044000832f041d004600880370026) (ReplayFast.packedGroup 0 0x7000a000400180090d5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26382 : (runProg 6 (evenMask 217) (s26382,get4 s26382 0) p26382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h64 h74 h78 h79 h91 h96 h104 h106 h109 h112
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s26382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z4879 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u53 Z2809 53),Z7317,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3994 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R Z5048 u79 79),Z1169,Z1169⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z7586,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u10 (R Z466 u2 2) 10) u42 42),Z4312,(R (R u10 (R Z466 u2 2) 10) u42 42),(R (R u10 (R Z466 u2 2) 10) u42 42)⟩,⟨(R u91 Z1391 91),Z5409,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2432 112),Z6783,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3197⟩,⟨⟨Z714,Z4690,Z714,Z714⟩,⟨(R u65 Z1694 65),(R Z5655 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6980,Z2668,Z2668⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z4902 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2005 104),Z6218,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2847 117),Z7367,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4080 u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1212,(R (R Z5123 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2237,Z6556,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R Z7684 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4458 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,(R Z5560 u109 109),Z1450,Z1450⟩,⟨(R u112 Z2492 112),Z6848,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3245⟩,⟨⟨(R Z780 u48 48),(R (R Z4749 u78 78) u79 79),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1788,(R Z5728 u109 109),Z1788,Z1788⟩,⟨Z2715,(R Z7033 u64 64),Z2715,Z2715⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1105,Z1105⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6292 u64 64),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u104 Z2905 104),Z7435,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4138 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5243 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6628 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3073 u64 64),(R Z7767 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4518,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1505,(R (R Z5603 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6908,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z3312 u96 96)⟩,⟨⟨Z895,(R (R (R Z4827 u32 32) u78 78) u96 96),Z895,Z895⟩,⟨(R u4 Z1838 4),(R Z5828 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7193,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R (R Z5004 u79 79) u109 109),Z1128,Z1128⟩,⟨(R u106 Z2163 106),(R Z6348 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2933 121),Z7483,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4230,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1340 u74 74),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6717,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3103⟩,⟨⟨(R u10 Z664 10),Z4618,(R u10 Z664 10),(R u10 Z664 10)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5631 u32 32) u96 96) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,Z6934,Z2611,Z2611⟩,Z3382⟩,⟨⟨(R u91 Z954 91),(R Z4848 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1900 117),Z5974,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),Z7275,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z4889 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z1965 104),Z6090,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2819 53),(R Z7342 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4014 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R Z5053 u79 79),Z1176,Z1176⟩,⟨Z2219,Z6502,Z2219,Z2219⟩,⟨(R u121 Z2973 121),Z7634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4424 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1409,Z5416,Z1409,Z1409⟩,⟨(R (R Z2453 u79 79) u109 109),Z6791,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3205⟩,⟨⟨Z718,Z4704,Z718,Z718⟩,⟨Z1706,(R Z5684 u109 109),Z1706,Z1706⟩,⟨Z2689,(R Z6991 u64 64),Z2689,Z2689⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z4926 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2010 104),Z6236,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2881 u64 64),Z7392,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4092 u79 79) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1230 u96 96),Z5134,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,Z6564,Z2242,Z2242⟩,⟨(R u121 Z3026 121),(R Z7696 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4466 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,(R (R Z5587 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u112 Z2496 112),(R Z6855 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3260⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4764 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1808,Z5743,Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z7173,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1114,Z1114⟩,⟨(R u104 Z2072 104),Z6306,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2917 57),Z7448,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4154,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u10 Z1300 10),(R Z5250 u109 109),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2304,(R Z6652 u64 64),Z2304,Z2304⟩,⟨Z3087,(R Z7793 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4534,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1509,(R (R Z5607 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2581,Z6914,Z2581,Z2581⟩,Z3337⟩,⟨⟨Z911,(R (R (R Z4833 u32 32) u78 78) u96 96),Z911,Z911⟩,⟨(R u68 Z1854 68),(R Z5835 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7200,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R Z5024 u79 79),Z1134,Z1134⟩,⟨(R u106 Z2174 106),Z6362,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),(R Z7487 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R Z4264 u32 32) u96 96),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u91 Z1373 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2391 106),Z6754,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z668,(R Z4630 u109 109),Z668,Z668⟩,⟨Z1567,(R (R Z5641 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2635,Z6938,Z2635,Z2635⟩,Z3413⟩,⟨⟨Z970,(R Z4854 u78 78),Z970,Z970⟩,⟨(R u117 Z1913 117),Z5989,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),(R Z7291 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R Z4893 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,(R Z6100 u64 64),Z1970,Z1970⟩,⟨(R u117 Z2833 117),Z7350,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,(R Z4042 u78 78),Z225,Z225⟩,⟨Z1180,(R (R Z5060 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2226,Z6533,Z2226,Z2226⟩,⟨(R u121 Z2977 121),(R Z7651 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1422 91),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2484 112),(R Z6805 u64 64),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3211⟩,⟨⟨Z722,(R (R Z4739 u78 78) u79 79),Z722,Z722⟩,⟨(R (R Z1736 u2 2) u42 42),Z5699,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2694,Z7005,Z2694,Z2694⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1081,(R Z4948 u79 79),Z1081,Z1081⟩,⟨Z2018,Z6256,Z2018,Z2018⟩,⟨Z2894,(R Z7397 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z303,(R Z4104 u79 79),Z303,Z303⟩,⟨Z1235,(R Z5200 u109 109),Z1235,Z1235⟩,⟨(R (R Z2268 u42 42) u48 48),Z6592,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3036 121),Z7737,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4478,Z599,Z599⟩,⟨Z1479,(R (R Z5593 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6880 u64 64),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z845 65),(R Z4793 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z5792 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z7180,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,(R Z4991 u79 79),Z1119,Z1119⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z7452 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4174,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,(R Z5288 u109 109),Z1315,Z1315⟩,⟨Z2319,Z6692,Z2319,Z2319⟩,⟨Z3095,(R Z7817 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z656,(R Z4592 u109 109),Z656,Z656⟩,⟨Z1519,(R (R Z5622 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2600,Z6921,Z2600,Z2600⟩,Z3355⟩,⟨⟨Z916,(R (R (R Z4837 u32 32) u78 78) u96 96),Z916,Z916⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5866,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2751 117),(R Z7237 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3911,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R Z5028 u79 79),Z1151,Z1151⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6400 u64 64),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2941 121),(R Z7530 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),Z5372,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z6764,Z2414,Z2414⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z706,(R Z4642 u109 109),Z706,Z706⟩,⟨(R u91 Z1590 91),(R (R Z5645 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,(R Z6945 u64 64),Z2649,Z2649⟩,Z3420⟩,⟨⟨(R u4 Z980 4),(R Z4858 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R u117 Z2784 117),Z7298,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z4898 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u40 40),Z6196,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2843 117),Z7359,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u2 2),(R Z4068 u79 79),(R Z250 u2 2),(R Z250 u2 2)⟩,⟨Z1186,(R (R Z5115 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2233,Z6544,Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R Z7672 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z4452 u32 32) u96 96),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨(R u91 Z1430 91),(R (R Z5518 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6839,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,(R Z3234 u64 64)⟩,⟨⟨Z728,(R (R Z4745 u78 78) u79 79),Z728,Z728⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨Z2709,Z7019,Z2709,Z2709⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R Z4977 u79 79),Z1098,Z1098⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6278,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u104 Z2901 104),Z7430,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4120 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2272 106),Z6614,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7762 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z608,Z4498,Z608,Z608⟩,⟨Z1496,(R (R Z5597 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6902,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3301⟩,⟨⟨Z882,(R (R Z4818 u78 78) u109 109),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5816,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R Z7187 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R Z4999 u79 79),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6338,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z7459,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4204 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R (R Z5327 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2356,(R Z6708 u64 64),Z2356,Z2356⟩,⟨Z3099,(R Z7850 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z660,Z4608,Z660,Z660⟩,⟨Z1535,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1535,Z1535⟩,⟨Z2607,Z6928,Z2607,Z2607⟩,Z3373⟩,⟨⟨(R Z941 u27 27),(R Z4843 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1874 53),Z5962,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),(R Z7256 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3982 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R (R Z5034 u79 79) u109 109),Z1160,Z1160⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7566 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z446 10),Z4298,(R u10 Z446 10),(R u10 Z446 10)⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z6777,Z2418,Z2418⟩,(R Z3180 u64 64)⟩,⟨⟨Z710,Z4678,Z710,Z710⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5649 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2661,(R Z6958 u64 64),Z2661,Z2661⟩,Z3441⟩,⟨⟨(R u4 Z987 4),(R Z4873 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1947 u40 40),Z6044,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2788 117),Z7303,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R Z4880 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z1961 104),Z6074,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2810 53),(R Z7319 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R Z5049 u79 79),Z1172,Z1172⟩,⟨Z2210,(R Z6492 u64 64),Z2210,Z2210⟩,⟨(R u57 Z2951 57),(R Z7587 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R (R Z4370 u32 32) u96 96),Z493,Z493⟩,⟨(R u91 Z1392 91),Z5410,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2433 112),Z6784,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3199⟩,⟨⟨Z715,Z4692,Z715,Z715⟩,⟨(R u65 Z1698 65),Z5661,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z6981 u64 64),Z2671,Z2671⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3791,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R Z4903 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z2007 104),Z6224,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2848 117),(R Z7369 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4086 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1221,(R (R Z5124 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2238,Z6557,Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R Z7686 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4459 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R Z5562 u109 109),Z1469,Z1469⟩,⟨(R u112 Z2493 112),Z6852,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3247⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R Z4750 u78 78) u79 79),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1789,(R Z5729 u109 109),Z1789,Z1789⟩,⟨Z2716,Z7034,Z2716,Z2716⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1107,Z1107⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6294,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z2907,Z7440,Z2907,Z2907⟩⟩,⟨⟨Z334,(R (R Z4140 u32 32) u96 96),Z334,Z334⟩,⟨Z1288,(R (R Z5244 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u106 Z2282 106),Z6638,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3074 u64 64),(R Z7768 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4520,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1506,(R (R Z5604 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6909,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3317⟩,⟨⟨Z897,(R (R (R Z4829 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨(R u68 Z1848 68),(R Z5829 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7194,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R Z5009 u79 79),Z1129,Z1129⟩,⟨(R u106 Z2164 106),Z6350,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2934 121),Z7484,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4238,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u91 Z1368 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6727,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3104⟩,⟨⟨(R u10 Z665 10),Z4620,(R u10 Z665 10),(R u10 Z665 10)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2613,Z6935,Z2613,Z2613⟩,Z3384⟩,⟨⟨(R u91 Z958 91),(R Z4850 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),Z5978,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z7287,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3749,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z4890 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z1966 104),Z6092,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2820 53),Z7343,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4018 u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R Z5054 u79 79),Z1177,Z1177⟩,⟨Z2220,Z6526,Z2220,Z2220⟩,⟨(R u121 Z2974 121),Z7641,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4426 u32 32) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5509 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2481 112),(R Z6792 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3206⟩,⟨⟨Z719,Z4714,Z719,Z719⟩,⟨Z1712,(R Z5686 u109 109),Z1712,Z1712⟩,⟨Z2690,Z6997,Z2690,Z2690⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4929 u79 79) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2011 104),Z6238,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7394 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z281,(R Z4098 u79 79),Z281,Z281⟩,⟨(R Z1232 u96 96),(R Z5171 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2252,(R Z6565 u64 64),Z2252,Z2252⟩,⟨(R u121 Z3027 121),Z7702,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4467 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,(R (R Z5589 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6874,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3261⟩,⟨⟨(R u1 Z814 1),(R Z4766 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z7177,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3860,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1116,Z1116⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6309,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z2918 57),Z7449,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4158 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u10 Z1302 10),Z5263,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2306,Z6682,Z2306,Z2306⟩,⟨Z3088,(R Z7795 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u10 Z653 10),Z4538,(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1510,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1510,Z1510⟩,⟨Z2582,Z6915,Z2582,Z2582⟩,Z3341⟩,⟨⟨Z913,(R (R (R Z4834 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5836 u109 109),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2747 117),(R Z7201 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R Z5025 u79 79),Z1135,Z1135⟩,⟨(R u106 Z2176 106),Z6370,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),(R Z7488 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u10 Z669 10),(R Z4632 u109 109),(R u10 Z669 10),(R u10 Z669 10)⟩,⟨Z1568,(R (R Z5642 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2639,Z6942,Z2639,Z2639⟩,Z3415⟩,⟨⟨(R u4 Z973 4),(R Z4855 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u109 109),Z5998,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2781 117),Z7295,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z4894 u78 78),Z1018,Z1018⟩,⟨Z1975,Z6172,Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z7353,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,(R Z4050 u79 79),Z228,Z228⟩,⟨Z1181,(R Z5065 u109 109),Z1181,Z1181⟩,⟨Z2228,Z6537,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7658,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z546,(R (R (R Z4440 u32 32) u96 96) u109 109),Z546,Z546⟩,⟨(R u91 Z1423 91),(R (R Z5515 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6819,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3231⟩,⟨⟨Z723,(R (R Z4740 u78 78) u79 79),Z723,Z723⟩,⟨(R u106 Z1743 106),Z5700,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2697,Z7006,Z2697,Z2697⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1087,Z1087⟩,⟨Z2021,Z6260,Z2021,Z2021⟩,⟨(R u104 Z2895 104),Z7402,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z304,(R Z4110 u79 79),Z304,Z304⟩,⟨(R u57 Z1242 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6594,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3037 121),(R Z7740 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z602,(R Z4482 u109 109),Z602,Z602⟩,⟨Z1481,(R (R Z5594 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u112 Z2503 112),(R Z6882 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3295⟩,⟨⟨(R u65 Z849 65),(R Z4794 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5794 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z7181,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R Z4993 u79 79),Z1120,Z1120⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),Z7453,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4178,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R Z5289 u109 109),Z1316,Z1316⟩,⟨Z2320,Z6694,Z2320,Z2320⟩,⟨Z3096,(R Z7829 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u10 Z657 10),Z4598,(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1520,(R (R Z5623 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2601,Z6922,Z2601,Z2601⟩,Z3357⟩,⟨⟨Z917,(R Z4838 u78 78),Z917,Z917⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5872,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2752 117),Z7239,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3923 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R (R Z5031 u79 79) u109 109),Z1153,Z1153⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6409,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2942 121),Z7534,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4290,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z6769,Z2415,Z2415⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z707,(R Z4644 u109 109),Z707,Z707⟩,⟨(R u91 Z1592 91),(R (R Z5646 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2658,Z6946,Z2658,Z2658⟩,Z3422⟩,⟨⟨(R u4 Z982 4),(R (R Z4868 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1933,Z6034,Z1933,Z1933⟩,⟨(R u117 Z2785 117),Z7299,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z4899 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u40 40),Z6200,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2844 117),Z7360,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z253 u2 2),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z253 u2 2),(R Z253 u2 2)⟩,⟨Z1198,(R (R Z5118 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2234,Z6549,Z2234,Z2234⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7681 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R (R Z4454 u32 32) u96 96),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1436,(R (R Z5519 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6844,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,(R Z3235 u64 64)⟩,⟨⟨Z729,(R (R Z4746 u78 78) u79 79),Z729,Z729⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨Z2710,(R Z7021 u64 64),Z2710,Z2710⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z4978 u79 79),Z1100,Z1100⟩,⟨(R u104 Z2059 104),Z6280,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2902 104),Z7431,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z329 u79 79),Z4122,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2274 112),Z6618,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7763,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z609,Z4502,Z609,Z609⟩,⟨Z1498,(R (R Z5599 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6905,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R u112 Z3302 112)⟩,⟨⟨(R Z885 u2 2),(R Z4822 u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u4 Z1828 4),(R Z5823 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z7190,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z5000 u79 79),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6340,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7460 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4206,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u74 74),(R (R Z5340 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2357,(R Z6710 u64 64),Z2357,Z2357⟩,⟨Z3100,(R Z7851 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z661,Z4610,Z661,Z661⟩,⟨Z1544,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1544,Z1544⟩,⟨Z2608,Z6929,Z2608,Z2608⟩,Z3375⟩,⟨⟨(R Z943 u27 27),(R Z4845 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u53 Z1879 53),Z5968,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z7261,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3984 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R (R Z5035 u79 79) u109 109),Z1161,Z1161⟩,⟨Z2194,(R Z6448 u64 64),Z2194,Z2194⟩,⟨Z2946,Z7567,Z2946,Z2946⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),Z4302,(R u10 (R Z461 u2 2) 10),(R u10 (R Z461 u2 2) 10)⟩,⟨(R u91 Z1388 91),Z5404,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2419,(R Z6778 u64 64),Z2419,Z2419⟩,(R Z3181 u64 64)⟩,⟨⟨Z711,Z4682,Z711,Z711⟩,⟨(R u1 Z1663 1),(R (R Z5650 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6970 u64 64),Z2665,Z2665⟩,Z3462⟩,⟨⟨(R u4 Z989 4),(R Z4874 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1948 u40 40),Z6046,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2789 117),Z7304,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 Z1962 104),Z6086,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2817 53),Z7339,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1174,(R Z5050 u79 79),Z1174,Z1174⟩,⟨Z2212,Z6493,Z2212,Z2212⟩,⟨(R u57 Z2953 57),(R Z7596 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4372 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1393 91),Z5411,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2435 112),Z6789,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3200⟩,⟨⟨Z716,Z4694,Z716,Z716⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6983,Z2677,Z2677⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2008 104),Z6226,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨Z2859,Z7380,Z2859,Z2859⟩⟩,⟨⟨Z277,(R Z4088 u79 79),Z277,Z277⟩,⟨Z1224,(R (R Z5125 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2239,Z6561,Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R Z7687 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4462 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,(R Z5565 u109 109),Z1470,Z1470⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6853,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3258⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1796,(R Z5730 u109 109),Z1796,Z1796⟩,⟨Z2717,(R Z7035 u64 64),Z2717,Z2717⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3854,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1110,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1110,Z1110⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6298,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2914 57),Z7441,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4142,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1290,(R (R Z5245 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u106 Z2284 106),Z6642,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3075 u64 64),(R Z7781 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4522 u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1507,(R (R Z5605 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2560,Z6910,Z2560,Z2560⟩,Z3319⟩,⟨⟨Z899,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z899,Z899⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5831 u109 109),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2742 117),Z7198,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1130,(R Z5010 u79 79),Z1130,Z1130⟩,⟨(R u106 Z2167 106),Z6358,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2935 121),(R Z7485 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,Z4242,Z387,Z387⟩,⟨(R u91 Z1370 91),(R (R Z5348 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6730 u64 64),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3105⟩,⟨⟨Z666,(R Z4626 u109 109),Z666,Z666⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5639 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2623,Z6936,Z2623,Z2623⟩,Z3386⟩,⟨⟨(R u91 Z961 91),(R (R Z4851 u78 78) u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),Z5982,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7289 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z4891 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z6094,Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z7344,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4026 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R Z5055 u79 79),Z1178,Z1178⟩,⟨Z2222,(R Z6530 u64 64),Z2222,Z2222⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7642 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4434 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),(R (R Z5510 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6796,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3207⟩,⟨⟨Z720,Z4722,Z720,Z720⟩,⟨Z1724,Z5693,Z1724,Z1724⟩,⟨Z2692,Z6998,Z2692,Z2692⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4935 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2012 104),Z6250,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨Z2890,Z7395,Z2890,Z2890⟩⟩,⟨⟨Z301,(R Z4100 u79 79),Z301,Z301⟩,⟨(R Z1233 u96 96),Z5179,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6568 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3028 121),(R Z7731 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4468 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1475,Z1475⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6878,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3263⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z7178,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1117,Z1117⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6312,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z2920 57),Z7450,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4166,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u10 Z1305 10),Z5266,(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2316,(R Z6688 u64 64),Z2316,Z2316⟩,⟨Z3091,(R Z7802 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z654,Z4550,Z654,Z654⟩,⟨Z1517,(R (R Z5619 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2585,(R Z6916 u64 64),Z2585,Z2585⟩,Z3352⟩,⟨⟨Z914,(R (R (R Z4835 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨(R u68 Z1859 68),(R Z5837 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7229,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R Z5026 u79 79),Z1137,Z1137⟩,⟨(R u106 Z2183 106),Z6394,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2939 121),(R Z7511 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4278,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1375 91),Z5368,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2412,Z6760,Z2412,Z2412⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u10 Z670 10),(R Z4634 u109 109),(R u10 Z670 10),(R u10 Z670 10)⟩,⟨Z1569,(R (R Z5643 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2645,Z6943,Z2645,Z2645⟩,Z3417⟩,⟨⟨(R u4 Z976 4),(R Z4856 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z7296,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4895 u78 78),Z1023,Z1023⟩,⟨Z1977,Z6174,Z1977,Z1977⟩,⟨(R u117 Z2835 117),Z7357,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z248,(R Z4052 u79 79),Z248,Z248⟩,⟨Z1182,(R (R Z5075 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2230,Z6538,Z2230,Z2230⟩,⟨(R u121 Z2979 121),(R Z7659 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R (R Z4446 u32 32) u96 96),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R u91 Z1424 91),(R (R Z5516 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2486 112),Z6825,(R u112 Z2486 112),(R u112 Z2486 112)⟩,(R Z3232 u64 64)⟩,⟨⟨Z724,(R (R Z4742 u78 78) u79 79),Z724,Z724⟩,⟨(R u106 Z1746 106),Z5705,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2699,(R Z7008 u64 64),Z2699,Z2699⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z4968 u79 79),Z1088,Z1088⟩,⟨Z2023,Z6262,Z2023,Z2023⟩,⟨Z2896,(R Z7410 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z317,(R Z4112 u79 79),Z317,Z317⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5235 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2270 106),Z6602,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7747 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z603,Z4490,Z603,Z603⟩,⟨Z1485,(R (R Z5595 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u112 Z3296 112)⟩,⟨⟨Z859,(R Z4795 u78 78),Z859,Z859⟩,⟨Z1818,(R Z5795 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z7184,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3873,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨Z1122,(R (R Z4994 u79 79) u109 109),Z1122,Z1122⟩,⟨(R u57 Z2100 57),Z6334,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z7457,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4190,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,Z5310,Z1325,Z1325⟩,⟨Z2321,(R Z6700 u64 64),Z2321,Z2321⟩,⟨Z3097,(R Z7831 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u10 Z658 10),Z4602,(R u10 Z658 10),(R u10 Z658 10)⟩,⟨Z1531,(R (R Z5624 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2602,Z6923,Z2602,Z2602⟩,Z3359⟩,⟨⟨(R Z938 u27 27),(R Z4840 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),Z5914,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7245,Z2753,Z2753⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3974 u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,(R (R Z5032 u79 79) u109 109),Z1155,Z1155⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6412,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2943 121),Z7536,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4291,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),Z5389,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2416,Z6775,Z2416,Z2416⟩,Z3158⟩,⟨⟨Z708,(R Z4648 u109 109),Z708,Z708⟩,⟨Z1594,(R (R Z5647 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2659,Z6952,Z2659,Z2659⟩,Z3424⟩,⟨⟨(R u4 Z984 4),(R Z4871 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z6040,Z1942,Z1942⟩,⟨(R u117 Z2786 117),Z7300,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R Z4900 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨(R u117 Z2845 117),(R Z7361 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u2 2),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z254 u2 2),(R Z254 u2 2)⟩,⟨(R Z1203 u32 32),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2235,Z6553,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z7682,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R (R Z4455 u32 32) u96 96),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨(R Z1446 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2490 112),Z6845,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3237⟩,⟨⟨Z758,(R (R Z4747 u78 78) u79 79),Z758,Z758⟩,⟨Z1782,Z5724,Z1782,Z1782⟩,⟨Z2713,(R Z7030 u64 64),Z2713,Z2713⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3832,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1101,Z1101⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6284,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z2903,(R Z7433 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5241 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6622,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3052,Z7764,Z3052,Z3052⟩⟩,⟨⟨Z615,Z4506,Z615,Z615⟩,⟨Z1499,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6906,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u112 Z3304 112)⟩,⟨⟨(R Z887 u2 2),(R Z4825 u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1833 4),(R Z5824 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z7191,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z5001 u79 79),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6342,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7473 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4220,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1338 u74 74),(R (R Z5341 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2358,(R Z6712 u64 64),Z2358,Z2358⟩,⟨Z3101,(R Z7852 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z662,Z4614,Z662,Z662⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5629 u32 32) u96 96) u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2609,(R Z6931 u64 64),Z2609,Z2609⟩,Z3376⟩,⟨⟨(R u91 Z948 91),(R Z4846 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1885 53),Z5970,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z7262,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z3986 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5042 u79 79),Z1163,Z1163⟩,⟨Z2196,Z6453,Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z7576,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z4303,(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R u10 (R Z462 u2 2) 10) u42 42)⟩,⟨(R u91 Z1389 91),Z5405,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,Z6779,Z2420,Z2420⟩,(R Z3182 u64 64)⟩,⟨⟨Z712,Z4683,Z712,Z712⟩,⟨(R u65 Z1689 65),(R (R Z5651 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6973,Z2666,Z2666⟩,Z3465⟩,⟨⟨(R u4 Z990 4),(R Z4875 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z1951 104),Z6061,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2807 53),Z7305,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z1963 104),Z6088,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2818 53),Z7340,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4002 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,(R Z5052 u79 79),Z1175,Z1175⟩,⟨Z2215,Z6494,Z2215,Z2215⟩,⟨(R u57 Z2955 57),(R Z7604 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z515,(R (R Z4422 u32 32) u96 96),Z515,Z515⟩,⟨Z1394,Z5412,Z1394,Z1394⟩,⟨Z2444,Z6790,Z2444,Z2444⟩,Z3203⟩,⟨⟨Z717,Z4702,Z717,Z717⟩,⟨(R u65 Z1703 65),(R Z5683 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,Z6989,Z2684,Z2684⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2009 104),(R Z6232 u64 64),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7382 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4090 u79 79) u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2240,Z6562,Z2240,Z2240⟩,⟨(R u57 Z3013 57),Z7694,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4464 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z5584,Z1471,Z1471⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6854,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3259⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4763 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1805,(R Z5731 u109 109),Z1805,Z1805⟩,⟨Z2718,(R Z7036 u64 64),Z2718,Z2718⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1113,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1113,Z1113⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6302,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2916 57),Z7444,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4146,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1293,(R (R Z5246 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2299,Z6646,Z2299,Z2299⟩,⟨Z3085,(R Z7790 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4530,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1508,(R (R Z5606 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2576,Z6913,Z2576,Z2576⟩,Z3331⟩,⟨⟨Z908,(R (R (R Z4832 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u68 Z1853 68),(R Z5834 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z7199,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1131,(R Z5011 u79 79),Z1131,Z1131⟩,⟨(R u106 Z2173 106),Z6361,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),Z7486,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R (R Z4262 u32 32) u96 96),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u91 Z1372 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2388 112),Z6749,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z667,(R Z4628 u109 109),Z667,Z667⟩,⟨Z1553,(R (R Z5640 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2634,Z6937,Z2634,Z2634⟩,Z3412⟩,⟨⟨Z966,(R Z4853 u78 78),Z966,Z966⟩,⟨(R u117 Z1909 117),Z5986,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z7290,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3763,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u68 Z1015 68),(R Z4892 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,(R Z6098 u64 64),Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z7349,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4038 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R Z5056 u79 79),Z1179,Z1179⟩,⟨Z2224,(R Z6532 u64 64),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z7648,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4436 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5512 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 Z2483 112),Z6797,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3209⟩,⟨⟨Z721,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z721,Z721⟩,⟨(R (R Z1734 u2 2) u42 42),Z5695,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2693,(R Z7000 u64 64),Z2693,Z2693⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1076,Z1076⟩,⟨(R u104 Z2013 104),Z6253,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2893 104),(R Z7396 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z302,(R Z4102 u79 79),Z302,Z302⟩,⟨(R Z1234 u96 96),(R (R Z5195 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2266 u42 42),Z6570,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7732 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4470,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R (R Z5592 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u112 Z2499 112),Z6879,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3291⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5790 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z7179,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3862,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1118,Z1118⟩,⟨(R u104 Z2079 104),Z6314,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2921 57),Z7451,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4170,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,(R Z5286 u109 109),Z1310,Z1310⟩,⟨Z2318,Z6690,Z2318,Z2318⟩,⟨Z3093,(R Z7816 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z655,(R Z4590 u109 109),Z655,Z655⟩,⟨Z1518,(R (R Z5621 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2598,Z6917,Z2598,Z2598⟩,Z3353⟩,⟨⟨Z915,(R (R (R Z4836 u32 32) u78 78) u96 96),Z915,Z915⟩,⟨(R u68 Z1860 68),Z5864,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7235,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R Z5027 u79 79),Z1146,Z1146⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6398 u64 64),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2940 121),Z7528,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4282 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),Z5371,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2413,(R Z6763 u64 64),Z2413,Z2413⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u10 Z671 10),(R Z4638 u109 109),(R u10 Z671 10),(R u10 Z671 10)⟩,⟨Z1573,(R (R Z5644 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2646,Z6944,Z2646,Z2646⟩,Z3418⟩,⟨⟨(R u4 Z978 4),(R Z4857 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1929,Z6014,Z1929,Z1929⟩,⟨(R u117 Z2783 117),Z7297,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R Z4896 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1995,Z6193,Z1995,Z1995⟩,⟨(R u117 Z2836 117),Z7358,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z249 u2 2),(R Z4056 u79 79),(R Z249 u2 2),(R Z249 u2 2)⟩,⟨Z1183,(R (R Z5102 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2232,Z6541,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7666 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4450 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1429 91),(R (R Z5517 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2487 112),(R Z6828 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z725,(R (R (R Z4743 u78 78) u79 79) u109 109),Z725,Z725⟩,⟨(R u106 Z1755 106),Z5707,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2703,(R Z7015 u64 64),Z2703,Z2703⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z4971 u79 79) u109 109),Z1090,Z1090⟩,⟨Z2029,Z6266,Z2029,Z2029⟩,⟨(R u104 Z2899 104),Z7425,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z323,(R Z4118 u79 79),Z323,Z323⟩,⟨(R u121 Z1268 121),(R (R Z5236 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2271 106),Z6610,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3039 121),(R Z7753 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z607,Z4494,Z607,Z607⟩,⟨Z1495,(R (R Z5596 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6901,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u112 Z3298 112)⟩,⟨⟨Z864,(R (R (R Z4813 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5814,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7185,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3874,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1123,(R Z4998 u79 79),Z1123,Z1123⟩,⟨(R u57 Z2102 57),Z6336,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z7458,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4202 u32 32) u96 96),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1335 u74 74),Z5312,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2348,Z6702,Z2348,Z2348⟩,⟨Z3098,(R Z7847 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u10 Z659 10),Z4606,(R u10 Z659 10),(R u10 Z659 10)⟩,⟨Z1533,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1533,Z1533⟩,⟨Z2605,Z6924,Z2605,Z2605⟩,Z3372⟩,⟨⟨Z940,(R (R Z4841 u78 78) u109 109),Z940,Z940⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z7254,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3647⟩⟩,⟨⟨⟨Z175,(R Z3978 u78 78),Z175,Z175⟩,⟨Z1158,(R (R Z5033 u79 79) u109 109),Z1158,Z1158⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6418,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2944 121),(R Z7565 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4294,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1386 91),(R Z5395 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2417,Z6776,Z2417,Z2417⟩,(R Z3179 u64 64)⟩,⟨⟨Z709,Z4674,Z709,Z709⟩,⟨(R u91 Z1597 91),(R (R Z5648 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2660,Z6957,Z2660,Z2660⟩,Z3427⟩,⟨⟨(R u4 Z986 4),(R Z4872 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u40 40),Z6042,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2787 117),Z7302,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R Z4901 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2004 104),Z6206,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2846 117),Z7366,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z264,(R Z4078 u79 79),Z264,Z264⟩,⟨Z1211,(R (R Z5121 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2236,Z6554,Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z7683,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4456 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5529,Z1447,Z1447⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6847 u64 64),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3243⟩,⟨⟨(R Z779 u32 32),(R (R Z4748 u78 78) u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1787,(R Z5726 u109 109),Z1787,Z1787⟩,⟨Z2714,Z7031,Z2714,Z2714⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1104,Z1104⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6286,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u104 Z2904 104),Z7434,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z332 u79 79),Z4127,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5242 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6626 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3072,(R Z7765 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨Z1500,(R (R Z5602 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6907,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u112 Z3307 112)⟩,⟨⟨(R Z888 u2 2),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1834 4),(R Z5827 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z7192,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3878,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5003 u79 79),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z6346 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z7482 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4222 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u74 74),(R (R Z5343 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2368,Z6716,Z2368,Z2368⟩,Z3102⟩,⟨⟨(R u10 Z663 10),Z4616,(R u10 Z663 10),(R u10 Z663 10)⟩,⟨(R Z1548 u96 96),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2610,Z6932,Z2610,Z2610⟩,Z3378⟩,⟨⟨(R u91 Z952 91),(R Z4847 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1888 53),Z5972,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),(R Z7264 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3988 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,(R Z5044 u79 79),Z1165,Z1165⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R Z7577 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),Z4306,(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R u91 Z1390 91),Z5408,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,Z6781,Z2421,Z2421⟩,Z3183⟩,⟨⟨Z713,Z4686,Z713,Z713⟩,⟨(R u65 Z1692 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6979,Z2667,Z2667⟩,Z3469⟩,⟨⟨(R u68 Z999 68),(R (R Z4878 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z1954 104),Z6068,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2808 53),(R Z7306 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26382 ok26382)
