import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s32170 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 9298140893534214635566) (lf 1368103) (lf 1368103)) (node (lf 1144019321196298414) (lf 5682263784414951669772) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130857454854342) (lf 6936768493214165762080) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 10403045515) (lf 3473779) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 12482936890) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 972854491232206860) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 8117414165925346115632) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 123159932829786) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 6125039689778361270292) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1024123)) (node (node (lf 51129237069845) (lf 8855220876281263800364) (lf 51129237069845) (lf 51129237069845)) (node (lf 136901614280857) (lf 1144050653250650196) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555702301) (lf 7969786155846221561878) (lf 53332555702301) (lf 53332555702301)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 117659824472116) (lf 3288670247) (lf 3288670247)) (node (lf 13758963909) (lf 675616915288408076) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 855771895499833376) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 9371873833230728282170) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960038027460) (lf 5903651735997144842254) (lf 120960038027460) (lf 120960038027460)) (node (lf 132507124957360) (lf 7010609525898806263864) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10256777044238889312262) (lf 963870381587218460) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447603) (lf 138554572243056) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106603545) (lf 8117315071340380995604) (lf 48934106603545) (lf 48934106603545)) (lf 8523800639)) (node (node (lf 85837127663780156267462668) (lf 11543412780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105016045559979) (lf 9298240000213807661152) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101288655) (lf 6493974574551758274586) (lf 15101288655) (lf 15101288655)) (lf 3227941))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 9371927873127721943092) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 7010483400919983849484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 8560081973902582349860) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 1144009971924451374) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 117661435084876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 8117315068041846112270) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 972881979022901310) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 16643981340) (lf 5972893717) (lf 5972893717)) (node (lf 31339772796951) (lf 9150566957436944203852) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117012018962432152) (lf 8117414150532183326740) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1729450434685173856)) (node (node (lf 1318945) (lf 8855446056262632734764) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 1130524462816133142) (lf 33539064438813) (lf 33539064438813)) (node (lf 2089167) (lf 7010555466210603302938) (lf 2089167) (lf 2089167)) (lf 3178801))) (node (node (node (lf 1253521) (lf 3506535) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 138550679928886) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 7969786150348663422988) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 7010609516003201613862) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 139651802185806) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 6493929535256949604372) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 50029725442067) (lf 123151745450012) (lf 50029725442067) (lf 50029725442067)) (node (lf 855784546461073558) (lf 9298194954321929224270) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224362949183415074970) (lf 6789122477532624715798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195149)) (node (node (lf 12013854883) (lf 11677630510) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 972878682836893752) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 882790194729222170) (lf 15101272225) (lf 15101272225)) (lf 3227961)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 9371954891426951331886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 6493920523659648335884) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7969786161343779700768) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 126456320278586) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 5903624714399380570126) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7969849220534656024624) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 139647037456468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 138553095848026) (lf 12282388643) (lf 12282388643)) (node (lf 14564384979) (lf 7010483405318030360596) (lf 14564384979) (lf 14564384979)) (lf 2072827)) (node (node (lf 18143888187405) (lf 8264952087519248678956) (lf 18143888187405) (lf 18143888187405)) (node (lf 9150418326558640242840) (lf 8855446079352376918102) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 68725718556701) (lf 828744800177422358) (lf 68725718556701) (lf 68725718556701)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 131953475846196) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990211) (lf 6125012663782550487052) (lf 47834057990211) (lf 47834057990211)) (node (lf 9150666052579047833768) (lf 882793493264105504) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 9298122885732774887482) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 693632413309550606) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 8117423177522647384120) (lf 974965) (lf 974965))) (node (node (lf 12282159251) (lf 918836583665713180) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 139654889193596) (lf 103915996995733) (lf 103915996995733)) (node (lf 103971162662587912732344344) (lf 7305703368091958116372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 140204511707326)) (node (node (lf 10805764239) (lf 126455380754476) (lf 10805764239) (lf 10805764239)) (node (lf 103916399583387) (lf 666609717308719116) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843415) (lf 7305631313796454940698) (lf 1843415) (lf 1843415)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 3020251171) (lf 9372062981116543303732) (lf 3020251171) (lf 3020251171)) (node (lf 5436416071) (lf 7969732107153134878732) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 891802891542118436) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 1008905281637974068) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 131955086458956) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 7969786151448175050766) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131093) (lf 1044956066809086032) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 112155823800348) (lf 10268893333) (lf 10268893333)) (node (lf 65424767508503) (lf 963883575726997582) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696388745191374922) (lf 882786896194338836) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326211)) (node (node (lf 10625756950164750401552) (lf 9371756733043346669614) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570810925) (lf 1130506871300915232) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321753) (lf 8117360110635189665818) (lf 6510321753) (lf 6510321753)) (lf 3375413))) (node (node (node (lf 1646745) (lf 3391851) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 8265069186607118663734) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 828739302619283468) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 8117423167627042734118) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 15033171975) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 15435874388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369429) (lf 7969669061156398088212) (lf 48933972369429) (lf 48933972369429)) (lf 66528440164409)) (node (node (lf 10404368996933625331722) (lf 1144031961552699420) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 66524279119913) (lf 9372081009808703979598) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 720658409120333846) (lf 68725987057755) (lf 68725987057755)) (lf 3162383)) (node (node (lf 29140078370853) (lf 126455514972206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1432179320012849198) (lf 1130524465500487742) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15637979301) (lf 1044919782925271066) (lf 15637979301) (lf 15637979301)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 945866985711370435) (lf 7231790286609372577804) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16175145191) (lf 828750297735561248) (lf 16175145191) (lf 16175145191))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 139650460008506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 666610815545278478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194609) (lf 7969876242132420296752) (lf 7584194609) (lf 7584194609))) (node (node (lf 83572884127876) (lf 1144037459715145824) (lf 83572884127876) (lf 83572884127876)) (node (lf 6863008549520194945170) (lf 136354475212896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134471) (lf 7231862348601457147924) (lf 14430134471) (lf 14430134471)) (lf 2072701)) (node (node (lf 51129505521677) (lf 8855256905078282829868) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399003) (lf 9371981935014948159574) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766861) (lf 8117414151631694954518) (lf 139103053766861) (lf 139103053766861)) (lf 3490077))) (node (node (node (lf 565253) (lf 3490133) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 8043699249423435006004) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 7010456379322219577356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 972865486348484640) (lf 893003) (lf 893003))) (node (node (lf 96216999387275) (lf 3277185) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 8855446063959214129210) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920481182758551566) (lf 720654011073822734) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974947) (lf 7305766440476973973564) (lf 974947) (lf 974947))) (node (node (lf 7896026202252887867526) (lf 13690830876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 981896874993287244) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930391) (lf 8560081965106489327636) (lf 136904298930391) (lf 136904298930391)) (lf 8523817073)) (node (node (lf 1564833) (lf 139649520484396) (lf 1564833) (lf 1564833)) (node (lf 9224227824150620029082) (lf 1130524462145044492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554583) (lf 738675006653104154) (lf 17114554583) (lf 17114554583)) (lf 3457325))) (node (node (node (lf 598041) (lf 3490139) (lf 598041) (lf 598041)) (node (lf 3959775243) (lf 113261912113206) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 747674509326467084) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 7010555472807673069606) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 1135007170716205110) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126824) (lf 13825114190) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 101553901350691461164236816) (lf 7969849201842958352398) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852433461)) (node (node (lf 10805780629) (lf 1117004865827602460) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 9150548944137946316878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 1044916484390387732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3383707)) (node (node (lf 15100813465) (lf 8855256906177794457646) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021045) (lf 846773493613166640) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321697) (lf 8117396139432208695322) (lf 6510321697) (lf 6510321697)) (lf 3522869))) (node (node (node (lf 1006739467) (lf 3539307) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 8486466144289054965814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 7969840193544191967244) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 7010591507102250238000) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 17046683732) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 6125012668180596998164) (lf 51132995510293) (lf 51132995510293)) (lf 66527500640313)) (node (node (lf 14698373275) (lf 1080990361923141660) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 1117012562409111636) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51133398294557) (lf 7969732112650693017622) (lf 51133398294557) (lf 51133398294557)) (lf 3326223)) (node (node (lf 11342749859) (lf 139649654702126) (lf 11342749859) (lf 11342749859)) (node (lf 140200551866551) (lf 5903597691702104670220) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892455) (lf 6789140497428692369440) (lf 1892455) (lf 1892455)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 9371783757939645825076) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11953832472922519257092) (lf 8117234002149041668108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404841) (lf 846764696245076000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 8265069188806141919290) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849541) (lf 6124994650483552600078) (lf 121509793849541) (lf 121509793849541)) (node (lf 7583965233) (lf 972874282441506864) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 98961684070428) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 136354877866086) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 6494001592850987663380) (lf 1777753) (lf 1777753)) (lf 16980590780)) (node (node (lf 51131384569877) (lf 9297996777246626889772) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 9372026973210245202010) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520908) (lf 972859988790345750) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3244321))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 1144013269855010868) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 6125039685380314759180) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 7969741127546529169444) (lf 909355) (lf 909355))) (node (node (lf 11745222795) (lf 139647037456412) (lf 11745222795) (lf 11745222795)) (node (lf 105015105872015) (lf 9372026955618059157562) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165199) (lf 6494001589552452780046) (lf 13893165199) (lf 13893165199)) (node (lf 811059) (lf 972880879511273532) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 14630469660) (lf 3825410071) (lf 3825410071)) (node (lf 828761849185206420) (lf 1144026463994544204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904298930329) (lf 8117396136133673811988) (lf 136904298930329) (lf 136904298930329)) (lf 8389599329)) (node (node (lf 1237135) (lf 1144008871808499756) (lf 1237135) (lf 1237135)) (node (lf 1548349) (lf 828743701940862996) (lf 1548349) (lf 1548349)) (node (lf 2089179) (lf 747682205907861530) (lf 2089179) (lf 2089179)) (lf 3440943))) (node (node (node (lf 1253511) (lf 3514795) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 123157516910646) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 6936768482219049484300) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 8117360117232259432486) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 13825531982) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 126457662455886) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 990869989521752078) (lf 6107619411) (lf 6107619411)) (lf 8121147447)) (node (node (lf 14563942553) (lf 1117005965339246620) (lf 14563942553) (lf 14563942553)) (node (lf 855785096552530086) (lf 8486511193479468286030) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733439179) (lf 7969687076654419230742) (lf 121510733439179) (lf 121510733439179)) (lf 3260681)) (node (node (lf 11208532131) (lf 8264979110216524578862) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198964) (lf 1130524464560963632) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510223393) (lf 8117414153830718210074) (lf 6510223393) (lf 6510223393)) (lf 3506487))) (node (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 9371954895824997842998) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 7969849200743446724620) (lf 14698520779) (lf 14698520779)) (node (lf 16175194287) (lf 7231970450385677025328) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 16912539772) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 7010456383720266088468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712007864)) (node (node (lf 33537319477275) (lf 1144046255204073500) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614297269) (lf 1135030259721961556) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555767885) (lf 6936768487716607623190) (lf 53332555767885) (lf 53332555767885)) (lf 3277077)) (node (node (lf 11611218085) (lf 9371873826633658515502) (lf 11611218085) (lf 11611218085)) (node (lf 12819292335) (lf 7305550241306580729868) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563297027211302) (lf 747685504442744864) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 9371927869829187059758) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294659) (lf 5903624713299868942348) (lf 4765294659) (lf 4765294659)) (node (lf 130857454854310) (lf 7010555469509138186272) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 11476787339) (lf 3506547) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 117660227125306) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 990868890010124300) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 8560136023695180660784) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1144027564110495822) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 6493974571253223391252) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1040507)) (node (node (lf 33537051025421) (lf 9371729710346070769708) (lf 33537051025421) (lf 33537051025421)) (node (lf 833265998702641304) (lf 9150566962934502342742) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057693) (lf 8117360108436166410262) (lf 68725987057693) (lf 68725987057693)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 119858847760436) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 7969669056758351577100) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016041) (lf 7969849211738563002400) (lf 16712016041) (lf 16712016041))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 1008908577555513402) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713499443340) (lf 6125012664882062114830) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507124957360) (lf 8117414170323392626744) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12282175639) (lf 1035927976698888220) (lf 12282175639) (lf 12282175639)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 6789194534027151147028) (lf 53332287348809) (lf 53332287348809)) (lf 8523735103)) (node (node (lf 85837127663781805736230924) (lf 117659287601196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105016045559963) (lf 9372026976508780085344) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843419) (lf 6789122479731647971354) (lf 1843419) (lf 1843419)) (lf 3260709))) (node (node (node (lf 1171591) (lf 3227993) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 8855446060660679245876) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 720652911562194956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 8117396144929766834212) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 12080021509) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 119860458373196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523155985) (lf 6936768483318561112078) (lf 44535523155985) (lf 44535523155985)) (node (lf 1728691) (lf 8117540274411494113342) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 16912449564) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 9298140910026889052236) (lf 34638441930791) (lf 34638441930791)) (node (lf 9150593986187843141784) (lf 855765298430066708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195139)) (node (node (lf 53328528777241) (lf 8855473077860397006892) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860077) (lf 1130491477735243802) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465285902542) (lf 7305703371390492999706) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3244337))) (node (node (node (lf 1384593) (lf 3539303) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 139650191573046) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 8117360102938608271372) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 8117414160427787976742) (lf 7584211023) (lf 7584211023))) (node (node (lf 792721505079378060) (lf 14630838362) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132503030833297) (lf 14362001492) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 6789077440436839301140) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 32437539397643) (lf 138546787287068) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515577) (lf 9371981930616901648462) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 7010483406417541988374) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 801734203301724323) (lf 117659421818926) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 69823216705591) (lf 1130524465097834552) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 891797393983979546) (lf 123709890961569) (lf 123709890961569)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 9371981913024715604014) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624729795) (lf 6789068428839538032652) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 8117360113933724549152) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 131953878499386) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 6124985643284297842702) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210993) (lf 8117423173124600873008) (lf 7584210993) (lf 7584210993))) (node (node (lf 83418980732527781374738436) (lf 1008926172358901850) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 139652607492186) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 720657309608706068) (lf 14564384967) (lf 14564384967)) (lf 2089211)) (node (node (lf 33537319477269) (lf 9297969755648862617644) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424628641944) (lf 9298167937122211463254) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718491165) (lf 7969822184643240591382) (lf 68725718491165) (lf 68725718491165)) (lf 3162395))) (node (node (node (lf 106501) (lf 3391829) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 136351522422836) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 6493947545257412608012) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 7969876233336327274528) (lf 909421) (lf 909421))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015240155307) (lf 9371909862027747311674) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 7969687072256372719630) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 972878680488017976) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 927843783054671900) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 8855365009061525962828) (lf 99517816152213) (lf 99517816152213)) (node (lf 103972048106303450790821912) (lf 792714903646765076) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8523849849)) (node (node (lf 1319063) (lf 131952938975276) (lf 1319063) (lf 1319063)) (node (lf 105015911276715) (lf 1130488178260787212) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843407) (lf 720660608143589402) (lf 1843407) (lf 1843407)) (lf 3260711))) (node (node (node (lf 335877) (lf 3391835) (lf 335877) (lf 335877)) (node (lf 3959791659) (lf 102266795671606) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 6494001588452941152268) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 7969885242734605287460) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365777) (lf 136353133035596) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 8117360104038119899150) (lf 62128917192781) (lf 62128917192781)) (lf 8121131061)) (node (node (lf 10805780631) (lf 963882476215304220) (lf 10805780631) (lf 10805780631)) (node (lf 34638307680295) (lf 981897974504915022) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696388745191374874) (lf 891794095449096212) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3416479)) (node (node (lf 1297089471455658008) (lf 100067235512366) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 68723570810909) (lf 972865487086747680) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800609) (lf 8560081968405024210970) (lf 53332555800609) (lf 53332555800609)) (lf 3424565))) (node (node (node (lf 1646761) (lf 3441003) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 9371873831031705026614) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 8117396131735627300876) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 891803991053746214) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 16107044948) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133264076821) (lf 8117243013746342936596) (lf 51133264076821) (lf 51133264076821)) (lf 8121032793)) (node (node (lf 12550627475) (lf 1008926169741606940) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119897) (lf 981902372551442516) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555816989) (lf 7969714098252183502870) (lf 53332555816989) (lf 53332555816989)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 131953073193006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432213954964701238) (lf 138004279394384) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1900740) (lf 8117540254620284813338) (lf 1900740) (lf 1900740)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8043600170231632674868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 7969822190140798730272) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580074636) (lf 7600977394952135344186) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 7969660050658608447502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161873) (lf 8560172052492199690288) (lf 7584161873) (lf 7584161873))) (node (node (lf 810731505810817156) (lf 11543085084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 738671708118220820) (lf 14430134423) (lf 14430134423)) (lf 8389500989)) (node (node (lf 51131384602653) (lf 9371765739143089799212) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576115739) (lf 9372062999808240975958) (lf 34638576115739) (lf 34638576115739)) (node (lf 139103322218701) (lf 855766397941694486) (lf 139103322218701) (lf 139103322218701)) (lf 3522845))) (node (node (node (lf 1155205) (lf 3539285) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 8265060178308352278580) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 693631313797922828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 990879885126402080) (lf 892971) (lf 892971))) (node (node (lf 11745239183) (lf 3342721) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 9298167921729048674362) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920480632667160590) (lf 7969714093854136991758) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 855787288662622268) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 13825064988) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1008918473160163404) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 7010591491709087449108) (lf 136903762043081) (lf 136903762043081)) (lf 8523817057)) (node (node (lf 1269911) (lf 8265060173910305767468) (lf 1269911) (lf 1269911)) (node (lf 9224227824150619963546) (lf 1130507969604599822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794263) (lf 7969732114849716273178) (lf 1794263) (lf 1794263)) (lf 3506477))) (node (node (node (lf 598057) (lf 3539291) (lf 598057) (lf 598057)) (node (lf 11745468587) (lf 12214501430) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 7969741114352389636108) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 7305703377987562766374) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 1144014369970962486) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 117661569302606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 8117423154432903200782) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 12416393365) (lf 1135019264605519900) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 9371909873022863589454) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853203) (lf 8117540251321749930004) (lf 14832853203) (lf 14832853203)) (lf 3178761)) (node (node (lf 15100813457) (lf 9297978763947629002798) (lf 15100813457) (lf 15100813457)) (node (lf 139100906021037) (lf 846773495223779376) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288977) (lf 7010609509406131847194) (lf 6510288977) (lf 6510288977)) (lf 3408183))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 9371909859828724056118) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521035) (lf 8117414146134136815628) (lf 6107521035) (lf 6107521035)) (node (lf 16175194343) (lf 828759093828583472) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 6493947549655459119124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 113643491687329514818043960)) (node (node (lf 981886983751221386) (lf 1135033558256893980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 1135026961187029076) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605901) (lf 6936723451720333836310) (lf 68725718605901) (lf 68725718605901)) (lf 3178773)) (node (node (lf 99517413499043) (lf 9371864819434403758126) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 6124958620587021942796) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 738678305187987488) (lf 57731273252903) (lf 57731273252903)) (lf 3244351)))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953868501719538221060) (lf 5903633720499123699724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835915977) (lf 7969840204539308245024) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 8855364999165921312826) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 6493929531958414721038) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225344864161882050265136) (lf 990888681219424304) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10256632912558071889926) (lf 12214255644) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93091568025198314593337380) (lf 138553901154406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 6789149498030877360148) (lf 53332287348821) (lf 53332287348821)) (lf 139104999932092)) (node (node (lf 51131384569869) (lf 9371783753541599313964) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178115550791936065562) (lf 9372081016405773746266) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297944780) (lf 1044917583902015510) (lf 138553297944780) (lf 138553297944780)) (lf 3277089))) (node (node (node (lf 122887) (lf 3473751) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 9371909858729212428340) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 6493974566855176880140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 6936768495413189017636) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 11543085061) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 9372062984415078187066) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 6936723447322287325198) (lf 16040714383) (lf 16040714383)) (node (lf 679987) (lf 990895278289190972) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 15033171996) (lf 5972893719) (lf 5972893719)) (node (lf 846776247694688404) (lf 8265123241897275113548) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1117015867454570696) (lf 7010609506107596963860) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8389533793)) (node (node (lf 1564823) (lf 9371909854331165917228) (lf 1564823) (lf 1564823)) (node (lf 33539064504365) (lf 972858890016981012) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114521807) (lf 8117315074638915878938) (lf 17114521807) (lf 17114521807)) (lf 3457327))) (node (node (node (lf 1384583) (lf 3408231) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 126456051843126) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 7010555458514021908492) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 6936804525309719674918) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 688133) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 131955220676686) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 8117540248023215046670) (lf 6107586579) (lf 6107586579)) (lf 8523800679)) (node (node (lf 14564139161) (lf 1144027563506122780) (lf 14564139161) (lf 14564139161)) (node (lf 855785096552530070) (lf 8855446074954330406990) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510733439131) (lf 8117261029244364079126) (lf 121510733439131) (lf 121510733439131)) (lf 3293449)) (node (node (lf 11476967587) (lf 9371783754641110941742) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198956) (lf 855785090914435128) (lf 138551150198956) (lf 138551150198956)) (node (lf 12986944727638820388896) (lf 855768596964950042) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522871))) (node (node (node (lf 10403029131) (lf 3359091) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 9298194941127789690934) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 8117423153333391573004) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 7305757426680649449520) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 17046683653) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400518164) (lf 693635711844433940) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16711876792)) (node (node (lf 51129505521691) (lf 1144050653250650140) (lf 51129505521691) (lf 51129505521691)) (node (lf 136901614297257) (lf 1144037459110920276) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057749) (lf 7010555464011580047382) (lf 68725987057749) (lf 68725987057749)) (lf 3293461)) (node (node (lf 12148088997) (lf 1144009971320127534) (lf 12148088997) (lf 12148088997)) (node (lf 140200551833775) (lf 639588118269378572) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407277777063) (lf 7969741125347505913888) (lf 131407277777063) (lf 131407277777063)) (lf 3547567))))) (node (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 8486511175887282241582) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (node (lf 127558852591782) (lf 7305703374689027883040) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 11476885643) (lf 3539315) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 119859250413626) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 1044912086343876620) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 7305766433879904206896) (lf 16040714415) (lf 16040714415))) (node (node (lf 46731190542357) (lf 123154362794068) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 6789122476433113088020) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1007707)) (node (node (lf 51129237069837) (lf 6862999537914772619308) (lf 51129237069837) (lf 51129237069837)) (node (lf 1116994424628740264) (lf 9298140915524447191126) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718556749) (lf 8560081966206000955414) (lf 68725718556749) (lf 68725718556749)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 123157382692916) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 8117243009348296425484) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 8117423164328507850784) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1080966172667183162) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120960038027404) (lf 6493947546356924235790) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175186096) (lf 855785089639366712) (lf 16175186096) (lf 16175186096))) (node (node (lf 14429659287) (lf 1116992771199516700) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740181) (lf 138555109113976) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 6936768486617095995412) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529086)) (node (node (lf 12819112091) (lf 119858310889516) (lf 12819112091) (lf 12819112091)) (node (lf 103916399648939) (lf 9372081019704308629600) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101255887) (lf 6936696432321592819738) (lf 15101255887) (lf 15101255887)) (lf 3309861))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 9371981916323250487348) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7969714092754625363980) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 7969849213937586257956) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 12080701492) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 123158993305676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 7010555459613533536270) (lf 62127843434569) (lf 62127843434569)) (node (lf 16778936498) (lf 8117459212916736180292) (lf 16778936498) (lf 16778936498))) (node (node (lf 5972959257) (lf 17046683676) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 9371927886321861476428) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117015867454455960) (lf 7969849205141493235732) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3227907)) (node (node (lf 53328528777233) (lf 98967723868206) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570860061) (lf 1130506870898262042) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 792718202181648410) (lf 1843297) (lf 1843297)) (lf 3260721))) (node (node (node (lf 1646737) (lf 3309929) (lf 1646737) (lf 1646737)) (node (lf 6862972516324592599178) (lf 8043699250522946633782) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638143177) (lf 8560081960708442816524) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 855775194034716710) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 15033171973) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 14630469716) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 7010438369321756573716) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 50029725442059) (lf 139646433132572) (lf 50029725442059) (lf 50029725442059)) (node (lf 31339772813353) (lf 9372026966613175435342) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817045) (lf 7231844335302459260950) (lf 53332555817045) (lf 53332555817045)) (lf 3260685)) (node (node (lf 1351717) (lf 119858445107246) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1130524465366270012) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823844512) (lf 972862187813601306) (lf 123709823844512) (lf 123709823844512)) (lf 3309881)))) (node (node (node (node (lf 548883) (lf 3375437) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 9372026949020989390894) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 6936642381429482881036) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757367775272) (lf 8560081971703559094304) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 136351925076026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 6493920524759159963662) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856716849) (lf 7305793455477668479024) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 1144034161180262490) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 14564384919) (lf 7969714097152671875092) (lf 14564384919) (lf 14564384919)) (lf 2056411)) (node (node (lf 51129505521685) (lf 100067101294636) (lf 51129505521685) (lf 51129505521685)) (node (lf 1116994424494424216) (lf 9371954913417183887446) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709890977997) (lf 8117396137233185439766) (lf 123709890977997) (lf 123709890977997)) (lf 3375389))) (node (node (node (lf 172037) (lf 3424597) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 138550545711156) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 6789095450437302304780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 891800692518862880) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 9298140900131284402234) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 6125039686479826386958) (lf 43435743043599) (lf 43435743043599)) (node (lf 958547) (lf 990893079265935416) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 963872580610506780) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 9371873843126332932172) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297584074776) (lf 7969786154746709934100) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523849841)) (node (node (lf 12819112079) (lf 136350985551916) (lf 12819112079) (lf 12819112079)) (node (lf 105015911211163) (lf 1130491476795719692) (lf 105015911211163) (lf 105015911211163)) (node (lf 2089185) (lf 7969714100451206758426) (lf 2089185) (lf 2089185)) (lf 3375405))) (node (node (node (lf 335889) (lf 3440987) (lf 335889) (lf 335889)) (node (lf 3020251147) (lf 8264979114614571089974) (lf 3020251147) (lf 3020251147)) (node (lf 7047028807) (lf 7010510422517748121612) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 972867685371740196) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 138552156323916) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 7010609502809062080526) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389566549)) (node (node (lf 12416393367) (lf 981896874993221660) (lf 12416393367) (lf 12416393367)) (node (lf 30239992635415) (lf 1144027563506171982) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191309338) (lf 972858889278717972) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3514795)) (node (node (lf 1297089471455625232) (lf 7527091332868290822190) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570745373) (lf 1130524463487221792) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321745) (lf 7010591495007622332442) (lf 6510321745) (lf 6510321745)) (lf 3473717))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 1008906378532257846) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107537483) (lf 7010609501709550452748) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 972868784883367974) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422740499) (lf 15436144742) (lf 3422740499) (lf 3422740499)) (node (lf 1080961228892078224) (lf 16643981396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972254741) (lf 5903651739295679725588) (lf 48933972254741) (lf 48933972254741)) (lf 8121032761)) (node (node (lf 12550627467) (lf 1135026961187029020) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 1144031961552699476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133398294605) (lf 8117288050842128351254) (lf 51133398294605) (lf 51133398294605)) (lf 3244303)) (node (node (lf 10773096719422698307588) (lf 136351119769646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105015911309487) (lf 5460875833932270125068) (lf 105015911309487) (lf 105015911309487)) (node (lf 1900708) (lf 6125057710773940551712) (lf 1900708) (lf 1900708)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 666609716033650700) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 8117396142730743578656) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8265060181606887161914) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 8117234003248553295886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161841) (lf 891809488611885104) (lf 7584161841) (lf 7584161841))) (node (node (lf 98966046916740) (lf 11677319196) (lf 98966046916740) (lf 98966046916740)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 7969732111551181389844) (lf 14430036119) (lf 14430036119)) (lf 114852565098911132447113276)) (node (node (lf 33537050976269) (lf 102266124582956) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 8855446081551400173658) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160135155916) (lf 7969849206241004863510) (lf 123160135155916) (lf 123160135155916)) (lf 3178785))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 7896134304032744914996) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 7969687071156861091852) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 1044923081460154400) (lf 909411) (lf 909411))) (node (node (lf 13892722831) (lf 1105948) (lf 13892722831) (lf 13892722831)) (node (lf 131403519221903) (lf 9371954898024021098554) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893198023) (lf 8117288046444081840142) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7969849227131725791292) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 688156) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571364) (lf 1117004865827668044) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136903762043033) (lf 828743700665794580) (lf 136903762043033) (lf 136903762043033)) (lf 8523751521)) (node (node (lf 1269903) (lf 8265069181109560524844) (lf 1269903) (lf 1269903)) (node (lf 9224218816401005428890) (lf 720657310883774484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114554575) (lf 8117306067439661121562) (lf 17114554575) (lf 17114554575)) (lf 3522861))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 117659958689846) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 8117315066942334484492) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 792724799251415078) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 119860592590926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 891790796914212878) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 14563877013) (lf 1144026463994478620) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091763) (lf 9150566958536455831630) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853195) (lf 5903651740395191353366) (lf 14832853195) (lf 14832853195)) (lf 3211529)) (node (node (lf 123156108083344) (lf 9371765740242601426990) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 1130506872374657072) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287299617) (lf 846761397710192666) (lf 53332287299617) (lf 53332287299617)) (lf 3424567))) (node (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 8855446061760190873654) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 7305766414088694906892) (lf 13893214411) (lf 13893214411)) (node (lf 17114734831) (lf 8117396151526836600880) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 16643981317) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 123159664394326) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632852) (lf 6789095454835348815892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136904835801273)) (node (node (lf 18143888236565) (lf 1144040757645852700) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 1144034160575987796) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398229021) (lf 747680006884605974) (lf 51133398229021) (lf 51133398229021)) (lf 3195157)) (node (node (lf 11611185315) (lf 8265069182209072152622) (lf 11611185315) (lf 11611185315)) (node (lf 140200551866543) (lf 6493893502061884063756) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 8117306070738196004896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277119)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 113261777895476) (lf 1384489) (lf 1384489)) (node (lf 11953868503918762827780) (lf 7010438364923710062604) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16712081641) (lf 8117414157129253093408) (lf 16712081641) (lf 16712081641))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 9150512904345811009594) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 7305586271203111387150) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 1044931877553176624) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777027746147745798) (lf 918834384642424860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 7010510426915794632724) (lf 48934106603593) (lf 48934106603593)) (lf 2089087)) (node (node (lf 85837127663781805736280084) (lf 112161729380396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124557991190806554) (lf 8855473106447699329120) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553499295948) (lf 6051252716781923729434) (lf 138553499295948) (lf 138553499295948)) (lf 3326241))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 8855419039062914973748) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 6789122472035066576908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 792723699739787300) (lf 811051) (lf 811051))) (node (node (lf 13892968591) (lf 11543830572) (lf 13892968591) (lf 13892968591)) (node (lf 7010555477762724118670) (lf 113263388508236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 7305658328797149446158) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111830139851395718072385586) (lf 8117540273311982485564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 15435874332) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163456660) (lf 8486484170782192386124) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1008925627905540248) (lf 846758099175309332) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121098337)) (node (node (lf 1564815) (lf 8855419034664868462636) (lf 1564815) (lf 1564815)) (node (lf 33539064504349) (lf 1130524462681915412) (lf 33539064504349) (lf 33539064504349)) (node (lf 1761487) (lf 6789194537325686030362) (lf 1761487) (lf 1761487)) (lf 3506479))) (node (node (node (lf 1646727) (lf 3424615) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 131953610063926) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 7305703363693911605260) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 828753596270444582) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 136353267253326) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 5903633724897170210836) (lf 14698602707) (lf 14698602707)) (lf 8523800663)) (node (node (lf 1269787) (lf 117653516222492) (lf 1269787) (lf 1269787)) (node (lf 828762948696850582) (lf 9298167932724164952142) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569883) (lf 6051252714582900473878) (lf 14698569883) (lf 14698569883)) (lf 3326217)) (node (node (lf 12013838499) (lf 112161863598126) (lf 12013838499) (lf 12013838499)) (node (lf 138551150149804) (lf 1130507972423172152) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101305049) (lf 7969849208440028119066) (lf 15101305049) (lf 15101305049)) (lf 3178809))) (node (node (node (lf 11476770955) (lf 3391859) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 112162668904506) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 891789697402585100) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 846773492338098224) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 17046741118) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 7969687075554907602964) (lf 1761367) (lf 1761367)) (lf 136904768684216)) (node (node (lf 15944730714125) (lf 6715398563727063498796) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297241) (lf 1144040757645852756) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555767837) (lf 7305703369191469744150) (lf 53332555767837) (lf 53332555767837)) (lf 3326229)) (node (node (lf 12148121765) (lf 9150548926545760272430) (lf 12148121765) (lf 12148121765)) (node (lf 17114325175) (lf 7969633027961332547596) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 8117315077937450762272) (lf 128108608413863) (lf 128108608413863)) (lf 3178821))))) (node (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 8855446057362144362542) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (node (lf 130857387475110) (lf 792721500716531744) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511117) (lf 123157785346106) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 8117540246923703418892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762097385646) (lf 855780691592855600) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801187861) (lf 138547525812308) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 6936696429023057936404) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1007675)) (node (node (lf 51131384569883) (lf 98967589650476) (lf 51131384569883) (lf 51131384569883)) (node (lf 1116994424628740248) (lf 9371927891819419615318) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 51132995575837) (lf 6936804516513626652694) (lf 51132995575837) (lf 51132995575837)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 126455917625396) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 5903651734897633214476) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803241) (lf 7305793446681575456800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863553039) (lf 3441023) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 1144016568389894202) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120960037978252) (lf 7010456380421731205134) (lf 120960037978252) (lf 120960037978252)) (node (lf 16175136944) (lf 7969849224932702535736) (lf 16175136944) (lf 16175136944))) (node (node (lf 118209782161559) (lf 12482723868) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996995749) (lf 139654620758136) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769429) (lf 7010555462912068419604) (lf 66526963769429) (lf 66526963769429)) (lf 17114718399)) (node (node (lf 1319067) (lf 123156845821996) (lf 1319067) (lf 1319067)) (node (lf 103916399648923) (lf 9372026979807314968678) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603735) (lf 7010483408616565243930) (lf 17114603735) (lf 17114603735)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3342681) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 9372026952319524274228) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 8117288045344570212364) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 8117423166527531106340) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 981883683873701940) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 126457528238156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 792711605111881742) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 990910671452045392) (lf 8389599349) (lf 8389599349))) (node (node (lf 5973155865) (lf 927853678659469340) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 9298167931624653324364) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 8117423157731438084116) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 1297054836503805968) (lf 9150395804158429397038) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 33538661785629) (lf 1130524463084568602) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555800657) (lf 7969786158045244817434) (lf 53332555800657) (lf 53332555800657)) (lf 3309873))) (node (node (node (lf 1384601) (lf 3359083) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 7010591487311040937996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8523735143) (lf 7969849215037097885734) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 15033475168) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 15033172052) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 981902380672499858) (lf 675621313334919188) (lf 981902380672499858) (lf 981902380672499858)) (lf 2039929)) (node (node (lf 50031738724379) (lf 1117010363385823260) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 9372062995410194464846) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817037) (lf 7305631311597431685142) (lf 53332555817037) (lf 53332555817037)) (lf 3326221)) (node (node (lf 29140078338083) (lf 123156980039726) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216672815) (lf 972881979761164350) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 990876586591518746) (lf 843875) (lf 843875)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 9372062977818008420398) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 7010429357724455305228) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605859799080) (lf 7010591498306157215776) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123788) (lf 138550948364346) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939109294114947140) (lf 7010429358823966933006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 882802289357127728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810731505810817156) (lf 1135030259721961477) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 131956428636256) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 8117288049742616723476) (lf 119311441649815) (lf 119311441649815)) (lf 2056379)) (node (node (lf 33537319477261) (lf 8043600165833586163756) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 9298194958719975735382) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 7010609507207108591638) (lf 139103322218715) (lf 139103322218715)) (lf 3473693))) (node (node (node (lf 303109) (lf 3473749) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 139650057355316) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 6936669403027247153164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 7969885240535582031904) (lf 1007725) (lf 1007725))) (node (node (lf 9961593105863934074886) (lf 3244417) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524477583) (lf 9371927876426256826426) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551622) (lf 6493974567954688507918) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 8117540271112959230008) (lf 958515) (lf 958515))) (node (node (lf 14429905047) (lf 1116994970222805020) (lf 14429905047) (lf 14429905047)) (node (lf 103916265447573) (lf 963882476215369804) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297449857048) (lf 8117360107336654782484) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 8523849825)) (node (node (lf 1319055) (lf 138550008840236) (lf 1319055) (lf 1319055)) (node (lf 9224227824150620029098) (lf 972854491970469900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698602703) (lf 8117288053041151606810) (lf 14698602703) (lf 14698602703)) (lf 3440941))) (node (node (node (lf 335897) (lf 3473755) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 112162400469046) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 7305658327697637818380) (lf 5436416069) (lf 5436416069)) (node (lf 137454927036586) (lf 6936768496512700645414) (lf 137454927036586) (lf 137454927036586))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 139651667968076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 8117414147233648443406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8389566517)) (node (node (lf 14563877015) (lf 1035940071326973980) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 8043744299713359953998) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 990873288056635412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 10625756950164750401552) (lf 8264961095818015064110) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916399665325) (lf 1130507971215212582) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555735073) (lf 828746999200677914) (lf 53332555735073) (lf 53332555735073)) (lf 3506485))) (node (node (node (lf 1138699) (lf 3506539) (lf 1138699) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 1144014369366638646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107553867) (lf 846753701128798220) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 6936804530807277813808) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 16107044869) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 6051225691885624573972) (lf 64327403610133) (lf 64327403610133)) (lf 8120901689)) (node (node (lf 14698111115) (lf 1135030259721961500) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289750364184) (lf 1008926169741606996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718605909) (lf 738672807629848598) (lf 68725718605909) (lf 68725718605909)) (lf 3260687)) (node (node (lf 10773132748219717271556) (lf 138550143057966) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819325111) (lf 5534662810227242549260) (lf 12819325111) (lf 12819325111)) (node (lf 1605796) (lf 6493992592248802672672) (lf 1605796) (lf 1605796)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9297996781644673400884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 7969660049559096819724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 7010609512704666730528) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994343) (lf 9371864826031473524794) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 5903633721598635327502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 7969885249331675054128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 98966248267908) (lf 12080021532) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339638464533) (lf 131956831289446) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 8117306064141126238228) (lf 972895731106496662) (lf 972895731106496662)) (lf 16980590812)) (node (node (lf 51129237020685) (lf 8855274919476792344620) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 9298167939321234718810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295962) (lf 8117423158830949711894) (lf 138553499295962) (lf 138553499295962)) (lf 3211553))) (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 9371873829932193398836) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 8117261023746805940236) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 8117540257918819696672) (lf 909387) (lf 909387))) (node (node (lf 113811198713999) (lf 123154362794012) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 9298239979323086733370) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197967) (lf 7969732108252646506510) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 8117423179721670639676) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 14362001436) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571348) (lf 1135019264605585484) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 136904298930377) (lf 7969822183543728963604) (lf 136904298930377) (lf 136904298930377)) (lf 8389599345)) (node (node (lf 1564827) (lf 9371873825534146887724) (lf 1564827) (lf 1564827)) (node (lf 9224227823600260169882) (lf 792714904921833492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794255) (lf 7010510430214329516058) (lf 1794255) (lf 1794255)) (lf 3359023))) (node (node (node (lf 1187975) (lf 3408225) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 119858981978166) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 6789194529629104635916) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 7969786164642314584102) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 1008908580172857402) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526761) (lf 123159127523406) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 972855590743834638) (lf 6107603027) (lf 6107603027)) (lf 8121147479)) (node (node (lf 12416458905) (lf 1080977167783411740) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 9371927887421373104206) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853147) (lf 7010456384819777716246) (lf 14832853147) (lf 14832853147)) (lf 3227913)) (node (node (lf 2617548835) (lf 102266258800686) (lf 2617548835) (lf 2617548835)) (node (lf 103916332548268) (lf 1130507971886301232) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288929) (lf 7969840201240773361690) (lf 6510288929) (lf 6510288929)) (lf 3473719))) (node (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307602444) (lf 9298167919530025418806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980291) (lf 855760900383555596) (lf 13758980291) (lf 13758980291)) (node (lf 16175194319) (lf 7010609521500759752752) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 126458199326806) (lf 3557187603) (lf 3557187603)) (node (lf 102762974708232082422267924) (lf 6936669407425293664276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16712007896)) (node (node (lf 18143888236557) (lf 1135039055815114780) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107974297) (lf 1080987063388209236) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718605853) (lf 8117315072439892623382) (lf 68725718605853) (lf 68725718605853)) (lf 3227925)) (node (node (lf 12148056227) (lf 9298086850338686091310) (lf 12148056227) (lf 12148056227)) (node (lf 17114325179) (lf 7010402336126691033100) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 6494001599448057430048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887)))) (node (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 12080283700) (lf 2751782949) (lf 2751782949)) (node (lf 13758931139) (lf 7305586270103599759372) (lf 13758931139) (lf 13758931139)) (node (lf 16175145161) (lf 7305766425083811184672) (lf 16175145161) (lf 16175145161))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770743823) (lf 9298086856935755857978) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793800333) (lf 8117243010447808053262) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175186152) (lf 8560280138883256778800) (lf 16175186152) (lf 16175186152))) (node (node (lf 84023517546404981246148614) (lf 927841584031383580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 136355548954736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 747678907372978196) (lf 66526426882133) (lf 66526426882133)) (lf 8523800687)) (node (node (lf 85837127663781805736280076) (lf 113261241024556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105016045559987) (lf 9298194964217533874272) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101288663) (lf 6125039693076896153626) (lf 15101288663) (lf 15101288663)) (lf 3195173))) (node (node (node (lf 319495) (lf 3178841) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 9150566944242804670516) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 6936696424625011425292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 8117360116132747804708) (lf 614443) (lf 614443))) (node (node (lf 7600842263877932630150) (lf 11678048302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 13690896460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 7969741115451901263886) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056403) (lf 8117459209618201296958) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 16107044892) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 8855419052257054507084) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570648) (lf 7969840197942238478356) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1729451534465302640)) (node (node (lf 855771900466610318) (lf 9150566939844758159404) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 68723570860085) (lf 1130507970141470742) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089175) (lf 6936768489915630878746) (lf 2089175) (lf 2089175)) (lf 3522863))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 136351656640566) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 792710505600253964) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 8117396146029278461990) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 1106004) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 138552290541646) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 6124994653782087483412) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 32437539397651) (lf 119852807913500) (lf 32437539397651) (lf 32437539397651)) (node (lf 855785096552431766) (lf 9371954909019137376334) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698504347) (lf 6493974572352735019030) (lf 14698504347) (lf 14698504347)) (lf 3178765)) (node (node (lf 11476983971) (lf 113261375242286) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 972878681226281016) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 8117423161029972967450) (lf 15101304993) (lf 15101304993)) (lf 3211577))) (node (node (node (lf 13624254603) (lf 3424627) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 113262180548666) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 7969885229540465754124) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 7969840213335401267248) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 17046683655) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 139652339056726) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 8117261028144852451348) (lf 48934106488855) (lf 48934106488855)) (lf 136904768684216)) (node (node (lf 33537051025429) (lf 95669054717996) (lf 33537051025429) (lf 33537051025429)) (node (lf 136901614280873) (lf 1144046255204073556) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057741) (lf 792716003158392854) (lf 68725987057741) (lf 68725987057741)) (lf 3162391)) (node (node (lf 6641602578041397330052) (lf 9371909855430677545006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 8117206980551277395980) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 6789194540624220913696) (lf 131407143297191) (lf 131407143297191)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p32170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc40be8c88a03f407c2c3857516e5407e4b1856d12d940761be812306b53ee633b8fb8a037179c33586e3040e17da80cc13f1e811f9e16486a68ea31d443f3501786c61be280ac2c90d41404e3e687b190f21ec2808c46f1dad403e33b86a09dbf36846cfcd0302fa30ea680c24f1dbd30e66cf8c3902fa34027f6c6151fd9403613c864ea0171854804c6730d3d401e801820105920a8a802c6770d49400e30a90018ce61a827ffc3f11fdd3ff626c854a903b21e440e4ffb9ff230fc0be8da49ff305d40c48c2e9fbb13b47ee4ff78e0e093c1f083949feb178c79d4ff38c8e1a927f8c7bb0fd93c0678086bc8f6f228c3db4b33966601527f7c6750e513fb6339860290bb2174445881a9fd718742f54fe98cce17d27f3c14503991d5e443875700a93eb62678fad00a93ece02a8fb303d53f960a285d708a2210a7f1c83f0eff22443bf45398a7201b27f0c42b158d210e421852c9f7f055c7df487d913221f435e4fdf83923f1e7e387829fbb3f5c0858fdb90821dd644987749087210c4438fd98f3207327ebc4510a5d2cce3b08754839f1e640e748d38ad22cca467c8cf0e5e234a7eacb6f0b0a2cea599c5730ade2cca7e9c0e7023915e62bc8b479fa62d1c2b68b789fa715942b38b368af32e5c5a1857916e53f463f087c29f9f2ca41f289ee9f9b3f1459447d591161f527e5c70f07b521fe445887f0d791da644887689f93210c7e3c8870f313f1654783e314c13f0e42f87ec9eb31b842808f590be91d8644987609f8305647dfc0e100d93ef63218fbb8c3a1a7a7dcc6250d3d3ede0ad86f89f6b20a427a4fb38f3e1d523e9c7e90fa51d6602a875910893eb67d687569f6313447d7c8431f5b221c41047a18eda221c3d04fab82b601b2428c6dd09b2152c42888590fde22ac1cc86390e493d4633786dd1ea13ea614383da9f4f0b6c7d2c67905853e8e1cc8f9d0aa13e862b0864f09ca138c12c825500513e7e187830d1edd3dde38586831eed3e763f887fb10a53e6e385867b0e5120e644588389e131c1c0b385751e113e663fd87f09f2f1f5c42fc87910bd3d3e38383e31e9d10e621c86009f2b01ac17647198e1e1c6240bc8a3102d3d6e2f38f5a9f2710ac2fa4ef38b02196c0478ef29f2305ec0c68cf89f1f08fc1c64f8d9a8e062c7124f7188c601b276ac70f1da60ed476a830d061e3dc27c5c4d90a911e2e448878a9f131e6c7c3c75900a93b4e387864d04c2098c76947e1910e1f823f2c8550fc93e1626c85028ea31d443d648978cf21a92436c86d0c811d2e3a588969f070c1c3df4f8184ba193a424c8a310913dfe33b869e9ea71c3c1838f529efb146c281453f8e1e0c1c1f783b08a7714ec034853e85d3090417242e785d2018c1734f7b825e0d820e5c175039511f6240847d005117e62f385f89ef311d47934f7787ea1ca21fdc3fb0e513dd611b82310bd9219e3a888670c813dce40988590f651d363a68850909722644254f71890a120c0144f6f88f611dc0144ef59dea212a7b6c087081e03fc0144f6b9ebe229a408c87910213da632a84c108d63d9e04784929ecb135c2b685489ec702f412e83f305853d8612e82c28f7f04bc1ad474f8e9e1efa3dcc7b91ebf222c42e4f5d849e0a8a1c3c3870c813d6e21585f89eb3217c43c883a9eaf037c1754f558c82213c43c886c9ea70fbc1d74f518e0a093c1f281671ddf3bbc3924f4f85f20e527a6c24f05f20e727a5c4d50a013d262a484931092228c4064f479092228c44a47bb90f21eea7a2c2130cfe085a7a1c047042619fc7874f4186e601543f1875990e61d6279fc30b0d8a03ec1ad4f3d880a10f279dc0e103a9026e01982870135072e09e80e90212072c79cc77511261e5a79bc0cb038d03ce07a80f30d893cd6026804b00e60242799c301075d3cc633c809b00fe097c3274f2f85fe0d6a796c5090d8938b67168e2f089238c2795c0ff0aba139a716c44b08aa38b22ffc5ff0c9d3ca6024840b08ea10ea713ce270892111c7144e279c5a113c71344b5896a102c21d4ecf9d9e3ca421f840509413ca622d84a09d9f12d47674f278e1e095c3274f258cfa3c8e23a864e9bdb08841138dec9e43011c11a806c9e3f08b41b6410f81e2054c0874f1d84a63c6e23c864e8a2314443624f198092117c0364e358d2a1a6471a4f17850e0bb278ac2891e213c4e1458f118066026a3cfc8930f3d3c3e1188f0e98a303746284f0f808e076410b4f0d808e08cc10c480591222012785c7010fce1fbc3a8874d112a21442a5854d0d5a18c438a4f0987361aec2a74f078e121c62782cf030e2a22543a887e710f60e5431e86bc9e0718b431986bd072a3c0643f888b0fd53bfe07781149dfb3b8431f84949df7018429e486f902619043a6886e9df3135428d85009def228c3f34ef58e962292779c4bf1de311ac2494ee18cb63b82777cee307313bb63c188870ed93bae0f282c904e13ba638684790ac11c6e384871a9dcf118437b4ee5883e00a2771c8a50fd322643f44ee1811e09d276fc2f307293b762318628903f1da4448881e90d319044528387913221a21c2c38700ce0e1276dc2f907353b66183830d042d3b5e38284d70ade1522450c8a311413b562b086c307693b4e2b084e309ca00a2768c67f0422181a767c40b08853b36235842b095d3b2e030806705d9) (ReplayFast.packedGroup 6 0x12ca86ec3a70d89436e39c8b1e88fb11f432750d98f861f841ba50b5878a059c85a50d78c761522862c6cf0cb2431286ac4f521a720ac41b50d182ce214283cc6cf20f1433e28f8502a19b147c27950cb8cae415a864c3010769431e0fe85ec9f2f1b8c103901b1f2e0d42862c3c90e29430e2f386e310fd430618083b09e9b19c47a64b2b88de11b459550bf8eba22527c4cf89038d42f63ab876ca17701ac03385449efb13547be50b98c7a41ba85bc2f9072d42d67858396a167037425150b1846a0862857c6090bd93f460ab838a85ab3f4416a50ad86020cda83ac4d520e942ae0fe85eea15301842a250a785e60e6a852c24b0731428e342864ea143095c1d7509f86021b1284ec2570969426e03e8f10a13307cc14550978812108a84ac6d110fd424e37b86010a32109428050918c121bda847c613211142363a6854aa1131804302867f1eea4224109508b83ba07fa844c1d90bd9421e202843aa10b20444175083907a21c2840c5930e2d41fe33d845d08ca1802058c25f01620b0a83ec237042541ee1dc8f06864b03cc1928112a0f30f2c38a5077882e1fe402a50758a3e1402839c45f0ded3b9e3108ee6884310842f5507184ba0b1a837c74d10e141b637c84650df541ae1218628a0d308fc1c1506785860b1412d8216a0cb140441c884c8f8f1f1c3aa506384ba0eba830d0570a99417e2ec85d31c5d417607981129f4315b47d08878a0b707f419a5059914a212c43c50579e8e1c5282ac6590e29410e08f90358efe1d227ffc6e11152229c42f8839110e140430485190dfd3ff62b3846d11013fe62ca87169fdf164438b4fe9897e22ca7e9c81d109d3efe26c857308da15227d6c4d71f4711bc2a44fa189e63e4e401884c9f1711b42a64f65849e0e727acc4d51037206c41c85009e9b091c4364f49880a10fa43cc46d10f13cc60208fac9e571c347d04f178e0e3e8a784c7051e913c163808f049e07179c7ac4edb88da3c22428c70710a13b3e0198f308c5f18bc7814ecd8dc23e4a680c0491d9d22ce3348ecc9147179c82148998e163ffa1fdc70b07f5224e0c690349123062c7fc488b8e0e3402444c03d1fa5221e2f38fe8910b08fc7df48838e063ff2440c7051f1521ee1f08f4c90f31c147b248738a123caa42cc0df1e2d0e663838398821300b408445f58bce17d20f6c02f03d907be01781ee83d700bc0f544198062106220bc031082d106e018841a812b00ac04a409180560242049c02b0125047e01e811e823b00f408e4121807a048208dc03d02350436016810c815300ec05440ad807602b2055c03b015502be01d80ae841300fc104441d80621072085c02d021520d63838eda885f01042174431808210c2216c041085910ce02084328bef179c2fb482b913220aa3aec8a30eb9208e45188348e8f21cc3a3480190e620023d5c8730f551e8e43987a28ecb21cc3b247c590e61f123b7c8730edd20264398822900f21cc4044745910e1d123d4c8870f511e0e44387828eef221c3bb47fb910e201a3edc7fb0fb51f463fd87d08f6b1fec3da47938ff61e4a41ec859107920c642c883090272164409479190b21e42436c87910d921de43c8876905b222c44447cb91161f2a401c88b10591fe63fc8802908f1fe442348278ff2209a432c7f91165202e3fc880a90ab215443247f790aa1fda3e3c8550f8d1e9642a87a48e87224c3a147ff91261ffa3d3c8910f4d1af644286bc90e3220c35e486b91021af23aec87b0d79190643886408eb721ac32040558eba01523aac75b00a91d4e3aa80548e931d4c02a40118e9200423a3c74700211d163a280108e871d0c0084eef87ca19bc3818167049e3bba3f8c7f10ff622b439243958e0e0e521cec70707390e5e383839687371c1c1cd47158e021c52392c7030e491536382854c8aa31c142a845498e0a15222a5c7050a95153e382854e9f4f1c2c7f74f6384a63e9a7a1c2311e853d160238f448137037c04d4f3d80923cf2799c6851ec512d63878f32821f012425a4035806a043a829c07b1e29084e0238212842b011c10a4217808e085a10dc047043510fe024843e88870124221443d809210f221dc0490875110602484408e531c2c3944219808e086276cc0471db10ede38783b68ac31c342b040a18066028204ec0330139045601a8114822300d408840bf808602fa77fc0351dfd04c60228130813f00cc04f40a38066028a089c0350225045e01a811683ff00dc0ff44238072108a1d7c70f075d0ec638783b087671c3c1d943b58e1e0ed238bc7090e2d2e6e3808b9a9f5b11247d6505193d6081c58b504f964227bc16689aea09b306c66e817d1aa9412e131826120931b14823c4df09c200a275cceb91c32174c70d4eb98bb2175c75c4fdd828200c47ee50459c9e39bc1a38d78a087199c2fb504184223fb281fc5ed0df208ec817503d8c3a1bda81dc30707de3dea5cdc7050e062e6a21cc6770c2a10e281cc2e320092e3e36d86dd171d40b61be902c9dcf3b9c2f5503798f6351c0c48e24a03f05640ea4b3788ba118420845398a6e14e24a9d01f12a62cdc2b88b42a06b05d40c48c36a067053c0a686faa06314d428b502f8dee1be40ad8382a05b0dec036502b963610ac57e50298c4e0dec37c5027988234240cb8e24a04b069c2f25023808a011c1b050219942)) (q (ReplayFast.packedGroup 6 0x374788527997aa03e293bc4890916027462c5275842e393a939c4ed24e3108c73c526f880a116c211526d88c214f2935c0cf0916024a934c23706b1499e03980929fbf04dc7ef811ca4531f943c3512d826a44b49145265857239da931c61d0d4149862ec81c8a4bf117421d525d80f2035c04e525b86aa1b1292cc2430719495e078923aa30f01048c3525586023cb2929c015003201b2009c013002e01b2191c3230d89494643e885b0bf1493e24f8422a0ef01042019076a49b19f4301519f827a467a925c32f0069492603e807f0c9d47c611891f0a48f12ac0555225853202a27eac02d2449254e016814108aa48924a6c0d71e2100ce01980dd00d925261fe83ff042516161ea871a8af316142bc8fd50aff15ec2bf8b308b0b234c2bc42b592a60ad44a485890b0a25324a4c2b512be162c59842b58aee15bc2b98948855b0ab415a864ea33b111403287fd233a122404e524589fe0472921c0e9062e0422913c26b012909de111922684df09bc31982769f933f2429452418eaa1f941b6523f826e03ac7ef811aa47b08a41a2836ca47705540885239897210ea77dc0651df548de121823b0bd944b6896810a9fb303447ec40ed81d603b4837854e8107020c15680be9e73072479c810aa46b116c25c9086a46701d40544891912230040bc8c0ca4630a2c14880df013948be543922d87c62962915c1352453039c08d522786860db2005c00b03d548967c387790215488e0a480ef022148860b38a8ca2930e148a4838a9f67075c7d9521f80f202fa7eec17501d23f7290ec06300c20e3290dc06900d60e3290cc0f10229485e3b480a8a42b46a43ca5213803a0272908c1370239483e4008784a41b15ac572520b8736482631f854ea40f3e4c27a520589b2152a901c2e30d4948060a981169fb31d5c7ec51ff8f8e0b3a8fec15b00da08fc11d828c8f4f1e9c3a451fb85b61a828fcc243070547de4298f99072d47d6237854ca23b0e0c1c6833f0dce447408f47598eb214a2422c44b080613b4218852b100e21128f9c5fd0ded47c60ec81fea3df037c7884cbb99760a6c1508e4e997732ec14b81b5198532ee0da8cbaa3db0c3413083aea3d7181c83e8600a3d317bc11e85eaa3cf037c25151e581c2407a8f1c6110bd547860db83b4a197185434f4fbf9f7e15cc86551df8bce3b328eec6c30aa6157476983b6a3b71a4c257518fa31e019480f41cf8eae073a8ecc07b0765475e11c82e4a3ab0c14079833aa3a703fc27351d1860e0eba3f3c65b0f621f9c13850098c224022435c86d10d5473e178875ca39b0cbc37d51cb903a12ba8e4c3630a321bea781c42b1e05471e38591c585fe1b128e1c1e50bdd47061258394a37f076410951bd83fa0a2a8ddc3791e5d438638790e08fb7406c10388630fb60d4a8d6c0f3235944ae21f843b1e5244aa07dc13101f303ec07c86c4a37311d48dbc68521d500360068005095602ac216877190161dc28dac4ed01ce04328d9c645094546c624e864ea35f04241b687e50ef546b60a88110a3570aec87551a98efe046a8d3c02b019e1d228d1c0cb005600f407387530eea468a8d2c64d0949468e0c4810aa3431ffc20e519f81d205d4085519d89da100c20b519b80ce150a8ccc0610a85465e08d800b041146560ab81d4a327117c22051918c8a12928c7c1590a85463637a8628a3170384175806703a9462606e901ea30f11343ab518580d60baa8c1c2ff06b1460633f82110c0545fe114802f007a04e47c3517d8282039c27f811ea2f703f403d83a702e545e61858305071145de34c8b0ea2eb03f4362517381e604428b8c0f1022145be074817d021545b628a843aa2d701ec04e51698efe22228b3c6131e9145963b0876aa24b449404951638e561ccc5895161821244b408e515f862e04243bc87650f46024c00381ee80bf016402f806704a6097c0ff83050051457639c8b28a2b72b7456b873315c1456603880aca2af075c0f74f7180723dc28aac4e70d89454e26c84d516e5454617c8f04a29f031c0628e06a29b01d4055514b81a603246574e9188aa113c748482590aa20928a4c1530675451e3aa88550c1d451626c84d516e9450e8a18a490da22e028a1c6c90d9628e27a4c45b1e9145060eb81eaa27f0f0448b513da27a0eec1de8912a27b26541e38926a2770f2c4895139807200cc25151378e5e2c82884c70f221144d60aa811685eb095c1d941e785ea079c18f5133a2062c82891c307224544c628d810709aa13d2897c0dd014544b63ba8780a25719f432751298cde1c9286ac107063922ce25f8ef31166205c4064f7d8a3613547be86d1020e4352893c22b1f0d443e1e690558d9a4152886c30707e2443488751258eca1de2891c3ed04ba0eda890c46d0929447e08384f8a23b3f8c295511b8cde281a88cc8490f19445e82583aea22b0f4c783511384220d82888c37921ed443e1f88728a21b191c1db510b87a23c1a884c3070d89424628c9090a20f0794882c4130bdd440e3978b0ea203018408850ff811e12524bcc10712f143f631f839ca1f71ad439250f9877e222a87bc2ff066d0fee34183faa1eb1b5443f50f386120852878c3790df543be129828ea1db094c16150eb84a6193a874c5470b2d439e20f84a2a1cb135c2a550e383fa0cea870c301209612d286fc46f0ce2) (ReplayFast.packedGroup 6 0x10c623285f10c2610c427e8540908b0cfc08c815b1cde41141a28217042639dc2f882b9085e330c2558e7c8917111c947405f9a4a04d401e802d0096017c73f84650bd239e4201821d1cde211424580550ff2106c2788e810bba14ec3738f408917006400a848a908b119401e804b01ca006400a84fd023e1e147c3848b818201b421ac15906d338041b2c0d31cf90876232803d009603940ad9253250e030427e904280bf0da4947404f826a00f4025801d08c639f473c91a7233a3162025c05324f235e402f8e6f045e3a0c025845f08ca118c73d8e7f1cf2080c692843506ca0da2025cbd501e6012a026cc59091639f2025c05f1cde088c727821d00462f540258217042a0c2c3628295067e017c73782231c9e49e46bc804f009a03945ea80ff1e7e36fc15c8cc3246620fe776811a86d313b4201917d241e106a025c05f1cde08a471d822f1d0617a473c8d250446393c93c8d79009e17c42fe8e7b009639fc21a84ff06d22112025c05f1cde08a471d822f1d0617a473c82231c9e17f473d84030c2617c469292791af201340258bd5107e150429d81590b8a38047e486c501fe3cd27e4c05f1cde49e46bc804d009603f479acdbf02ea48fc1b281ca907f49e46bc8053009e039427e843110161e2408e477782b200ca102c5570b2d04362fd82150cf218a202fcf3524f235e410e805f1cf608141898305021a1ddc692833b0bd239e421a8e7f02b6207e37a838a8eef08141828bd501ea1b1221ac4ff00a6013c8da84ed0ee61de43be88051002211c8ea8528821b3cd402f80230219081602f8f35043a008c0128bd5040a3a0c11582251c76393c0ff85eb042e084c7a2908f04a60e24147864f00d2126c211420580be39ec79a92791af2014c10e802317aa10d473f84ff0eee085c727821f1c7617a473c840301e63494276841b0ffa20143bf8431040a45f23bbcf35211e0e1221ac15b0dea0e22086c21d1d06089472780b7842e3d14300405f843a3cd401184351d0608947278213045638ec7e48bd501e6017c0ff85eb04a6116c937828f0132494a02fcd2500be087479a8023086a3a0c1128e4f042608ac71d8fc90dce014c026802517aa0c4c19184e101fe36fc0868e7f08ba14f4929843b0b8a12a405b8e7d19861a4c8a6881f099d043614a92791af2014c027804d021a116c73c8e7d09da46d43b9877d0ed2211c29785d51c0206bc9198cc2821b49e46bc804f009a0874072802524a610ec25480b7198645343b68777236a04340848e7909d649cc0be8e81093e316221ac05f0dce3cd410e802317aa117c37a911d01e639fc7278d25043e38ec2f48e7909da184c73f8053009e013400e8019002a008c0128bd5087a10fc25484fd208e14ac36284b9107e03f4661876908693f2602f8f35043a008c034815b02a6055c73f8d251c023f2488e85d71c9e3f7493e511d8bfa085a7eec0250dce007400c801500462f542f486131cf210fc7ee904722ea36fa7e4c05f07023cd410e802317aa3a0c11582251c76393c0ff85eb042e084c129919f24dd017e79a821d040634947e8805f1c0110d68a68dbe84072f54079405fa23a39fc79a821d003a006400a8023004a2f541019047086a3f247278217042617f474186c5045645e41828e3b03fe17ac02f8423233f0a3c24d85fe9f93447473f820309fa014c027804d044a087c7418e3b0bd239e427685d71f92073221ac21d08be10d47418217044a393a101cf3524f235e4027804d043a467c0e687950f2e1dfc3ba820300d2116c1c48e79062646d2101c025087612a493c8d79009e013410e80e5004648e46618e7d0baa046c0e687950ed202bc14a8203225b084c727511d9e6a0874824c15b07153cd600e8019002a008c0128bd506163cd471d821f0456393c741912d0bfa412488e512d9e6a38ec1158e830616007400c801500462f548969049250d44b673d912d1cfd47560298403085a105c25f8e7ca25b039493c8d79067e013c27f811f0f021ffc3b08f351c7608ac741830b23aa44b473c8403251a014c276841aa25b01340128bd508c6108c24480f30d8a349407f8dbf225a13ac740849f18b24a460be9266a3ab3cd45ea91d4a51f17a473c528da402349288ec45f087d3cd61858bd5223a3cd4362528b8dd614aa79ace83067e49e46bc804f01ca03d427080ff1a4a36fc08d878510123cd473f85eb02b6014c026802508c214f421185c5091239f434984d09e6b013c93c8d7901ca046c3c08775003a3cd418991b5021239e40ba81811c024a247404f35809e49e46bc80e502361dfc3ca87810ec2013410e801d004607fc13385eb225a13ac7408f351c0205d40e4919f8baa39f279ad2891e6a467a944c17d233f4a2462c512d809e49e46bc80e502361e043ba801d225a467c8b781811c023164740928981ba4a1624f809ca23b4a1488e528782b61bd4943528597aa03cc692833f06260c8c1bc837709c217a473c92851cfe4a1e2328540a50b49e46bc804f01ca46d48d48772a23b2f540798d2506160cfc93c8d7901ca17a43628e7909c203fc6df911d02b6055c73f8e0109da05d4896511da4f235e4029804f043a0394012838d0c261bd43108e7f087e13b473d84ff2239485690a81c6a507105c62c84892503037404e527f82ea380293ec21f1c7549969328cc2a4f7))) (q (q (ReplayFast.packedGroup 6 0x3e46bc80f71b7e05d493040f980820134741844d1a4a00b402f804b013e380406987490efe461c3b680e50046046c19f80f902ea36fc0da81b7198639dc25580af052a084c65d40f98082012c0268e83089a017c692802d013e3e24700409f80be01347418d25005a012c73e809f01f239ea0e4c1a71b7d03e60d381af1b7e330c06480750956461c3b680aa813f49e46bc803d009a3a0c73e845702b2146402f8d25005a012c0728019002a2f5422e803300da316406080d9234e3e1c3a98cc30efe1e2c3bc87610ffa01c40be916f0212024c935811d02d21b4426a8fa080bf349409a821c809f12ac0dc8cc2809b349400c805f009a04f40a08e010eee39fa026c05f086a07ac0268e3b1a4a00b40258019002a013c07c8e7f08ca1ddc700809f00da150406080d709fa330c73e81c9111235e407b850f1b7e39ec03a8449217a491a0e4c77f0f2a07242e28544813f119421a802d00960394011814f02b635e4737831702121dcc3bc877b0ed21dfc3d187e5013e48f473d8e77082e107419f881f04263e1c14a82b9198602bc2138888883b0394737804b235d105e8ab8e4e81f3017c0f58d2501ca009420b810b0ef22004297848901f239e4228841c8a5f34940f5843500be009420b9213009603940608f3481f30394012841702161df442384350096006424f8e811cfa254c22a80c90b8e03040698cc30a523dc470084fd029635e427f92351cf5013e02f81eb009a38ec6928025009e03e473f841789da13ac73c8e8108c6493a07cc6e700960394422404f8dce07ac0268e3b1a4a012c072810b0ef61f940278e7f0dea3a42027c1eb01ca3494085877d108e1b9c02784170a5d013e21a81eb1a4a012c0728f35009e39e402681eb003203047b8891902ae175c700404f9a4a01340f580e502161df442386e700be00645ea8fd7123203e46bc85d7009e38040ab80329233349471d8e6f067a0c5c48c4e919cde13c618b837480bf34945ea805f026a3a4202fcc591dda017a1b4c1af1985017e69281eb18b20da42788489086a03940258fd5088a009402f927089e3039408587790eca2f542784f3592a639f21b4c43503d63494016804b004a2f541b48e7f028213b473c84630846122473e80cf08aa1d4c3b084f1812601cc3fe4435807a10d46bc436983d6013471d8d25009603940128bd508ca0da474084f11cf2108c2448f350dce03e437a8d791cde04d418b81090ef21dec3b287a30fca07bc1b88007103e024a79ac48903d6013471d8d25009603945ea80f91af204d479a815902b6380473780cb22bd3cd66928bd508ca03e46bc8135091207ac0268e3b003a006400a802324a6150406090470d8a03f48bc8dbf1cde01cc892924286d32f541b48e9181f235e21b4c04b01ca04d41b486e7108b1bd4737831702121dec3f2837486d304d4232802d01ca211470080cb06d2042418983171cde056c92c4369807a119402587730ef21dfc7c38e9106d239ec2248e7c9d2317742a248458bc605642a241eb9a4a2f540f588451d2231640be87fc9d23007400c80dd013a1ddc73f84ed09d639e424f8e808eef11943bb443189da49cc24f8e7883d734940f5884481ff36fc07f80fd17aa1b120f5cd250862013471d8bd503d61ff66df87f981fe45d220bc4551cf907ae2458d79026a012c00e801902fa060462c8e8100660374788809d251205640ab8267091239f473c8e7f1cde3a4418b91b50ef21e8c40081eb001e105a245c01901ee36fc0ba817d1c0231640a5803288630194222845f08ca118c73d8e7d1cfe39e40a0804f1af203dc245927f1b7d013e2328e7f0282117c73d844501ca10c4027448b805a012c00e80f71b7e05f462c81a9013a330c24480c920ed10d60118025008200fc21a8e7b1c9e04b422f85fd087d10d6020803f1cf64474727438981a605d409e80e509da175479c404d809a087693c8d78809b17a473c804d00bf113c73e404d80be39ec6928135007a00b4025804d086a018406087490efe027c00e8019002a008c5ea86f5043a4a1c19f904706460e2221ac135007a00b402580151e320da43c284351f0d0da60ad809f88be046407280250a1610fc2fe90450235013602f8e7b0bd239e422f8d25004639fc276809f03fe0da4737848b09da117c09a803d005a012c072801d004a2f54026841d0ffa1ffc3fc877f10821d4c3be91b51e6a09fc04e912b09fa047c1b3852a9e6b3bb462c404d803a122404e804c891713b409a803d005a012c072801901821d2402a8f870efe211c3fc8779083a46d479a8e011cfa046c2ea83670a5d0da622f8135007a00b402580e500320da402a8fd50ff21074244848b1e6a21167008175108a03f46df4f3580c200cc026484597aa05d46df80ff0d89122e09a804b003a005478c809d02ae31648d18e00813f349402f8e7b0bd239e42768135007a00b4025801d002a0c4c18281fd236a0cdc3bc88011f0e107406084891e32027c0ab8c59019638021b4c01501823c640ab836880bf3494245805f1cfe21149474eed819e39f2422c13501ca100c276841b0ffa10c63bf924480bf122c02f8d2508ca17a473c8431103f0cfc08c8019002a008c060806d02b6056473790451c020d1410980c524c910c6201833f026a00f408c802d0096008c3a48805108a10c410b881f2089) (ReplayFast.packedGroup 6 0x39bc00a84fd000201ac033809f1cfe15043738119009603945ea80b7046e08f48228e3b01e6349418b80f986e203de8d487dc816f005405784fd000201ac033809f1cfe1be42a040af802a13f4000806b00ce027c73f8063004a2f5411a824301e6393c7418d250ff236fc0578e7b0c0a17cc05b81d51c0205d449e40b79b7e349474185e11c0239f435381750d2625c2057c43b249a10fa04fc0ff002a13fc73d8025000201ac27e843b1cfa115491c8cc3095202dc01e8119009603948a6876d0f061d5c08d802f1c7608ec1189044809f019c03181d4802b39f400a8135009d005600a804e812709fc327400f801e07b200ac02d007a000402580930f4600547c384571d0608dc11e82431c9e38ec73781d7062e07ba00ac0c9198600540d78e00802b005407f40938f0a222200ac0151cf901560eb8208802b00f409b80e524221e1402a87810ec20004035804b004a034c7ef85cf1d02017c73c924f18b20054211405f8062113c7c3405582ea013e1018d24809b1174036400380ea491a000c2031cfa0154027814b013e39fc692800109da39e40018041007639ec661845b01b2494a001c01d1a4a015407b8dbf009e027c73f800109da39e42758e81251203e40268e8308b2017c016804b004a1d4c3b0800300ca03749398c59002b122493340039a4a007402a80f71b7e013c04f8e7f000213b473c84eb1d02017c0268e8308b2012c07c802d0e921da40a58019002a01b4942845b18b239ec0399247015d000602780f900aa03dc6df804d1d06027c73f845900be3494016804b003a0004245817d0302019462c8e81250206a49428489198639e401d836480030154027814b01f20134741809f1cfe116402f8d250096039400e8019002a3f5408580410076000400187791cf6330c3b2880101b201b422d8e7924d64a0a027c0f900aa03dc6df804d1d06027c73f805f1a4a380473e804f071239e2027c0f71b7e05d422c804b01ca013c7ea8041007639ec66185152469013e2ea802d0096024c22d8e7b009e1a4c798409389d63a042ea80f71b7e05d422c802d0096009493984310912316403980930ec61d9c8c388271cf61334254916c81f301540dc8cc3018a06ac70040af8352330a02ac04d1d06027c73f845900be349402580e51af200f405780551cf213b47ea80b7839239f202ac0af1af20134741809f1cfe116402f8d25016e01547008459007a00b40258e7d01a617540e740b7807a00b402580e5004a13f427f8e7b08b610ec07c84a90eae3f5473e88210a3649cc24484cc80ab02bc0268e83013e39fc22c805f1a4a039400e801900aa39ec22d81ad18b2037494280331d02055c2758e6f0de202da0d6c0551cf6116c0578d79007a0134741809f1cfe116402f8d25005a012c0728025035a39bc0ab9253018203643a98fd519861d840f541ad88b200b402580e517a62f4437880b709de13a473e803d019e469c3aa877f10aa047c306860f06820d1c1a4865f24a102de0858fdb0a5501560578d79007a0134741809f1cfe116402f8d250096039400e82b900aa45f43c0877f0eea042c2758e81250a31648d38e7c80ab34940268e8300be027c73f8d79007a1164016804b00460cfc1b480b7198639f425580c90866202c02a40b79af202dc727834f035a39da05bc33f009a109401180b686d317c42f9927485731164016804b01ca009403280c101ba03648c38fd518b2330c3b181eba4e601c42448092815f35e401e804d1d06027c73f845900be3494016804b01ca008c0578e7b09fe0ae470083691cf207ac06080dd01b2461c3a48c59198639f43b688050efe12ac8ac8433023e0a542f9833f22590da604f8e7f09fe0134741845900be3494276840308361ffc420928a83d739f40268e83013e39fc02f8d25007a1164025801d03d613ac740928518b245a48d342b99d0639fc22c801d0312063415c8c591d02119c0329284815f35e400e80af00ca116c73e8e7924ee0da40e4c0d3039238021b4c09f1cfe3494276803d009a3a0c22c805f005a012c1b2d1a10ea507ae01e802d03d60d9470041eb81a607aa1b2c03d005a07248b48748839303241b440af9af200f40268e83013e39fc22c805f1a4a02bc27e82b90392380215cc02d009600940c4818d18b23a0473e8365086207ae2ea8758839302bc27e8d79007a0134741809f1cfe116402f8d25005a012c072801d0032005408e87850f123e1c42380c100da055c73786f10a5613b42758e791d024a240e440af9af202bc012803d009a3a0c04f8e7f08b2017c692802d00961e147c380f9a47239f40648cc2815f009421d84a91af200f40268e83013e39fc22c805f1a4a00b402580e50046046c19f92391cfa330c06487490ed245340578dbf052a084c727834f036e39da04fc05f009a3a0c692802d009603940118025013e380407c8e7b08ba39f4069845703d6122c6bc803d0e921da43bf811d023613f419f843b087e12a433e860304260a5405780bd198507ae0268e831cfa115c04f8e0101a603e473d845d0a32017c692802d00960094285843b095207ac6bc80f71b7e12e4661803b217a45320f5c0d3005a012c0728bd317a200f43a48f871faa1dfc3bc81090da2047408d84d50dca1404178908281f339f4025804d1d06017c692802d013e380406991870f32)) (q (ReplayFast.packedGroup 6 0x48962f3866908de21b2096c12d09c204028c0c611230143d62f390f49dd71a8c77585ec820707f42f7810321c5487e30284bca42f49240504f0585f21b34782521384ae0f7283bd077073548461a086c4a4171b3438084d5221d47a631e86b907293c1626a8f04a3bf04641008360a3b30edc1d9830107b947562b790e4a3a305f462351c182e22f4a8dfc30112dd46d6235886ca35f19c44364f058dca3c128d4c1672169468e02380490c0d1eae326828c841308243d58784a2a31b648a850b589ae42d28cfc1d904294676016803109f1443e2f3910ea33303cc08a49538612254a8c6c25f04b600a210ec4c10439461e42f8766a3071d1c3c2517d906221c28bcc5e70cd221b28bacf9d073145be26e86c490cf19a4433456d8ada44828b6c027083e32ea8b4c30b0051457e42587e922b3153c31f8398a2af13548664e798d9239e28a7c68508fe193a8a5c07b02e53eae0b38faaa283212477b920aa27f007408841038826040c27c513b8ff205ca88ccfab223206823fbc7f70f0d44de75192011a8112e625c8faaa25b21242a751258fd644762a7863b10fd445e26b8167217e3eaa887c6e110fd1ee615187b90bed39e62f386d51cf107ce18181f2a1df19ec30150cf8a3e13d285fc707109a214c43f8f990c7a0e72211c46108453eae2b68faaa16b11bc2a7504b8ada11b482541f384aa07ca843c5ef210e17b284fc409210d427636b90cea13342ac863908788c6108a841c475094941de35c886ca0d7023c32d8272a0c3019c03082e4a0973d547d550459a4e37040be8c5aa087350463981891c3940de32d886ca04f08fc1725007832a065c70e4fdf880e121a7eec3471bed3f6e12b8301079e0ed27ebc3cf21393f5623785509f93018c030838a8937126c3274fab89ae3e82634cdcf18d205dc7084c6b9ba238540bb8c6a9f4311b42a74f89a4920272148d23100f60a4279ec0df01453cd66e681811a653c267848f35031a3cf27bec6130c05330e2f58cc30bd9042e1f6810a9e873d0c70041f1997607c42114f7587e6257a7b6cda1030630ea7a1cc5902ee36fa7a0c6130bd93cf679a81811b413ce681b9027031a06446074f3599e605ec6814f099c1634bc0ba8dc89ddb012421b80289dcb08d410a4edd9eaa153a766c0651f292d162c3857116893a46147925d21d93a0e19b92231e5d103e20784e692f325e4523414d97a605b40b5830707a60f4438790232212049c01384e71ef6083c0a64e7f89ae19542b8808f098221121acd1e90c5217aa093ccbb007207c436287f91eda102432784e7024e0d648f8810d0bd9049e0f8923703fe0e342f68127021a0d8273ec541029e056c1af41f1997601ac23181f09cf7408c0144e6f9eea08520f8c1ff0bd905361839023221239bc26f803723e200a41ac836103e205341c64e798e0a135c43e4e6f8bda17bc2318edd20d649a2727c067046a044419c4e3b81b60bb26bcc6e50bce10ac26d8871069e20f42834cc383ee3b9265dc5ef23d207fa5eac85f0bf12f4e18383ef076d2dbe16d8f3292e30c044b7816d2076082c82382b892df09741f983b68c8311b4320886d1f32213c76d496d8e9a15324b5c07b0141258e12a909892bf097425a495384b6082c0f141f383e6078a4a6c25723a124668038fec91473b448c0888988be10ea2b9c46d0ae64182443c7030cde093c1f2886d0fda213c1ce86bb0a9d21ee050807d23b10eee17983bb2381136e2f3925081db136c07648738e1e445a07cc13901f121662be8f7c90ab1c3c825484588da3c22420c70f24a920fe09b923c904f01d4912400d819200323edc6e30fb5207e2bb90b4900b135c7d041cb805a072a28ac2f90a29200633d91ea823f04ec08f40038192000a3fec0cd244d043611b810c8ff704ec92247d3827646d23e0c24323191e8e39a91368f370eec89f43c9879244ea3bec6691d99105e22f84168ef70f4438d404b88f6012a3bcc23722391dde10f91408ee70de48c147678cd2477a3b2c589221d1d7e064914e8eb303548a547558db6228a3a9c13511111bc636d88868cfb1c1c43d461f881221ca306c23f10b10b4e06382d3242e1f02302c079129917f611891be8107036c04145f381ae487a22dc45b210d15ee0ec8f428a5f116c79e452b8d0a02f4163451584960f8c1ca4341860a0d02287c2db21dd108630f842089df059c2a644eb87aa3c1a274d26f0c0112e67ce839a89173bd4392445988ca151221ac23f1f5510ce11c81fe8863054c8b9411f89fe03ac08f4427807a04ec3ab441d80d60194172867905d9106e25580c90ec61d7c3fd8769085a002405644178bfa10f21c4c68509790dc606f80ae8517191c14543698f8a1e6a1b2c01512d6257c2bd896c86a7021c042864e869305548b94341860600a2162c6771e450af617c83530fa60e5215cc70f213d0a9631f8639103a217c25786930be909fe34183ff0e510876235848e840741e417890be83df4534075883e83d701948cc41d7858a191c15e41cf8cca0a920e4c613230106b60fa81e283531014362830d0051042e183906281ff0544088917101ea158205bc3bd072d02be03d8f10802b00542b2856b0ad2258a04fc96b16de16245cb404b812e09640444015802a25bc2b78960802b15dc2b88b78800308745ea8001026a03cc6924001815e) (q (ReplayFast.packedGroup 6 0x135c7cd8b0d1cf220dc0588a590db216fc2e08af5244e2b5a0a6cb13029a1cac58a414d96261cdc94d412784d209b443640b181622a1c1f780b1150e23a447281e9127615c426b929d067e1b243739245134e049c29d8af50a3e1b5c0a68a25020e0f1c27a88291066212441187d11f5a079c56b85c1162a220c2a48f8502ca058423887430f021cc408d8b0f026604e480281171f1e34da0a6c0b10ab22a1a093ce6f0da624ec94e88e711d602c454387b3144a041c922830703d215c426b85470e121b24373885510e60edc093903b029a08048f8820f254e17b42f78b0d0c12104c2fb882b09f139be94e88e711d602c454381e90a8e1b9c58a8899060e21540a688728f670f4487046bd90fe1d3431d854e82070d4c0b940b1816207a426b8705127628940b381070ae20ef4947854a816302c494e81e912762bd40b3857102060f7c1fe8b1520f62142081c0b115ea1b5c28f81e90dce14ec94e86c9020513de2b890e4820724ec2b8816715ea135c2a3833f02062c54441884f109a1ec4401883909ea13cc7c285010826111c20185ef215607944d383c104963b84915920f0831040e17f838f0e123e9c8e384f7161e269c08183fb13ce0b9c1668dc682071fe4273802102e502c6364929d03d2040c17f84d71276059c2b884f7134e0f0412580b107be49dc1cc40b1a55624ec17f84f7134e0f0438491c509be059c47385470f7e3dec10086bd065a17b484386090c2202c458689e70eaa0f948af885a8d7b1c24218893b05fe13dc4d383c1238a23ac473871b067616540fb80b1208e39bc4f3867307ca0d4c6e9410385fe24ec58a83fd020513de38483d52485040e2b8816709ae1c147d385bb161e2b5c85a866308de213c426885310063e641f889a707aa040a1f8c3c10496195483b41e98f6607a41f88813253a2c041bb8a2505e624ec1de81070e0e1c2436486e7233216c457a853b09aa147c36b8bbb0d7a1d743e88829063e441c27b43778b0a0f542c883768f671ecc1f8cb0103d2204c54388eb11ce0fc48ee9108905720ac42d47b3871e4a743d98f3187ae3c1a3d9c1e90f66204e3988b148f67269c49d83c104962c040f48655238e138c7988ac5210e161c04781e504ea1ecc4098f690b6a2b5a798cb011fde4a72446d0470a2d1df61f792448ab3442c94e44dd88f216442b04415877a0f044c4439386c61bca1b5c8a50e490b2e36b8fb483d34aa41dc929d0d922394587893b16020e4c54383d307a213744d38a2515ea041c26a851f0dae226458a92a71fde1c5c5628563011e196c27a882f106620c440887b110be1e4c44681a102ba448c4f382471dc241ac0f281e9059617b42f786090c22104c3798b0d092e0dac2f3877d1e6217d21c9d29d161e24ec47588e707721c241c79255162a4ac42b18393144a0f5c083841513ce49a42ac9168882b0bcc36483e511161fac40187cb063a0c7c37781e5220a13ea1c9cb0f253a495458a92a72562164456285630da624ec1dc86c90dce4a041ea8af50a76269c26a851f04963f649598105072610527ecc8a9114e1ec44018baf9dc2441c2794415958a24ec4d3808f0496158c47488e5175e279c1f283990fda1fac3f787b110061e44770906b09e6067c11384151fb12ebe33c928b0aae30d21c9c39313ce0f943924393958a269c32d893b011e092c383867907f24a2c63c8baf072621ac2db846b15ad4ace56284d509ea20bc3d8885f1dc207942f686090c222c342db85e70efa2b5a958c7172539137626e91089f6b1b2426a851f0eba3ed2957c84d0a913e4e27a8f930a914ab632682c2a5571cc458752a58e064a92954cf0725394a9e337866713ce460458652a58bce199c43552a3814a0b1a950c70717ce42fc43f85510fd643f294ed29d16254a7e7aa90b4a53b4a7c94e43f187e22a1a94fc72b07fa2c528d7c46f235d4a7639b872b162a4a6e7d38b0e9e03135c08386c905e6059c1de928f0a9e18fc31d8f0107354a66323828ea52f107c20848678bce219a94ac10b23da0852949c24f073507ee0fd8338a51f0bcc364884d10a61d3440187cb1f3213d418e839b0dd218f4438528d806e01b28b4c70d0cf243ac241848521331b1482dc30922d10dde17f909920b6438c012837702214a2e79e86a4a5130c9c362528382ea34fa940c70d09ba471293fc2650c9d49f633984e883f707ec0fb821489d3184427485eaa4f3182434f52779f3a152a748c25305b63a422fcc2070bf144e642590d69cf70fbc1838479238205c42c8826304c2158427184e5227239ea927c7070fd2493a8c6d18d0ac149d60b3857110a1487e90f90829e3b1c3433c8f1ca4e73bd47d152719f3a1542058c67904160ddc17f902308424714790904705be02c27c0c6791f0149ae03880c3012949a633c90eaa4cf179c2378866a4cb1074353518580ca4612930c1671e2d49661fe8728a4ab0ff47d352518fd247a2909d213076d493e8f4887c8d471844351518d89c613948c6864ea19b104c866524d88ea128a923c1e5215d49161e9894ca44f147c9135243a1c610c482d523f86a644ea91ec195184d48e620990aaa46f3f248ca45038232140a1fac3f520c5473e36c91cea46b15947d652318cf6180201ccf2d0a7500de01c80370bdd433e26a90cea44f10ac280509d89aa42720ecc1d90519) (ReplayFast.packedGroup 6 0x13545c350a980ca42a2913c24b0971483e7cc839aa2c3131c56a4ff785f23fda51ec0e722c126f651e89bca3f70b6c2004a3d89d628f28e7c255042543f63f4884b21f946de33c91faa36b19dc25e447d8cee11f2264c4c9095d02de0b380b6a1fb43f42a851078cae46d282cd1071dc12f6e383824b0caa21b20b2c16702c922b6456819b03263102456ce25031e31ea2d2c709236d09b6136872b20b22c243998b1307c61b6488b91cf1f3244744568afd0b4a2f6a8e7c26d0e56416488b89430e622c8473c867d135e27bc85bc679244d059638386c909ae059282cc72b04da1ccc2d18b129f1741643924635a4e64542136c26d1e0d168634290ec84db09b48b1872b04da0ee41f18f8b0b4242dc7c5872b04da1b642d08b0907c6250c0b38635223b3e6445687ef0e9a136439286370aa13e2e395826d07720f8c36c85a31f1642de85b91179612059c4a14f8b8e563e2a778c08f0cb63bc27c5cf99115a2f6e8a88ade891b19e4160436b8b1e2b9a136c73304da0dac57387310e1209b41dc83e30e3a1b6437382f90e0e0e3c19f8f8b06260d9c1c29117126a2b945758167072e3e64456915115a2401416d8279050e10044f082c518ce2f6c752866f049e2afc2468640a22f0c4c9214f8b9f1613ac50f4f8b87722b944d085150fde420438b89350e9a2afc2b181671f153e860b385751f410dae399826d0b462b9a136c26d07721b2439583e30db20be48b1836b1612135c92788a522a22b7c4a192750c6b169457e436b84da168c8b1426d86d609b436483e30db20be4399873101622c14840893f222e2b221b5c36b0e661684058436b8c6a09b436483b907c61b6417c873115b62c1426b836a8ea3493c45246358b46473a136c3b90c6a0f54136920f0d921b648e782f91efe420480287170592158c3a88939122624c426b824b08da196c952861112791d461f182f90ea2269488b899c8ea30be438385150ea21fac3f78ac30e9a135c0b3911ca41f1c5c2c791ce84db18d41ea83b9239e1b2436c87172102163c945920f0a2a1fb43f7874d24ee19b41368ac310561d442f382c90d462c0a93bcabd1f562b5231ad1cf0dce0cfc1c2870907720f8c38e82f9071e490c31a8677200a0b6c13c8401058a193c23f927706ce2f6c94d87eb216e222c48a816713c94a6e36486d905f21c1c3e5887f21ae135c49c52779446245c4e28a1b02ce093c25c46358c6a1b241f186d924ee4a2c86b87c911423bdc7a7928f8c721c92168c22105a14a2e49c826d126549de511826d143918d62cf86c907c61b6417c87070c6a3d3c8f486390e4a229c3e5887f09aa49da31ac6c907c61b6417c87070fd63e643e588ad0c6a49de49b90d71441490e1c783d6a41f2694136899ea39f1ccc0a6436ba49e19b41b551598ae246a231ac4d510fe18d439251518cda1c9286bc6c905f2435a3a8c24b0ea239e25e5c66f1795449632286a08ea31d448354bcb8cda27da0e5c1cb17951f0e3e182cea17f34240c98d3a8293052409840b18162053452c45b1878e0c7612382cd20d505360a685b107ee42fc2d886c9162a1c0c8a88b0109ae1cc4587910b144a0d9c1789125077224ec083831d0f92473c2f38742a2a32c5438190bf0b6202c436486e71276442c512838506ce0bc4083912507720c743e485b30a762bd426a851f17be473a892cf07217f16c40a6916307ee2c522fbc25705c916c636c814d07be1b24543870705f216c41dc893b0bee2c0426b857102ce42fc89291588b633c1c2d845f78b7217da2d8c5f7150e05341ef86c9162624ec2c483c522a23c1426b8af50b622c022fbca87029a02c458a84012412483c1dc893b24862c0426b87310bee2c3a921cfef158a1cc45878679248639e412587ed0f6241ac16486a4a487269c913c2db0d49483e7839209a2c62c528b4cef71e9d05962b890bf224a0592882cef71115435e1b390cf820e0ef418e5089849e0be436c86c909aa21fc3f5867d072a061c0bf8fb48227006408946a38ce61a8a843c6c9219d044e02c8112a0ef196c82550378cc219b45ad4fd9808a010c0df4f8f8d861582780c5eb24de422273cc3c10a2939be10387eb0faa0d426bcc5711e0134de453872484db0f8c17c826c84d3041c3ae826897cf018c5eac0b320cd23a644d889510fe212486b48e78cd235e2472cbd510751bb636c86ec8e331fc41ce46ed840e406c37683508ab319f47e1901a82cb059c904839c829b02c43738a59029a1c240b285591276442c512838506ce041c2d9853b15ea147c8cc8d368ab305940a680b114b21b2458084d7221628941b382f1127615c408385590f920c741dc87188ab31c1442490d7239d09a63e4831c82cb2a1c0588a5902ca2c541f182f90e0e053436c86c90dce156429d8af509aa147c5f3887f0fd609a449d482b8e0e092c23590368bef17dc3a1d009161909a683d80b114b20f8c17c87070db21b248f485150eba269c3e482688bef41ec0588a5905f21c1c36c86c90bce430c3ae87eb0f9217da2acc5590b662c022fbc515134e09a627582688ab30534543816509ae02c452c8b1507c60be436c86c90dce156429d8af50a3e4a840b3893a8ab309b42de8ad684db135c3368725114a212c9278fad0772158c38d4269944a0d9c86a4165950e05940f4c5b9160105960588a5905f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea691a810709ae481a3a5c2f10da221f236cc01f004605ca2fac21f1f6516be3c187a9232d167e03880a88ab71b143fc855b02e513ee14191f0899f0a1c1b841f7899e07dc7da44cf95e21b244a281f71652491c548870f0db21b9c19f83b907a20e1476b8a2f05e2041c86a87c9099e2c2c38284d70eba46645dc44cf87722bc49238a9103ee2ca41e88a2f0d92251476b82f121aa1f3c41887cd1022041c1e989b1099e2b3c2c3908715fe16bc5708ef30b3e2c52267c1f71fde2ca215ac0a112d6098c1da42918e0a3ff426c906e83ef07dc4a2424d92de3e7c7c041f783ee13ea124c25d214507de36392471522499c3a58acf0cae162c0fb8b1d049226c41e68715113a20443d8808f0c2217ac2f6841303ca3bf20fbc74b24ce491c54881f7136209261e78fdb04ae07f414841f78e962b3c2c58657251617149238a9124ce1b1c48088fd11fe23ec36c83cd0e2a227440887b110be0ad457086770f6e27c412e808f0d121c3c7c08469092a124c209844f0bde17ac0f281f70c1209bc770847d01aa18e4126824901ca133c2fa882108061d1215ac74b159e162c1e6808f25162bc436386570e2a2274408846b092a104c44a884910be3eb458585eb0c121d9c15a50d789b23e8a3a5d2a90d8e491c548874b25153bae1628ae08f6f091c80d86091dd51d2e4d883cd0cb21c4495586470cba19dc33c867315c227c458e8247040e435c3db86a70c12406c42d874b0eca2bc23dbc08b048e0b241b8827323b21eb41ef87b70545435e8c892b10b1a1c5458590d711294aae4d883cd0cb21c3c34f86a525560b7c7c0847908ea3b3c5858ae125621c5444a88491f5a2bc2955c24113620f3432c89f105ca037c958871525562272958c5630aee129423c8b0aa557182442f901b0c222c72954d267248e2a44952cfd7036e3f6a94ec06903a9499e9459267145e3b5c36386d921120bc457883cb0e02435426b87c90f961d7444d862d20f14a2e39c8b14a4cf15dc8445247829a09b4578514f82ce15ac8fa51218aea448286bc70524cd3e063878f80a1731c248e2500788a6106278dc189200d39be386914e911f1c3478d441b8892106a413c0c7104d0036224800c8f831b748a846bd8e1243aa101c4650f8106a6367820282cb01240d4414d82ca1af40a645a78826478a27dc73716450c6e3e5882d0636491c379414d829a05962dc816485530be47378ff6829b1b2413686d921724a7491385a7029a149c2be8b2905523b5c517810721ae1f3c3e88831111e13ec379927d88262ebe30485ea855313ac13682a9029a2b3c4d8824b0afa149c0b286c90db20be4383927d25162eba950c867101949f62f3927d16392ebe43f88710f5e20c45d7528b89aa16cc57f45a784da05942d38b28a44f0ef41e08a2f165243d627589b0a17305941368b291d5e02c42d3c58f0e2d0ad62cf8afe82cb42e40b2873901620aa438882b50d9209b417c8707161624e456183c50b4e195c38a8af31136135478290f507be3e6c58150b982ca0be436c826d0d920aa49458945159e0f1485c4165a44e059458452278552489c7fc529b8e7a2c12913c5ad244d059636486d905f21c1c26b8165253615c40b392a121c94a6e913894305521c5c2d6859482cb0ee426b92270d921b6417c870725364a946bc81651f560f041ef884d1f3643d4953ca27163613ac4d452a59e0e250a94dc2a90db21c1c94d8d79078226741548acd09d6286a94dc2a9126142e626b870702ce3eac85c84b8a44f4a6c154826d0db20be45858b29159e4a9c51784eb128a059c91389b0a53709b41dc8fb59e0e2ca276bc367145d3abe39e8b2291d3135c2b788e90e2a18b4318887f109a3b5a154ceaf05520d9c18986d90dce0be4383833f070a4a6c952814d0a4e16fc29d8bdf0b7224e457981070afa3ed294dc6e705520c4c19f83851d5e0d9c36c87070a8e35e4952814d0a4e15942df853b17be4a6c2e0884d1f5a24ca952c5ad1d5f1af495282a906ce0c4c13686e7067e0e14954814d0a4e2c2c59489450b2216cc2be853b1d5d4aa6952826d21114a9e3838d7912894a9638382a90db235e494ec26d12890aa615492a5253a16e451152a585521b6417c929d122e05941f0827f13894a76154826d145d0aa61548739016216b435e528b8e7216b405851a9909a214c43f8f990c7a0e6a35ec739016209b44a286bd2113168c58546bd84da1cdc59187390162162436c82f902ca0f844f885ab0cf22b8435291a905b61d344d8889f0ec90aa635e928b029a1cf436486d905f21c1c19f90891642250c2df857d15fa0aa426a887f109a49cc2dc8b08a113053439e87071fde1c5c783856307724a7458289390b7e2bcc13f89e507c242242f3900916054a7636486d905f21c1c26b85bf04fe4a940b283df07c23e6c4f189e9253a49ca952c2f90e0e24dc48a8ff70fd61fbc43f874d0c762202950c84d10a621fc7cc863d10694a76887884c8d7b4a2c13686bd16523fbc58546bd829a159426b86c904da1b6417c8707165225142758f0702ce26c41dc824b106a1fac35e87eea51716b4840826d165149de7fb89c48bff15c42c38ac289d315942be893888432c242b88942855319d438585e71636184427492310c0617b42108f290d4617fc15485fca4e7059c8724505808200f4282524389ae) (ReplayFast.packedGroup 6 0x2d0e2c0858316854bb62b18716a5d7054406e81d4a5d314a4958852c82130d0c4e5409180e6033404840e981d204222cfc0c30b3d4b9e1448604821304f408452dd8df21bec0aa92d69feb05647fa52db846e085a96cc06900d60e2a969c06900d60e0a776ceed16454ad60a992d894df29bc9238b809f072c8c7c18b1483ef07dc593529595224ad4594526785be1a928b1c0e12329457654883e114c5438606f907780263c4281dc0bd0711085611b821496c7197c3318b629f071cec5944eed93e20b344d84eeb8e7a4b4a5dccbb9162125e64bc8b7e949325ec524810717013b1e77585d90bae3b1a775ce370ba638ca5b9c6470d411fce5948b230e6e2c9a3d4c72b24cd083e1f785bf041640ec7c182350b66083c1c68b730fe64a541dc83a90b521ea25dcc0b116f51ea61c6815302b61c3c5dc8eed161625145178af1162a3abc2b581070f524ac416285951aa52ee60ae8971145625045838aed16221b4408384d70ad64394426885310061e4c96d84f492e31ccc95d4755a2ba4824588420f841600dc1f785bf253e40ec1008307204616cc7c1870f12e243843d98fd7065a21548848b9b17a6411c0ae820f08421d5459289ad16322c1c5938aed13da1cb412386590bce199c58f921320962ee23aacb9b0eaa1cac39b8b0b163a26c457889f11646179c12386590cd6484c8258eea8eab2e6c5778b09135e2c6c59489ef048e179c3338731164241dc56682c515be42d4427885f0ea945768ae8b250e5e2c9a8aed16322b94aee0588ae6a53f098c0b68bd28fe700dc18383ef20463e0c81d812f02b62dcc0b6816b0fe51ea627485bf22863bb45858945145e2c5457092b10f514916236846f15793bae7758acea427179c334929e9ddb16fc5934bb995ba0b145654b7387de3e0c0a9815b006e40ec11a8307204604bc1db9213025a098c3f94365a57600541b2857d16e522366fa8e0b04d6311a439c0b116211fce1078eed1119082e2d4830707de16cc10592450842095c5e9815d025e46ec387901d20ba1fcc37384fd0b2e2ee44398b1312762c0451286cf09ae041c872884d1e5a069c0da88031aa6343c64a84f9018a3f92439c3ef0fe6082c92288730e5e250a439c3ef0b661fcc105924510e61cbc584487387de16cc09791bb0fe6082c922825717a605745dc842110e60ee426b854b10a61e4c3d1872f25ba28b456f86d125c12ee6577872f15cd10862108bb8a5cb13a449a920da41a2b9a274c4e9127615c4580420ba0760fbc09791bb23e24b7c10552e1820e1ea496dc5d70339082e96d83ef060e16cc811903b006e04bc8dd91f10b521c3c884885517a6137c0b684e10052082c10787170b7e4b82971c9e5059a2692970c5950bde126432785bd0d0d4b6e43983ef025e46ec1ee4ce1961e1cb45894873806e0c1c1f7902310e51fce2df8af107de4b6c2df87f3248a2ca23f9c5bf07de3e0c09791bb060e407401b9023207613f419f870f071e47c497092e320ba251442a9109020e2f4c26f84e102da00a4105820f13e24b7c59182e7059a338469383eb0fe61e0c2f68121040604ec69652e38b7e26c2970c3ef025e46ec2df8a2ea5bf18742f652db8b7e4b6a909c96f259208521d8d21307614b6e96d8af0a5bb0fbc7c1812f23760c1c80e8037207608d48118439252a0f7481c8fb900d94b6e1f785bf025e46ec51785a9162a1cec59185b316164b6c2de8ae0a5b71b3c2b4903d128a14643d450af8afa1ea23aad0af0ea94b66197838290bb3fa442e8766a5af1894313806c809319dc024804308ea12f296ac6131511237e33f821108161af2300c6150c01218626c885b10c2212c41e90d70b921402184c3090d89237646e88df00d90136024804ca5a71cd459352d185e602da852c3c121494a8e10092a2a59f48748ca42a38cd60a8a134c70509ae1b4413452cd8cb20f3438a4f0587c63c12908c46f21ae3f4c259511d831231b287ec4d9223a43f41ce88a5251d3f5626c8fd4a14f18442f64f5b8dc23d6a84ac70d090a48427f8c6db0e490aa637182a89113135c84a449782ce429a248c4970c621242301c3c30cb2092c3f7889f0aee059c38a86af0735102e303860308162222151c3e11fee081c7f882a2a59717f4109823506694b261868261076d4b1e924809a880f47b47c0840719754b1619d833704763f428b7c849114215342a586370d661c927adc6691eb53d7e2c5865720f11fc6386916e8eb71aec35983e50fe23d921c3c6690856179c3ad83871ebe20648edd1db0ecd07de0fb8a62a5834b0452e52c39506053452a52c1829a2a2a95fca8f029a29822fac03f0be94af633a869ea577160c1b252b98c8e01f404d86a4a56f09ec8f752b5878a251294fc46f253d41d636b9074a5670f941f38a4a9547166c6394a6d954609b453652b18a4e02c2955c24b1069477e8ef8506a35f093c8d752a9878a2502945d0110ade415a279c4d50a3613ca436c7030cda11ac43687ed115243ec1ca478f90221e3a472c1190402239428352678e5a2c7a903c6df0c69465e0ae8550a1ab1cec58850a38cf2223a7dac1711fb53ece286853a8917122c4414ed78cc619944fc4bb995de24d42bb8ae4884310842c4856f127123f630e86a6904319d47dd443f88ba10fa3e7c0e105d91f362ba865b011e21123dbc57721ad)) (q (ReplayFast.packedGroup 6 0x151c2e285950e1e1cd47f8825d04222c5c16282110772158c7f885c521d20f4456c86a9a2de1e3426b8ff10c6a1aa451392e11279084610890cb04ba1c3c26b85630e6a17142a383ed1e4a16521f6cadb041618d2108c7350e662c7c12e870f09ae158c39985c50a8e1c7410885950c6a0b148ad42118b2e19fc36f86dd23462bec12e905914be16547cf821107da3dea9a1c8ab0e661cd45468ff11512402c54550cb8cfe432a7f8c6671fe14d0682089eea51f158c26b88ab0fde45d41dc91c98b8a151c8cfcf070b2d45d68fb83990d6a4a3a3e4c8290f921b4408387a1239213d285ad175216908c6118919ea0b31c24339864e8923023c40887b120b212428f3c47523ce036c7a484bc9dfb196c3d88811011e3bf299fc4770821440605080a3003a4402688c02b005e00c40168d17180a127c688517d81721b4426a917ca18f1874863533d84760e0a3c7c78f03414c0e96f861d05061a9a914c2e30d4d07460e881d325193c0e3338f02a0df18747bf50138e02135c8379010869b20e426a920b069a141a7b5c3e71ed51e9e35d839a863f0c7c809827480ab00bc01f87a700a92cce09c8345260648a478f4091819a08845998090a6771b84215866908de136440d84ae91a7234c5a18b96a5bb04ec0a08cea806f00dc96e52d7806e4b5a84ac0372129013601b804ca13300dc84c424d806e093282dc03720b51ece01b87b2a31b00dc8c64cc3806e330a1a0c037068110d601b843482cb00dc0b251fd806e47f28eec03723b9411e01b904690ab00dc42a502d806e40b229cc0370a713f0601b8fc0910b00dc4424f9f806e3e7a769c0371da53cae01b8f2a9dab00dc76a4f6f806e3dba790c0371e413c6601b8f18805300dc01453398cde122a7b5c2071ed54cde110822d1cb917d613585f4a66b021c243447d806e1b04187830d04ae11f27b5cf5b1ed61f02996c219216208dc37f53038272046a474c70111d1222638288889f8f12ec2fe41ed844e07b2115c0eb1f8d003e115800ea5f702c497d45f5805e17d2536c0b114d9122e36e848aa35f1c148d75227878a489a90fc677243d02e62be80b88d7f1afc1a452f389824cb2124c70f0491455e32c92f2968715ac5a1440b8c8a102a3adc66f0eb5433e364915685530f841544eaf8e663aba3d0c6d1219d100e223840281d305d4074448186021e8205dc48101753b5e06e91948617198476b412d861604b2957c15302aa1bfa1f8c70707e13a0e17f8e8283531c040d4521f88ea487a88cc5752231393e1188e4e81db1c1407644c98cc61322939c57124e5441e3809106a19f0bcc8674d798e0a35e210ec653043913ee19984faa2630a141b843c987920f341e58986a2070de4514420b8dbe297436e8af90da6082c58f452b8c7e18f438284d711124aba05cc6d1226102de125824f135627ac5878b050e06094c8818b21260614ac4268853016e3e6452e893f1e0e0ee41e983d5151628a40b382f3073602e431e8b170db6222457553038ad624fa05bc8531f3213ac514911505e22a2c1f180b7127d14ae384852b159246e456d8fad15d514ae23682530a9a057449f816715160fcc1e983b281733b4421282110cfe23cc1fc852b058e2b6c05280b90cda484457c8437100d1f1e11087c726053f4e7fe8fd31fd145968f786a2a0030b6c3024f799efe4014120867708ea420c06f8f791f020b9225dc6791f7512de25d84b70c9d1f0e06882970f860a5c11085ae98ff31fc640844b18f931fe224845518fd201e01b905b1ef5186630c90008ffb459493541ed84d61ff400381ec87930f2448b442d8ede201c055800908591fee07387fa80ab089c14b80548fef046c3fb83e8a097196c0b3824b20954cce0978516a66301940318628a1e70d7c879835aa0e302f434283f320e14cbe0e4908ea65b11ac33184ae99a70dcc914812099970a6c14c8e689983332c660829719a54cae32a8247059a09c2413c021004a05ca3d0c3cf06691dde3bb87a1104d096612c80970519449e0179126a6530c1419d53278276047205dc25f01760222036c03700da10d412086f89efb19fc7be91f11e81470610791c109cd185e33986170d3d4c9632684a2a1b71cec86d5323862e37ba990d3210ba6175c68553219a9a1764686531f8cea1a9298ec18902ea30aa151c24f05454c6e1838360a633081c7ad5317a4b61b14190902e8c831c1432046a18cea1a8291ac46f1eaa48d298ac3e524c3093c93053138ae23eb2988cd2718b6062470146018ce61802945c6cd2515415e2b786cd0cae415c43c530f8c2a1bda986cd0d188a05f46d645738cae15ca8fbd1f70a95474668791d11b5d4c2e6068d0702ee33da984c42b1e954c1e02380450d860d82803c0470086193432282c6801f003c803436986d20732982c16b061e25ba981c299059d48567a290ed04253f1e09b9214838f3f1c0e349618e121c3c1ec487390e625821b2c27b2135027e1b28015802a027a980ca2d0e5628aa87ec6df05f243f2201c40308590826104811aa5ff11347c352fd84863dc2294c455099a3ebc294436986d20b3a97dcb770e6e2de297cc05903a94bde2e98b10947b04d451e42d380e20b4a97ac1b10e514bce1e1871489f3135427c52f18bbe07525a3cf3b0d49234e4698b46a27f44fc7884ce18f463382977c1b90a2d) (ReplayFast.packedGroup 6 0x31e409a805493eb2d6454c89f5055229a2652cbf5191a05f46524dbd8df64d347834d4998ae348c0be8dbc888f352c6a484471a3d37866f08db9088e378a2f1d35b0e2e178c0ac81d50b7e01944cb535ba6ba4d6c78386fb0dee1c5c2f485df26994d7606e935ea6b74d749ad535f8df6055c2d681d4a6bb1bec0ab85ad1e754d6e2d686fb02ae1bdc38481a725ea191c38b8f07051a4d648fc934d0642427c3624d139a3e34ac6898c15192233ec3bbc26b0eed17d60a085f4a6b343c488683d6a6af265c9aac5b30b294d362f585b91dae055c2f7832d23f249648d98594a68b4d149a692df127d4d1617f891b26824d144a05353a1ae4d462df8936a69f24c42b38938a69b0c9c78352e1a5c24d061808926a5c30bfc9a092e0a69724fc9a4c93b0e76250a9a3c91b07c224529a2c14d12694d0e4a0873d12754d0648d83e104fe2452970d2e107c62512310c6f90c42188c94652e9826206fa970c2ff12354ace3418728a0cb136483290d6a23f1b4488f51d59ede3c9a7a3c56f23aa3d1c82a46bd8cfe1af2947c1db03fd494e04080850585265e0ac853c930326044cb41dd8bde32ec01181dd22a9460e26087cc8a571b74179852b239d270e2ab81be9323460c08d49819302264415489c29b971a146e551cf82ce0e6c7ce8882986333e46d38189186145d626c86b5109e20443d89174a3930a941c351a38c12461a8bac08f0caa211489086990826470c137516f9c4a351c0ba8dde8623007c18841e183c2085a8a0c16723ed44a66588df90532381a538c6df0db61b74538511d837e02f42e151199bca17646d650e989961f32865cc810bb231124dac4cb136942360be81771a1140d61f183969ecb036c9464055844e0d3c02a4eab9d56384c2e98e109d5717642eb8eaa8d1b1a3460a80d318051a3606780cb1a15011e022804706bd0c4600e83108927023c32a824b08da3eac0b383f1909e214c40887b11f32124c835868d07e137a62b8896c846f011c11b928c9b9702f4833496d85e6135c0b391410f910e5e0b383bd12da0e5a55acab51882385c0ca8d08956b40d40c58f6494f30f9c48a49b5898226d2526ca4d0d321a546f44a4d9b8a1a4c6e54a09878242324ecc9d9156a29e41f08a0893b3432c4ec83e71499432e1f283e3139d3c3678681e2a15f059c8fa50a58452406284ac75d0f913b060b387bc8f8f1f1c2eb85d91d811f1e71185d31c41111e22387c68027004c9298172812309ac0be809080cf01ac033853ca11b092c32d86408f4f1fa4425816709de152c31f87a6a0831b448575035a23a34ea80bc889109940563728207085621847ad4ff186f21be21ccc24f07ca0e627f1c48321293f1e03083828bf319ac2fc4f659a12063c6074235842608d411b86f89ebb041c04791189dbb1c1476e4f258c822d8635c84b8835b09540d64a7b84a6473a115c0cb02ee08aa19ac23f04760a4a003c007066a0c0c109411f807a047c225903493ef04ec22584ff25d125ce09d852d1fc64c9a277c56b09dd246695989cb07c6275a0b4c0eb02d11f6656482cd13b91ef684680b68b5f213c42982099f320fc2003c2ff0669001611085af0eda02a4002800704111e8e0aa926c8f1b0d3c283471f87ca44a235ac46d0aea15221f6c23906690e7636f80b70e9a1c0c2b284d70a9218dc31d87250e962292105c6130df102de397820b016e1e8a105c20b07da0e7405b89ef2082082c1f68fed1f8e4b7a1cec39d016e22ac33787250dbe1b745308a8f041e2bf21cec6b5016e22ac1ce87250dbe29821cec39d0e3e0fb47f682010c2a1ad405b87d914c20be480b8350873b1ad405b88ab1fe21fbc53d86df0e4a18e41ce89728d6b0fb405b88ab1fe21ad49a08b1a8d6b1e3433683ed0f7a093c48c86b48f1b1e341f680b711563fc43de8b610ce618547f69041040227dc5e590151eb91e3605b88ab0f1a3c9433787250dba2bf2792c3ed016e4d04105c0b704151e361f680b711563fc421c8b1a8d6b02dc4558ff10fde19bc39286b51eca059c4b943ed816e0fb21cec2f902ce0e7205bc0b70e2d0e5e0b38396816f1e34792900b016e22ac7f88ae89e4b02dc792505982ce4292792c73515d50e5e45587ef072e1aec8ba478d816e1aa63998aec87db171438e87548423180430a84250dee1464280420b91563fc458d40b7a39222ac05b83ed0e6a2a2c7f88735162e08444f5820b22510fb605b86a90e6a059c49f40b78d5222ac3998ff10f7a02dc1f690cb02ce24547928941049e19bc48c40b7816e1aa40ae85c50a8e16542cb878d20123e7a3c6c04904990fb645587331fe22a248058a8c816f1e341f687350b8a1aa426b85630fde151c82c86350d6a2a2c1dc80b70729416654d816712ad0fb639a84d70ac60fb23c6c6a911561ccc7f8878d1e4a402c82c50cb9e4a432c82cd22112813c96544816712791e362a385c51156165c1e887331fe2402456c8a27163224f436890af0a3240f2354c5c50a8e165c45591c90a8e158c8b78829251e4d0c3c685c50b2a1c3c39a83d10d52416479283a5201223cc49f8a2910aa02e457c505989ae158c94793430e6a0fb42b191c90a8e4a3c9a185c50b2a22ac3c690090d530f441dc88ab0e6a3fc458b86a915b23e7e1e9870f0cee11d47bf900504820b9406d91e7097a0b141d285108f1b))) (q (q (ReplayFast.packedGroup 6 0x1a5c5034ccb91a6332c6a745e38bc647426a7cde71a9e05d47194d51831a05ec67d4041a66e38448948041059d07be72d8ca51abe07bc6d04ccb8d323c22660ca4d196e38d40ba86951aa12cee6658cc116763a2a6f0d1d907b500fe01f813d02ea37846544d7d9c4e34c46be8d0a9c6b371469581751c0d32de71a8cb6a14b06340c9817b19ed3fee193908a981331dc0c48d42832b06547fd8c09031e34920cace01187606546814df384d637ca821c3db1a29406650a8a1f142205345154e65827239927fdc1890316316272bd3250585022623d8088856b0c0415a4e4b9c96395c63981771bb13d960c3819b184d392e0bc81931c953c3e78781e1067136c60c9819118dd34be6d88d2f032206346044e5b9cb64c740bb8c089e3705d40c48c32992b098c05f4bff97fe3252697cc63031234ba75dc93d127224cc99d89369d4b24ec26389329cb338cc75d818f19052d0e48982cd12292cee1508e5891a72d0c469858b0aee2cea74bd2bf15dd3a560bf8dae9d2706046d5414986820cda077c0ef029139ae02e80590a79024e049833c9ccb0d1c00249f5854227d2610c03d1841397618183388a83019403085409833317c0c48d2a912341fc91890ef0876009c10945e3912633fc0bb8c1883db22440f685e3247a33b272dd31d19e533d6616818919e901ae035919a9caf06440bd8c2e9c9b09046634e4b831e30da724cc47030636ba612cc25031233aa665cccb198139161de83cb151d36c67058db11a0538fe199828c9c73310c0c18daa9c1b1fe41d1810284f709ec3274df19a7a05d46ea4d159c1a34546f88c030336343a706ce0d031e062c0c98c189c1b410c0c68191181937c60cc8f1b188d345661f8f1b1a0d335666a8d149bc71c2c3fc85b90205370e22e844084fb09f43274dbd82fa310a5ffc189031a2ffa6d8c197187536a64d6898d248e26526c9c4c115952d8e3308b628acf159c5844d899136430c5864d87898e2b726c2cd871d420d3c72d4c9194b6295c52a933b14a1111e2238c909b0328742638a249afb40647084cbda0562b7a020c0411a15304668193231bfd010670883171be500fe020803f007632f2018c02d006200ac6084ce199c235f2610c0411841345668a8cdd02723412670c0d119c135f667080d5019a310a602c02d005e00ac6024d75898e132c55e4d719ae23a946c983471cc935c66b88d89068635d26b8c345069e39726b7c345069e397a6aac5c10be5326601e8c989a6b03440698e9c8eb303443ac4d3198a21d6266ac13d19a9348e113822d1be1314606a8c508807100c22784571d25326601f803b1931327e01d8c9e9a3317642eb8e989a2b04fc09e81351ac1331e0218f6488a703045fd80432519100e74e84531d1d033e07584028187030c0678cc699d31a4c6c24c6598ca1a4c62f4ce199c2032c0698c5e99c330ec0678e06991b323465780c318752fee5fd8ce1019e03245f84ce19886030c6584bfb8196034c0628bfa97df3a745f78e9499ab050c09b8ce28ebf010c06b928c8eb31d7c3ac8cc6996f381c3498e0c994334c43498d2a847308e411f8338991b032c0628bf4821334646918d27191a042264ec8f90e5a240264dca8914fe1d9c54141fb86ba184c0fd4c5d88ca150a39bcc5d0e6e4352646cd190542323263fc68918fd322e5388724989331244754c858fb2267263fc7f30f521cc459248bf917e0b3445e4c7d8d1231d66708f8298bb2c4c39e8b24828304f40a04c5389822b5a167d0d9059d2cce69a8b3319cd31460638cb0989f0784787833a98931cec47c4c218076327260fc0c7019a2fc20a0c141026a35aa5fcc137028a33a25f7c04125fd2d664d382cd13cd2cce67d8a3d1a852a6614b829b191529a634c8c84947b03ac5994a078d3235424fac3df0686075c4e5483f923227c23b8c15924d9100e1a280f8800712ac001877108051f7e62281831b590cae19586c48f3f1e7c73a82271c851e7e114822d1c7d13c611484f0801708a41a2883f0fba1f7c3bf879f0016046a4c0c30710a925ce26b87bc912307b40c788908ff729d41f38a068eef3b44451845b0beb009c65d45e382fe060c60141ed9ff64c2a002c299000903966b1904d25c101ce6d48dab1aaa33b46d18da71b3a01042248345214901c60398071194101562f190810b7e0154048cefb203d01562f19081035e06ac0d885bf04fe4bd433a918b0e1246b433d86470e2e158c2e08f070772069c7f784890dce1bec37b8dbd06c6055c76b91950a5e030420f85e9051a34449ac932d23f20c4c1e883210d8a139c0728055012207b46c08d710eee36620f6c03d03da17d43bb8cc91a5a395c6e38e97000604d410f844921791dde34c826b130117d67258e391a2a32dc6d98e45095605f41a7891e83db3a646f28cd71cda1ddc7264091812211542258cd51bc63a5473587771c91024604881ed1a2635bc6ba85f51afd07b62e989f522ee326c2558d7c812302442e9893b12e613fc8bb8dc302fa34a2048c13b007a344c0f68de31d2a39ac0488e4883db13fc3fd8a3d0f0e1e040be87a50ec236c40f68dc480ab030463f805514d230846288c7718be31f4619813b04420d3c08f4a698ba627d454c813b14d12a6660f84ab17dd29a64b984ff18ea313c5fc8c5d05360d3c00240559846318460b8c531892) (ReplayFast.packedGroup 6 0x3cb2670c49f24dd319609b828b94d20a2c79b40e7996e2ccc5dc84fd038e01cc50387530f0e1e043d287ff01ce030406880d31a6a33843ac925d0c0a01e49428f15001f12241338e8f001e111a073c1c709fa039a599ce112269071e6328b3281cf039c09e81c7023937fe97d8b109bf34aec5884df3988637cc7034dbda0b60d6a608c16b182125ce2b289729b631c1491244f1827e13c26cfc67924cd31460688c5097f304f45fc462388ee4a5a0fcc62303f1366e3829212978b1c348c641658e1e05925decbbd178a2f32673d24919cd36060aa913507aa44fa6bfc5bf1abd35f638483489aef250439889449aeb1a24776873516b1354628681be977316fc6a84a6d962229b45dc4d5f9dd6357658889711771354638b8c7c83f70fe417f81fa9a631c241e9913a966315ac2c0857d1661117622e843c9a471c3c86e4d1397e2065c6444169983609ac6ae407580ea05a2683c345068635da67fc299189933d638487f900f602bc1e9817299cf1a5c78843898d0a4ab41c44cd59a4637bc1148dfe978b06340ba8bc685af0b6416b928c8ee32f143b88cd51a1e05e467f4cd5a14a061c6764771978a1dc40c58e94978b2f1468390a51a812f163b88e1d02ea37620c9cbc502f2064c5e34bc597ca05ec5e2419b9cb236c40cd4c539aea314a449c3711a29178e2f1889319aa309c0cb8cec99ab06140c08c0299972514660c735127507e60fc85ec985f06046174caf81e205ca650c3db07b20a2419c40c3819a030a648c71707b1323637a832d0bd9307e60f8c8c981733d40bb81751815306660a869904a9305660a8cfb1e3636aa60acc191e3605dc60a4c199b7a342a084cc191c0d00c60849257006131a61e083c5135d315e1a0833a821304242d6853a98971184253428b851632da599cd9b1afd0a2e5348189140d04262d68109166600c438586890b8206dc2dc827f1f361ca46e187f91cd6019c77d8f57015e191403d8c4b051617a40fa802908221b0c8508172989745ec14486c50c3e17ba5fac93b158a161c57345678ace2b32084cb33006206dc0d381b50dea06cc7cd827f0b72170428c868900ce3bec879821905d62fd413f8c6902123a925facd711921042634c810903122fd462d8c5713ea312a634c6991bfe37dc65789f51c0530460b6830d0051302698b86f8966700c413f85b9166601ec3858efb18123c4488a913a98131a240338f5701c93016031838296672ccc01881b70e5246cc2308fb70a792cce13f85b90d12019c77d82eb0b2a1c5c07248e998123882018c5ad0061224620484e68ee3066485281811b491a5e140864e888f39043498e3c84ab396c76f422b88ea0e22018c09100ce1a2413f8efb05d616e42e0870b0a320d24018928702b614f483f80731d3d03962cb8d3080e732dc5268cc102ea1a5a018c0670d1209fc77d82eb0e16332c01880911aaa16e4039872701ca07be9248f1081cb1c2c0728f070e2e0a048d840e58e160d2434485971aa24d2a039c53b037e053c749404196262b5c580928b15cd00fe36688e8806300fc66585c10b72357c03386890a7609fc77d82eb0ee239ac38585190b2e0d2402081bb037a0ff40189287112229345348cb702ee3a7a018cf0707ee0f5c1fe827f0a3241b403993250946022423b8f2906820ce42fe840b1d3e1b9c28c81ef0d324b8c01882cd13c6277c99d89e880e73c1c1fb83d707fa116c847845b0df20c4c1fe827f0a3208642f48e9f19aa338437381ef0d324cdc6348d1306ea3c6c3ee9021225236ac3b49232808314ec033868904fe3bec175870b06921dc437385191f361ca46e191b308c214f40a7815b037e328437c80bf043217a420f801d09ce1b1474f8041062601cc34c9337166635c46348e531e360392039cc0519c2396c6cf80728083304434c92e316b235c45298a512082284201fcccb04ce17042dc8d5f00ce1a2429d827f1df60bac3b886e71cd61c2c28c859706923c1c1ea8ec90e4e06ec0de83fd205e119437a8041264a128c1468f290bfa102c018cc21006233546708e9f03de1a64223933718d200fc8268df9068e35f20f7cce11c6a32940f78e5b09563812020cf0707aa40bc37a82670dce1c2c28c849908b6193c13e825514f647ac66a8ce11d3e304434c804118d23c6c6738d1f182a33ec1a3822a982338d472d8c111b013b26394864723660a3423091fd0bd21be26afc68904fe3bec03382eb0ee2464425387290f460fdc6af87170d120f6c0f6934a9abf129c8d2828d0e2e17a4698c09f1abd1dc63b891b325e9224e44985e302f606446004c1f81a2307a617c197033230ba3acc7591a613aee547873b150d3a7e7528eba9d3729ec2fe828c9ca704e41b987dd0efe48ac08d80eb19f539261a3834f1ce132e665c84ab1ca5314e6298ac498bb055462e419b9886066c70c4d519e121a646a7cd511a9d33a67258e491c39319634c8ce894d3319434a8a689b371a546cd4ca187f643ca503cca10d2a281a749d06d0a79384619786f89997332c38583489abf357c7084d519aa23a4c68540db8086036a713c2871e79357e34c8e269aa335446a74ccb8d1209fc2d680671df60bac6af85ad0b72165438b85950d12332c9a54e278d263a7a708ce9b0d2a3b226afc5ad0121036e06d806c83df33540f78e5b1a923f7482646979942)) (q (ReplayFast.packedGroup 6 0x31ea45cc099120522de5d18ab104da29d21ddca3313660eec54a485590aa21ce439829705362fca439ccff17ed2156420817d10aa0a5c14d8ca290ab329c14c8db690832a6468e8299191d1a4e9608aea8aff3abc58f456f860e0d6c0ad8385243a486c790931a8acf159c2b4857e887311242278ec4873b0554230854481b7119435340c3a1b62c82024c5b3009101b615c83dc8093030c007851900da036c1e88b0f0e2e158c2ca804915ce2c04512893b15ae1b44083846f0c45036e0618ae7018623ac0618b010a6614d41ce80db0e9201b40618841041e16fc1dc84d70d2615bc3668b9b134e24445128a5920aa10e41788d888d27030c589406d818623ac06d86930b7e14241ce85350a661d2403683d705be42e45b4469381b6030c1ce85350a66165c5248017003222dc0b9809b022247942f140db93ea030e1ce85350a66036c06191e50e1e142428686931e59188e26b8f9280931c3c1628049074a21521e9c1672169030e2df85b30a6614d41ce862311721d2446a88730e121c5c17183d505c20f4c7fa856301b6030c6a883df0a12302434e900d08d222d4462839711c522e62d9862310e61c241a4839d0a6a14cc45c83d703f62da416e82df11b922e61e9839d0c4621cc38b8ff50ac614d429980db0e120d2400788b907ae07ec5b4867905ba0b7c91f928d1aa20f7c79693450ab6238a45cc39d0c4621cc29a85330e120d2446a8bb887a7188c439839d0a6a14cc28c8b5f07aa1d2445c89090b7a0f4a5dcc06d07ae0b7c0fd8b6896bf0e743118b5f10e52da61ce87171fea14d429980db0e1210046a8923f07ae1a7464686f896bf1c241a482c90a6a14cc1dc8901152201b416f900b13e22c741518a6303f60f5a599c2dd05be4a32524c74907b521ce43986228e930b84171928c8d2b0f8c52e46238d2a188c2d9874893eb003c587439d8b7e0e724acc6450d4924ae2098fea923f2c3436f8fad05e2179c80b49118082269c32c8b12921b187481f4903a3661a92465c37f25190e7647e839c90e70f6486383da907f04bc8dd439d8b661a54311800f0a321d241e8820f15d62c1449f8b0f14522974820839d15b60f9c79989ea8e931c241a4800f0e9207ec5758a8b160a24fc58784e914ba0f8c2ad4749801e0ee464885630e911e965588b77172a25b4521474995d62a2c582893f12da28a234ac00f164507ee09781fa8c47003c311464195160f944f54623a2663e0a0fdc3791fe207ec8dd42d385360b4a2adc4d71d811166771871e87a7240c48888cb208216cc486430d8c6641e20e3c2f3007d003e2de85bf0ab6003c38b4073849e1902007c5b31abe003c18682830ab60f4c7fa87090d1214cc29a80db00e6354491f80c305b217b4309868680e7003c7fa830d050e156c1e9870906923cb42b183b9036e332c60a83df05de01cc0e3430d8ab61c24796800f1fea143428486891d96116429980db0d260f5c19086f90ab61c2479685090a1a003c7fa86891d96116429980db0d260f5c18290b9061a0b9c2ca82ef0ac60ee412086f505da015c7b780e51aa2082c0ae8ccb0c4619240e346939a460e7c0df4649a45e2c52311c73515222bc44d88ae116162c7412586551b3511ee23d80be88b33b2c8548f950a890ace159873b0e6a2da2159cb5f0e5a2d72072c2ab0566193a061c7090a6a1fe4036801702e5003e06181a7001d01ce39a84c715c1003e00780c3177211949ab87a5001e030c5dc815908b203040ea80d900ae018c8c480550e1201cc37a86950b7a06ac284850b1e5a188c3848ccb0c921a4c88a804b20b607840eb89d90e6a0392349cccb0c921a247fd85ef09321d240eb8d75194a352441f86928e93078476c8748907f43cc34382190c9e27d465c83a512322b82186c30d06060f5a349c6931b891e96061800f02b2116437a820a8e933cbc1eb46958362030a349cc5f02fa34aa324d0450d3218866ed8c7702fa350a2adc0c11771111e32484a28837256c4ac892b04da247a061c0c31afd0a2e48c80e5a2ba20fa061cbb90186039428485b31a4601ec2cb917b0e12156a11ec7810f0a1d843b7809501522fc2072cbb90186003c37a85350a1216cc10281b51a461c2407187f902e6005c31040c397724d540078bb9018616cc24f85970e123cb407285ee838f2c045738a8709ae4502074cd1f02ea36e2061cbb900e6306406140e5847a0a247fd40c38b7e332a039c3491afa0a2a007c50d001e2ee427e80c30b7e16cc0e390a901ca106c67a8a070ea61e043ba9189149a281c65b807301d221cc189873d0e6a292220dc3491b020a2e386859681cf05f452640c38b66003c85480e50e120d2480f84fd038e281c3a9877f0f2a04d41458cb6801f2ee49aa850d001e46240e3800f01ce12245998a0709fa29a406181a7149a4a443b187830ea5100e3a9842d0f0908be20d926a81cf036480f40c18b66165a007c50d196e2ee45998a07038e04dc01e80e709fa1d4c3c387810f0a1dfc3d287ff0d2a2fac03d822f0182034c69a80af22d6414c942800e845f2ccc503802d0f2a08bc74e85d9039908be349822f00a6100c6708bee845f1a4c3a49127044a08bc2238e551ce60cb414491f097d7071c27e8b33140e1d4c3bf879518c91a560e384fd17722ccc50387530efe1e540738c650d321a545f5855722f6) (q (ReplayFast.packedGroup 6 0x10fc23c80671e4e23f434e902e887f39ac2ce8ed508fa178a13cc237032a024421f85c30d7a1c2438b8fb904f2165429e900508ea053c83080e5223909e638b8f070e121654802827905891af621f85c3046e165c35e8fbd10a2328c84148518122065404f8efb01460f6c67446bd846e10fc2e18597032a02447dc853d02aa178c3b88287200910fe11b819501223bec21f8f070e2e3fbc2a986bd07ae028c25d80671df60b946dc80db0a7a055485c8401181d1af611b843f0e2e154c2aa8f070e1a0654048885124d211f46dc8c0f0802496c2b0c61d0df111f614388fc887f3bec7358237032a024421f847d07b61dc40aa86bf25ae19142b0447d8122065411b8efb087e39ac2db847d0d7a178c3b88d611f1e276223ed13507b21dc221fc237032a02442ce843f07b611f24dac6f51196499434f443f8b3a154c77d8e6b0b6e08dc0ca8091136a1af421f849f16b110fe3868f1d087d2d6604b900b1b864cfc1a089d90292315c37a82850d4d1af6911815502224b5c00e91b71fe21af24eccca1050e036c46549b58b3a44d41ec81ed0c3f127c7f5447d9fd61e8c24f81ec887f471420089d9181d08de0ca80911df6019c23e85c3046e31d430f911505da3ccc12c8f0904aa165424f8f11003e442c65d423788fa170c77d8c75136a1c5c2b18f0707720f5c21f8e0507f20de43b982ff1fe241b480e8236936b1c247838717077216548dc843e90a313ac89a47fb8f46128223ec47d1fde31d222cc3e508b2222a23ec0671df60654048847d18ea445405182ed0c3e09548bb8c148c3f442c89a447d8b6e3bec0ca809108fa028c30f87a302aa14f423285ea8d7b02fc5f9461f9b4a305223ecc7509d61c5c89a85630aaa11f435e8dc3161e314c5738ad715ea289458681070856352a23ecae715ae2bd45438a251b7213543e088a10f9110fe5808af5150e3d444f343118cc2446a167c22d059d065649d8b151cd630c42e181950cee1464188870f087e11f478387170b2a0ea4791447d82ba0814720443f82d61c3c33b847d1e4e103c36243119862170c0ca81b5104e0c4438b900b0b2a10fc23a91b4862330c40ae83111c7a2a1a188c1b7032a30c40da815d1ec626d44288a86832b065458a425996b22c3a0cace211862170c92b80671df606dc04882050b2a11d412c824905d64454057819508ea187c2514195a2120c440ca8ab516b21fea188c70921b9096610287090ac6170c0338efb04b20bb40ae8b0f16022bd45438661091636e43428c4084b3209c2e1859508ea081438480671df639ac2d282eb0ff248fc0b984e70c8e01ec12c86c5051e111c2f492890622118481686f89863495c77d815d01221c342ab81710abe388438b8e5318622c52729d2691d9e410a618ca8718620f145894c3195ea279c36e8c309c431c5c63a49b5836606d40db8f6318aa46ec95289d91c4226d2720cb0115ea2c4c00a89a709b2220c36e8659109e213440888390a02109490f8feb158a104c23690fe9c7b2c0457a8b13002a269c441874d0c0521461c78b0115ea00546dc88509c6b2c4c710c3c5150d384670887c098830e3c929913a9863384438f4c0f986242346208175181d34166828c3d02fa368a708cee30731381657a8b1516022a1c32490d090e7037c1429076908321040c48872971b179c43f910f0db62e3240fc2f9103d380e0638e649bb70c1c1ad4db9950e2c541f289e69b4b314c58746458c8a1a7a6c5c6d31ddd362621590649b03374c69d817d18d935fe80285c294d300c45874a078d4e31d2073ca0701ce29a26b0c70d0c8a11e47c440c38e6e030a6afc5d919ad35465fc81411a1935266298d3595b612fc564432ba3ba1582149c32b052534ae5668b091ffa2bf20ffc23b03fd0cd6575851b15f10cc619a829306620e320eec5f503b9336e2eb8cda9a43459c9264d1fa60e40b2680cad10a362b4a67fc7170ea9022612f80888aff3bac2bf4cf58ba635a2670c5d31961336e2e98daa995f1c342aa85b70106193a5d2c5d91d312ace2ec8de494ef01ec65749b594ee2e924d9c9b3136a270253bcb9717162acc53b816721f9336661f81851b49332609d8cc896e31cc45b84cc9828e3582062c0c51c1232cc7098d6b1cca37ea65fc143026e362a65cc29b052e32fa65bccdb19b2175465a4bef8dba1b7c49040d197de311a062ccb701a203146644cb79c12031c6594ca5827235aa651c677243e49248b28d00978b19e45e24985879a2612647c1911c2d1ef626c87bc991b1cd457c4b3196624d3a293cc6515c6149c57d479ba27a1e6c4c34b9b8e6a28a25afcb9b16bd31de1de8a1c98d32be439a8afe8b0315f42c08abe98cb149428d8aec97d72fac7634c5f962624ec1e689a698ab2c4c49d83cb144907d60fa92de984b096c85148cb8702232a604c3c9128626bc1e38a2c87870f0c6348995079a2a3a1e1c92712260f0c4a14bffa5ae1bda5f9c401037d2fc64eb89ef078a24525f7c5d519052fae2e685d10b9238c25dcc1e525bd2e8e3a680b6973717242e88e1a96d33f1487e8a6096bf3af42eb8e1c95631b7c52a4a9996262a1c1df8a248d271a4c58f4447888e46cc91f4a95978e2f340bb8bb0949330946b64a339516059c58249f597fe32d2488c1f7150a295c1368b069213315469081891bf9240e6a38ddf02fa) (ReplayFast.packedGroup 6 0x1624594929516462b8432885a316164a2c578458984f216243f587fb98fe2c823f5ca8f0b46454c36e8adf222e10845848b690c6a0f940e489ee8ee73bd4428471595be214458445898b121bae3968a8a8b131ea41e282790dd61cb457585891e0a29741bc820a8dd70f1436e85a30e5a2c1451481c715d519f626c8167136a214232fc3bd08b10fee08382ca86231b843b988e5237509e649d8041862209e41fb8fa70622010413c85b907ee3ddc2e091151f361c5c2b183fb160117de2ca81dd22da127c12a816b09ce348a1fdc705161e2b5c58689e7134e1bac2378655048e45e442742798622170418883fb24aa16e47d383ff04f22bd21fdc3fb0b820c421fdcaf506220fec38a827f04f10fee57a83110bee0fea30fc85f1072187a1fdc3fb0b722c045878a8715ae2c344f384d90cbe059c237842b049e1544427881d10be36c4257868f0ecd17de57a83110b820c442dc85f707fa0ffc13c45f79f360c4213cca8716022b5c52c89e702ce136423792710cf9010618880410f5e0c442e085f704f20c423d7c3f71f4d1bae57a90d715ad09e671a871504fe09e454345f78082495418840778aee01b626c86d708563e8c832884f10be1bac3b34041862201b42dc83f70b8201045c48ba1172a2ddc5ad84d52022213c426874d10be20e444f87651f3627045ce8fd70dc210ac9058f5b1486141c17782f1040204641b08a7480830c4403685b9013e17042fb80411716243c5cb8b7922a62d745cf86631f5a11bc370842b109e21348329211103a217c41c851d095e13247ad87670a0e1a3c11284271b621db403b829d0151010603683110b7217041fb86510f5e3f5c62f80408f5f194418885b90b823154020461fa3be3d6a2fbc61f062101b66ff8a8700da09fc188406d8f5e1c541888e3500da170413cc5f704f101b603690f08f5f1c54188827f16262a645438b01002a28944f382f302ce3c2c94947158b720c4232fc6650cbe2812188c311127506a636783cb0e2a06a444a863b22590c4658a806d062225c481e8b1083eb07d47f5841f00511d2e2378f5521ad15ce36785728923187496f81ff0dfd0eee1f38724863f4c141f98f8123da401c7b7431186220c7c8858c74863f2c3c63a8703062219843988b11222a2bd451286dd063e2c0426c83bb0e2e2b9c2b1849114b20bc43a5872507ce279c3d7884d21ae152456b846904911ebe5128ae70da2443c7be8b0c8e97229c45291391111124688a806d07de0c1c88486fb0dee1244982840f0492170a248d16d0c26139c0118129082b3b941b043bb95ea2c044d383c7158a15d48ba431f98ea1cc45888311222a269c5128af50e063fbc1b58ac514b22b9c17884d50da2041c18f89e704ba4c141f98e6f1efa045456b8c53161a239c6a1431f95ce041c36884d514b20bc404783c70caa091c2d8831f0f5e07948878f4116190dae1f79109260e4772188ca87162a0ddc188806d07762b9c57a89a709d20dac1e090f11c090eee57a87fb062213ac1b5c6dd15ce2c0451284e902ce0ef417986d113b10c4658a87fb1fde2bd41bb831100da1fec1b58f0707720f5c8788ac5134e29641258e790fda1ec45dc8ee086d70c443fd806d06d60b6c384895924d10dae6dc84eb12e22c44783930f077228944f3836b0fd6222a188caf506220dde4b88b1086231fec7f7831086d71c1c5738a25161a135417986d117190c46036831115ce0dac8788b0f14b22b144d38e790b0e0f0412587ed0f6241ac34c849086d70c4479887fa86230c443fd83770c9213ac1298e6f206e1b7438387171e0e1c941b583b9114a13543f491e914b21d2c51243778ff60c441298e6f07f2237c1bb837907aa3a0a1bbc6dd0e0e2b9c5128ac5161a135417986d10b0e179c84a43119bf22bd43fd8fef13ce0ddc20086dd1b720c4412783bb05ce096439288a9114a16dc3d887e91d0e26cc1e0906b1cf2299a1ddcdb90ff613ac60543778ff601b44f386dd062236e4392837704b243c412788a50fd222a43d884150776222c835898886ef0ddc6184c418aa642e2618cdb918171c5c2b18f0707720dac26a8a25220a1f225acc54902f61542534cfc31eb5276626c8949110526d617986cb12931c1c8d4485182ce3f52412c4d91f41207e648871a8ff74824588806d207a31d235ec2011eb5187e1fb8f9a8c1f302c682407f81463c448d8849b00fe12822fbc9e707c229622a1c25d0bed11f633c85f280db01b429d42379622204c5874155989605542a1406d80da00c411b827f161e3e9c78383df07ee0ee449d85b90b8209e656b8b0115ea2a1c4f3846f09b2498211bc06d0b7208dc7d3925507be0fdc13c893a887f3e9c7f6860124be009c033894884f32c045898a87103e296211bca6900db01b449d41959c66379c0bb8c8280db2c540ca823704f201b47838717222a402c7358efb00ce10fc2ca85551f020b9447e443f8b2209347cf85c280db09e411b8195012210fc77d806700da11f42f181550a7a044498282e501b511f60ca823704f210fc0368efb1cd602440518f1100fe1fec3b883dd136a158222bc4570c1e2094268406d8122165c2ce85550aa611f403687a3094511f630f859c80db01b40f6443f84f21c3c11b819501224a9477d9135087e170c2cb86771ef23e242f1443f84ae2f4c04892a5226a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x288c461927504a20f8c95388df142114ae78383b905e614ac347863d0bce473c58188df0c263c02347c6d109aa0bcc36e8707212914ae57288db21a209441f18ae90392294a282cc7715a2287456a852b15a513162d7885088531cc457d43d39da2228c20691c48623244446f8b02820b168c08289f113c242044f28311138a41ec4ef931310a63e6433681670e0e13ac4ee897f0496412c35c839a8623135c2b889df262621243e484d70ae2059c18983bd05e61b444a486d3110d04162d1810521020c42185cb5306162d5a188caf1049e2b843389227159e2c2c0b384b9158a0bcc32d90f5145d0c2e5b38a370dae35e2082d0810209058e2b883d282bf1b4c6bc4105a5da0c2c2d1907b02be1a3c3c681050cde0f9412786dd09aa1f04868865f115222943f48f4f23d2058c51f8b4109d620ac4df416387ca1f04454866f02c620ac4de8f07062213ac4c4898e86230f5c50988c7205227420b1c8a710721b7459f8a65146208441bc83111679057e1f2824f1306057c5978b6b08d6059c3ad8f1682bf0f948688ae4820b1b24369826d07ca1354262851f0f82058c0af88a7114a200c41c924f210e467483a909d0a0a0bec08284291321260e1f28b4b13b62d22185d0810615221e4fe89c70dba0bcc4ec47518e622c1a185c5a313660c2c53489f913fe27cc5078a0313f6130436b91450d92147c3e68d79100a260c91c89c886170c2c3a8907b16b916c62d88f731ed11d4683d83e5049e2cd4329888716e22d543988b8310da1b743e084d50d561ae43a84b558e622d52443c16708da15d45338886966b2cd45ad81670e6215c41f2824f267242d45a84b5b8e622d0259ac731166926ce2d1830b1366489c5ae89f913fe27cc50189fb16b613048a28fab0f9a21244c184eb0f9227225aec24f159e194c562cb0b15e2059c79249b3958a158c38d83b913662d6e2ff89e0958b2b144f289dd13be278426b8fab098221243e6897f0f9213ac4e24ac5a0f626ce1f2824f0d1e1e3436e87c113662294329925110d91a3e3478ad295331cc456e4209909e214c10489b094eb1b5c33e4a698e6227b2533c6ab0a9d290e36e8f8a940b16ac13c4a0196523f3c88b8afd13de4ce4584498b877a0f044c549db82ce4ce20e3c2790b56071a472c3e314bd1bc646586fa8c070f9447243998dba1b8458e41c784f216b40e342a593ca295c581820714d23fda0e3c2a504f2168c0e383991652180c54746bd8856179c26c8fa324221d2c42780a5048a217c35e82c68c072c243018afd02ce2da2301cb0915fa19e456f8851109e217c8c0902b163649e437843998b460e645428a8314fe1edc3a6889f216e26543b28a808733276c1cc8aff15c21edc3a68603216e26c24edd08907330e642bb89db15a642bc3a68603216e268a4edc1670aee19e439588830e9a180c85b8fbb135927061f18a568733168c1cc49898c3a3fc21ccc4bb0539071e0e38399151d182e26c86dd0aea18d421584d90aea262435a4399838e09e42d18b2907322bf436e8adf10a21d34455871f13dd0e665c28a010dba1c7c452884b0e29071e13c82a50b46071c1cc860b155e2aac5508abb201201dc54448c19eb61b1e15090de87330e6446086c715fd153e35b86b10d7225242a746c78aee0f1426c8ae121ae21343a688030c062c9c36b86c70cfa28bc4d890ab219a2bc2460d08907330f14460857702ce1cac785839913d923062d1829d8e562c1a0e3c279054a168c34486e7038e23044ed8aaf15562a84338846f0f6e213c40e885f1fd6116c3008a890bce10ac3b38f5b21be12bc112829d014e441c22b48c1838e2a0c0e385a30dba29fc54284d90aee1edc31a884d1006246430e8feb1fe2104c50a911f1501071e2d181c715fe2b841e28b0b0aee059c4288f0b0e9a180c4e088c1130607e44e8c61d207a48a429c49c182ce4a4c4d882f3218e28ba0e3c5a3038e27045798ab1078a3bbc4f149c193a227044f249d1878a15dc48c90d093831b741e28eef0e3e22943f48ff714ad071e1e285a3038e2b4c3c6caf313c62b8c23784d72629071e3c686dd078a108480581c71fe243c43048519138227946c489e893831b7438f8eef1152461c58141c7878a27044f289c5038e27824e0c65f1dde288a4d9cac31dde27723c6c3c50d1f1b7456a8eef13bd182e3958a8c8b132c9c5708b1d219e421c2f386690826041c4158a2f215626c2264c72b159513161f28e10884f1cac56e43fb85e60fea188c42b1ffd0a9613c85ad054a2bfc1528afd054a1faa128c42b0cd21b842f384d908de2144427884d103a217c41c84b3095e13243b385010a0e1a3c262860b084e46bc6d8876d04a202a2152c311165209e42c48311164619445b187010b462b8458e85e70dc210ac58585770f6e1d2c152884e86230c4459082790b120c443c68a8e9313213c908885f05423d6a487c4d505e21b44473478d96c6168c38a8b1b197a2b7c584884f08de207442f91da86230c443d446eb8f1a3d6a188c6eb0b1209e41e285a306221cb458285770d2a4342472c3e313a10c463968adb0cda23941fc8b0509b21edc4268aeb162e482c21582f3062228a2472c3c5160a2c5c26c88e491132c0c4448a2291cb10ac36e864113d61f0422c91031ffd222621583108b13162457f8afd0fd71cb457c458984f2) (ReplayFast.packedGroup 6 0x135436e889d1136225442f8839114208443e08b0307be10ac7ad8503069a295a259c42b103a217c25992a31eb5162e57587651355161e13c9089092609e439685a315aa0a745798b050b0e0fcc1f789e514ae3dac2d745878dba288c367858720162c0c2c58a571ed6279485b83dd063d162e8058b03060e108457284d50b164b344d2861fa60625322c5c42b113a187c44d45878cda288c2c387011586162c32b8f5f113a225445087c1158611ac33e83dd10f626940478aa28cfb207485b900b13ca2c0c2159179053e12ca2ffc7050cd21af22c4cad32672277a2c3c3cb0b46288a2a7c51f0c4514ae05080a30c0a007494f806125d1131633f82c289731984521449384f216ac08243f195c64b0c57d43d3849641ac3d688491dee3b6a188c6550496059c412857508da023c1f8430b88da28241e08a6684e7278432f8a1e838f209c8e9415f859a278a082c2790b5a04140e3827904e6057c5508ab915562a9c26a85a3155e15c47d6884f109a200c41c830b07a62aea185d0811e0e2a5c1dc8feb25be104c0f2911f1dfa2864275899a82bf04145418279038e0414139830b02be2a041888a8b2626213441c88030ae22a341e9d0cf20ea104c21591e315110c4654d8a9d2102147c36484d715261ad4402884f0826478c2f5885f0c12326a185c15f15061b7426c8a7f15024c4c2b8884f109a217c41c8a8b04222a24215876721224192139c105038e09e4139830b15422aec5558aa709aa1b2428f85a3155e11bc2b886231f46041c4278a19102242042758a970622266a185c10504f2071c1398731151909ce8408a7f150629f454085870b462a1443c884f1022207410e92f3082610ac96a85ea84131954166824704e5057e2d18a84820b09e42d681c70e1209e4082815f0b460c2c10484eb21022b842498b4516164564427884d10062bfc0fb8acf07a61622249c70716ea2db453789b91672214423783d30496196c427917916f9082618585a302be420427592270412124c5788b451616059c59189b1159e402c125865b1b362c72249cb5716ca2d3459689b702ce26241258a6b05f212e2104d22709d6124c33184c51616059c8ac846f041113165ba8b6d13722ce426c918289272d5c5a68b2d136e15c4249430b8b46057c18584c50a562b8c569866d09d6420457981670ae211bc4d18afb0a9e2b02295c10502be168c18584c50e221c2436e852b0cda19f426a84eb21021ae42b891590c6a21341f188390daa3c1c1dc85ff062636a44d683d320ea10ac953454f8d920f042a78a088dab2b2c527907507a63f8235cd08109d61c243838b07158624444d2846b07a6092c32d8b03085645e441d90748cfb19b4275908115ca2afc4d08575078217fe1258a090d72473a295c4c515a2420438b8f0709d6158c1dc8707133e2b5456e8abd248a059c86886c90a9e1c8c82544c589d6131429585ff15e645644298f9915f2268c4c48e7914a917fe33684eb21021b7426a85ff02ce15c48ac848b109e21341ef83e3107219f4281898d0782092c5b0882a8a0743c48dd85190a0519f65648989149d17fe2759081160a2b0c36a89a51312196c2f383c104962704436452b8a562b8c3e0877315c914ae1f18aeb1312294a262cadb0e2e3c1c4c4856307722b4c1fd90d115a90fee1f18a508617168c0af810507f613ac45190810e620c2c2ff8acb0f922c1a1fdc709210213ac26285ff07f513161fd84c50a560f0433e8af309262b0233ec24b078219f437484931ed2295c4068ef70a291ba65618a4f05f2473a33ec4d50782198418983f921e23fc41e985190c1222247818493158d14ae33089a5134622ec0b3848b04a20f8c4d483d31319131656a899f0f922af21fdc66115a22b8c57292451342059c26243118b0e3da2185c7311359057e08283fb0b4614ac0af914306162d4c5b68b93170e28ec9218d790ae24564083884d10061f2c27a86e90f41057e08283fb0b4614ac188815f15c62bcc0b384d722b2288428286d315f514161de82f30da22522188c10507f6168c2958311143e288c0b38571110614144268839203228ac83a842508563b445134311820a0fec2d1852b0e0e0ef4179867d020e1b443ad87170ac62c1c48882cb0bce0c443bb8b028eb71b740b3857113b119f61de86dd15a22b9433e8aec8d1f092c907452b903e158c295868f16da2e1c3ad8a3a8d1f14ac3478a39148e28dc5208f07201645641eb8a45109e468c8db468f8a56489c3478de9173219e478383d705b6498a347c88716fd14ae295878d0d1e28a4443cf07216e0f5a347c52b077a37a434785e70dab2c142d7d00b160514ae5718a1f08530ef41798ad10cda1c1c5758ae50cf2402c86891cf15d20f7c31986bc87f7041421485a30a560c2c5a98b6d17262e1c51d8663029a35e40b3915908de29cc36a85af1722237c4dd430ba286221c1858a2f0e0e0ef4585816708de15c42a783fb164d221e51c8b8116ea2d343a8c3bd14e914ae5788a2f244e37a45854429820a168c2958887085214ac33088a30ea2059c8ac846f0ae216bc24583e30e6223d44d68a5f04a2237c58c48a38e622bb2443c1050b4614ac54c415f969228d45a8815f169d1f261e084928a57420440f85630a562b8c3c6ca2115e61d6e1de8de88a573cc4282871104ce3c1c1dc852b143e)) (q (ReplayFast.packedGroup 6 0x11bc3368551109e213440e885f10721fec59081d10cfe184c84940a7869a124c00480a707e609742a390b707ba476418f816d080e121c7c040a7807e2bf401f834d014e0d3401f849300120fcc12e81f515be0f748ec87fb20c606a45668b21193a45b460841a9a1ae213c40e81a883f310ac8e441f5a60a1c3c56f846f0cda435c42787fb103a217c59088f903522b340e8867f21d64754106840a83a32c6c81591da83532c849798425265e40aa004c03f069a002459481f503a22bf426c86dd035107460e881f58a8e10820e8cafd09b21b7456f90d70c6a213441c83df0dba01dc28187fa801300fc594803f00122bf2085c24708de1c1408586b30d6e21a48a8410b88de1c147d18635109e1ac47a64009807e0d342498279001207d44f784d915be11bc0fc83dd03a2042c03b884f232e14fa0e8c3dd09b22b7c23787c1114a212c2a88b5902ba06140c3853f14c23dac58d88f90ce6185c352869f20c209040e890e1187d07e656f856304ae07e456f8a611ed608768048b1a83f311bc36e84d907de2f4c0ae90250aa2146442688391f0a140408c902b201615ba0fac0090dba0d3426c803f03532b7c86b8635109e27bc085c85f103a402408541278d96041c2a7410b963640ac4604009869a00fc00480a78ae22bba004c34d007e2f2c3828009014e11bc86b884f209e0b9c59083dd0f6227bc60489af04124cac5e88126814f00fc56f40098dba0d3426c803f1796124c12b8adf0c6a28b40048bd300ef27bc1f38a608013435c4298793109a200c427846f0dba136431a815d07be099c4f78b2107ce29844a683b900ee2bbc08386d1223e13d40d0819d0a42147406581cd0f2e1d843ff80950012106203bc877103a2044260821d0ca612c4209829b175e1a6a01fc34d092600fc03b80a71eea0c044b7815d07e63f5c1dc89b11e8e2bc2053c493060225bc0ae8f7507720fcc7eb80a713463d1c57140a789260c044b7816d02ba0fcc982825d0aee151c38784d90dba1cac441884f109a20e4085846f0cda06a433c84b3014e402458c40a7842223b430e8feb014e3e020d4c493060225bc2bb815d11061d3444f872d07e63f5c2c5410b91b22b7435a86790c3a3fac32780a799863f7a03bc493007e0fcc12e834d00ee029c8ec83dd02ba2bfc83182ef021615dc38284d903521edc3a68a2f113e18b486286e5132506a626c8577146e26dc53586590dca06a2053c34d007e01dc57f8ae1216e1edc3a6889f0aee28bc83c8651164501de249803f07e609741a6857700ee47641ee83c902ba418c05391f50e5a1d3444f81f9218a22f40fa89aa83f30fcc83188c5145207d62038c10814f1ad418f8a1d0ae62af203bc49300ee029c85b87ea814f099c1f99305052a15dc3828547071e136436e87b70c6a213c3a6872d10be42dc3d488f3145218b417782f112de29741f481c9203a1fd458b921915d6442477387c508563d6c08384e7081a0b5c1688d2880ef42dc35a403f869a124c01f8077014e2bfc4f88ae10f6e1d3444f81f91361029e952849280ef15dc03b8ad3014e278c4d181f503f311bc2bb87050cb24b342c386ad109e3e8a0fac46f0e0a227444a88490a921adc35589a2814f095c7eb83cf1fb63d4c1ef815d23ea1d344558ab122a101de2bb870509b21b74395872d00ee11bc3db8635109e21343a683df1072227c7eb80a713da195c4d640a790be0f7c36e8503014e27ac4e582110b5e27a2053c3e70cae263203bc4d90aee277c2138077133e029c3b28ad0814f19bc36e889b112a20e4450872507be0f9c2818a5080ef3f5c7ed83df02ba162201fc34d007e07d457f8a2f15c2029c593900900ee2c72053c5770f6e1d3444f90790c561b3c1e58fbf109e217c40e846f0d121b9c80580a7141610ac3b38f5b242212bc11280c908ad029e37385770f6e1d3444f90790c560f2c4268803109e217c40e86cf1f7e136434480a70d722df2053c46f08561d9c7ad90df095e0894053845683eb0d3401f8aff145e15dc3678ae10f6e213c426874d10be200c44f90790fe619444bc8b7f09f2104c2f586090c261d9c5d3403f869a124c0fc841f14420f2c39588e115f6187c560900b15ee1b6c0fa8a5505e200fc57141f587de0c1c94f83b115c605740b58f4703ea268a30fc3cb20ae2b8a20fc57709b21b7439586bd0f6e18d4427881d10be107c98089c5201619f4513441f8f6e1d3444f884d1006213c42f881d07be13642bb87050a8e18b47af90c505de0bc41d8816b0c3e1b547f58413083e447c273910914a51b564f690090cfa2c6230fcacb133a187c52746bd943a1b7426c870507961b3c21389df20162b6436a8a5107de0c1c35e83b115a2095c0ae8f47133d1b5633783e705e2430c69b46bd8aee2f4c568815d0a96213440186b99256447a0fcc34d09261fac2bb87050a8e136436e86b50f6e18d43a683df0e5a1ea444f8a2913d623cc7af90c50c5a0f9c56489ab05de297412b83b7214240740fc8ee702d6348c946840f09ce026487346b58e5a2b6a355c6591e9919f621588c08c5b227c36790790c5a21c232bc6590b0f161c96645af88561baa2c3c6ab1e990d3613c834d0b462c221a6c2792112161c24982790b461cb456a829d15e62c148058b03069a2b943b289a504ae0f3c85b8f5313ca3dac52b434d95ca) (ReplayFast.packedGroup 6 0x2f9433b872f20722a3c7c4850f14010c1e5b782570e1e16dc33b831d07de0c1c327901d204640e47dc92d70e92449218ec72f161234ac03b8ba2861b0bdc4c58a1685ef0f1c1de83cb133109a63978a2c83e302345028c8d0b6e02345028b9b03e21b74598873515162c1451984d91106141457541f9838a47fa0f8c08d140a045c2db8b9b222a07c458289ab15923ff432d808f109e20443d89121082607e44f5907123e217ba0fcc3c7048e470c77041f18e6a28120e7c6dd017220a439a88a115161c7c4f5419f84e62a0208bca05022b171463a408da0de0232089c47501573e047cf408d940a16dc5858113022a3c1c4d88aff09b22c8c8748acf08ea28bc25483d7071e09244f88eed15e2091c2b583c711f623fc28d86d1020e02e4311882f105220cc23984710f621eec42f88490fa24cac104920503ce079404681610e8e1d142f687f50eda182430980ab163a073c80d83ea822728140898a91145e2bfc38382f3022e402c58e83990bce45f457841178226045c5488a2f05e60ef457f8709140a2c8c2db8b0b0ad613640b391f70f4e48141ef8875109e214c4088f9907364a4c31986390c7e27c405e91b90b422b3c16484cb091e49f434d41178226045a094c9492409011e413804702e604a46de412788ca14f208bca05252a2ca45488a2f15fe160c17985b71616059c9028f0b0e9a0e6c44f830c822b17147c14113a22a044c053c0a71651044e50285b704ae1c3c2e28b29145e2bfc58586cf1f7e2b3c1628f82806f087401b87168217136426b8ae2806f281410e849304f2168c88a84070772158c2c9819f006e05744b592190216045408992450792045c093884f10a6196c04788110f2612540d0841303e23e042fa933483e319b40fc8107138a2884804860b144d044e2ee8112821705742d18703071e402c0858abf157a286c5608ac3158e4c4c26b866d0da2041c36e848b248a179c215890f109e2134311887f103a217c41c852105ee19f43fb8506821705742d1810b09760f244278811248a0c7432d808f12561252085cad5134a288c5798ae51606023c0838feb0856116c6094037843a09e42c985630926168c01b81150bbe042a08acabf14362b045618acb0da2041c922854e8217164c134810b022a009401181f08217164c2b185a30bba044c9228117024e196c047810b07e6448c96483850c1e102c989884f102212542098cba8817287c576836714a5042e093808f0cb607e4989884f1022125420990091976042c96441f995c62bb4036900915d1049e4c389ad1346268411286d10a9d045e5698a1d15ba049c5684113934a288c5798b0715ca023c083851f182d00de13c85df043a124c13c8593006e07e471388fc806f045c900811300c200da0fcc6e70d12164c2b185a30e221d042ee88b1182a20240fc8abf157a286c5608ac308de1b4408386230d1a147426841f98dce1c44344874110ca1e7460a900b0b4607e420583f30831102e1dc831d0816042c20cd2c90921042e336865b07be0fbc0858a711f162782205c9df15a2091c43c861d25be213c0f287e6863b267c4d1897f135219b430541f995aa26945118ae50986023c0838c031fce305a0cfc5930ac6168c88a84070772067c20581f902ba0c741e4884f10221cc456e89ad1ed22b2a0fcc5630816177c0fc440b94522be45828aeb1656049c58f41f983f209a60508021003e07c20fcc56303f24c1408a87311532364c60a41f9883e1cc454c88a3135a39fc565419f8b26158c2d19115080e0ee4387919904d205740b583a3075225ac205831d0792214c3c981f90382067c0ce8225011e2afc0838a1a844b261c08389a083f3168c1dc85930816101c0fc8224881728a458289ab15923d7457541f98ac61c0c18e92450792213c408881d08162af44ce8ac10caa1b740fc8f7d158d102e2058f6922ea2b4a205c99f13464bcc7be842b13510c7656a89a514462b0c5728f69011e041c3c742258b26158c2d184070e06102c2d183b9044a44248e084090be908962c984070ac6107c1e4884f0f62204433082e708321084988831d044a277218ecf69063a277a210c9a3081a122a20fcad5134a288c56185b113c9106634c869125c623a492283c9109e20442068f670fb110364c683e712fd09a62ef870f23320ee420683f312de448c2958c0f05de1c842ee86fb0dee0d8c8fc8ecb183228a458289ab15922bac0478107175209a2206c70f2332103429580a1073e008400e9154881b0b9c2b187031832102e5148af9160a27ac4d58adb15922bac3378247011e196c0838ba90e95101e5708a2f15fe26c438b85630b26163c5678b0b15e24514236808f0cb6435c36881072306213c3118b231022147c2b6892b164d0fa616689e0879349142a685510aea136456043b187620f240c8817b18550f266e4817718c50ec66d08e0b030a30ea1a6cc6b05d30ba40c8817b18590ba61748da2863f34cc0c68e0e85d3061461e42d79eda05e40c78c2a85a30ba434f4225959e0f9c527421d84f216ac00441f58e5a27aa0e8c537086906a65118a5706ce2c1a053c3cb145d002613c85ad001100fe1238386801300fc594803f15fa0024249834d007e029c0d48679060225bc0ae83f304ba136456f846f0cda154442784b3043906a657e830112de057426c86dd15be))) (q (q (ReplayFast.packedGroup 6 0x214c4018f99017227840f88a8084d32a145828ae5006202e437d883306c61f443d041cf84fe3e9c805925507be073c16481e6839f0a945424129833e058401b808d0b8a14ec632821102520fdc7d3929b20821cf4575412998ca084409483fd1f4e1cf40e7412998ca08441c2812884232bb48208b0682531b5c365812906ce0bc45f08bdf22fa2b943a88a8084173f4c56541cf960a2a2c3a88b1e833f16e40b0c037011a067c0b08a2f0cda1b740e78a230ad6079439a8425085628a43008a26839f067c0b08a2f011a00dc0048a1f0dba146c39a8a290e2e402c2c88a27143610ac7ac8fe8833f00dc0b08a2f0e6628aa0b0c08d006e17140048161039e14ec293820b0afa02e441488a104221b7439987c1033e2a341f183e5084a10ac52f89ed1da22c62108c1070e122a44593870705e60b2c8cc8bba84171aa457841cf82c200dc0468011039e082c28d80b9208220a458588230dba1cd41348ef884172bc45728a810dba15ac13987350851073e0048161006e02341378fef017220a441188a109aa082c36e87c1033e109421581cf1e0e08441eb8a890cbe42dc4f441cf8e6a073c5458b1707c63b4452e420b817220cc3e8882f103a2a4456787a11fd20d8c1058b1c84df05845788a81006e1b7413980090e6a221c5754161806e023400481610a4a09bc18a90410e662bc218ac733161509be373826f1cf60c1e39981f684df4454399826e82c300dc04681610ad613640f3884d100620e405c8af115da1b74336873503ca2bac215821115d1058604680370012058459388f715da2c1c05c8171105e20a440888a10f820f7c88a91dd135a3bcc26e8aca82c300dc046800902c22c2c57286dd033e1cd4134c42508562c143008b0282c309a488a900b1fde0e640b080b9033e20bc215881113523bcc56342699fde44541378735159226ac1348aea84df2bc456789b104d302e48428ef282c3268457488b3157d046e6a98e370312321a046c08d0022287401b85b915aa15ac3828d0115a21b4405c81071052188c424863b240a49cc0ae8a7f221a2944372811a811b00dc008808d0b8a170a046c011006e17148ad8011143a00dc0468ae10dba1c0c568819f22fa1cd421285e715b6180456c408d85e20bcc528836b14fd00de00480370b5a09e201bc0371e0d00260468a21011a28b4008800904d2160c0468161144e1b84215866904de079451141618022002404681610b8a1cec39c8a29145610fc98742ef82ce453c7ce929284e3405c7d6408d802202340048afd04e21ce457d4271811a2bf4008800902c21cec4108af884df16e40b041f1849e125a046c011001209a40b0808d03e2391454782f30b7201445848715222e136442991f71f320f7c949839b1f3627bc3198b1b0d0617fa0f8c3f70b723e6c0288b0920562c6c37081f0811b09a40b080110012160c36783cb0e761ce4138826f21b62a3492a8a5f0dca0234148c5b9160d09be2c1873b04e216e413783df05221edc164c84d10a6200c7cc80b925a22a02148c821160909c61fb85b904df3e6c7d38729160a2c5c32e81a38dc2068a134c01115be004400481610e761ce456d882115b905860b08a2d002200240b0872f145d09262b587a683e319a40f241e78ad6435a0d1c42b03c9058600880090b8a1d54008800902c2068c3978afd171e32f40cf8aee83cb11bc86b9065109e174c8e541a382c200440048ae115fe2c741cc842b15e2067e05c90d31df1058600880090b8a402c63a407780ee2ca2008c5c1002104a652b8a4b077a023208dc2f122f902362b5808c81570f144c2408d89b20bcc0b3812880230044502808d15fe1ccc57d408d940a00442bf85c50eaa19dc04680ab0e661b7451588f7135a0f1c2db8b070ad6046c56590050a4e2bb416480b90da2041c41788290c461ec4424863f0c6209c4441927303ca057454690a71e0e09347cf411b89b215ac1e38ffd011e1f3442788530bb21ec43c986a503460b24835826f0c7a0c5418c829081572814008857f0b8a1d543848677011a26c45938a2f0dae16dc585811b159e11d48028f7f058a2bc4120928f1af22a4485380ab1e0d046e26c856b0d96149436b83c71ffa023c3e6884f109a214c2ec87b1105a1e4c352869f03460b24304826f062e1bca08bd13d0f36285208ad2e3160902360468011140a17143aa81150e6628ac57d86dd0e6617143aa9115151a197c85b89ec822b00445028b27145e2bfc0fb86d70efa2a441de85b7161615ac26c8167136a4812046c0110afe2812039c66500e50046837801080a3160c2b58b08802300440468c8d1409004608b8a05011a1b742db81f108ea1c0c25481150e6a1c5c7838b05145223bc47889ab066a2bac2b183b907ae136408380b910b21b441248829106620c408c862313d6212441187d1016e18ec239847121ca3d2c0f383df07ce1d740ae816100221d1c9648a5d05de202c3c28ddb06c2046c77280510be210ba08bca05011a1b742db81f108ea045c2d28735222a2c143208a3312e6067a0f8ca050b6e17147fc8a05011a16dc0f88269060e30243978d2b151e26bc429911705e61a3a183cc0907ba1cbc2e285790b322c245668d2b135e023c3a68c73016e0f7c43d41f1940a02340f885b7060e0c741e4ce45142a0f14516431d87b228142e285790b32) (ReplayFast.packedGroup 6 0x362c580412982521ccc5158b07151a15ac1cb4129961627c45178a910252222a18fc4e907ae0a0400485bf0b5208dc23e85bd0b66151c0db8a771f4a122c14581a9063d151e27483d7050200242de85a90b6616fc2c5847d0a8e3bfc0dd8fa509160a2c2a6458b8afe2c4440988b68a8f11f40df8897080113a67838046846f15fc11b448ba2b624440fb845708de1ccc5158a8d206a297a023c047001216fc2d48c74814f47841d74047801216a405385fb008e479437d4047801217ec2ff80a70c0e16cc04f85970b7e151c2f88d15112606dc03d80df05b60b842a78047041e47b4109858b09161bea023c0470515029e00485a9014d060669d8dd303023ada20cc28b083113763f987a90ff5029e00485fb0dce16cc2cb809f0bfe029c0d381ab0362181c00484fd09d217d47408d9109ba3ada053c0090bf6181c00485fb0b66027c2cb860b036e06d40d985bf18ea17fc37384fd0a9e151c30b83c918123154053820f1ec61cbc03b46179d02364426ec22d09b9182e00485fb0bfe16cc2cb87710c0f012437d45ffa26a1bea061c73701862c3a23ed00508fa1a922fdc0090bef16fc3aa45f587920bd46044163849e058a2b7c56f1b0a363c1a38e608be303043b845d18182178a227c44f261916c62ec85d7190205dc55945af9b2a33447538e671c063a222d2d3210b43175c0c490ca8b3f1b0c977458b808a341c46788d08b1330542e985d92619161e0ec8e9b0c32086a2bdc177190d15de8268e03204115ce2ec85d702ea37922b8cba51abe39b47018d988aa3037c2a8456f9b0a0d141a18d728adb40042f94551853e3e220ecc1df03b1153e7c68eb68a9b3cd40d4c1a90ad60c722a4cd6f1a0e36322a3cd391c2a062c75142d39d463a046678c73045a0b4a29fc191031a2fb2297c841195914b67ec81bf24ba09342f9452b8ce613e218ecb11063a289228ec6d30dbe297a282cce31a360d3c69945038516360220ccea1083239da27cc20f247d05065fc8140843f37b46fb821f1bdd137609c84dc887f10fc5124429885230e227ac96f04ba075c26281e084e731cc1398dd889d33a8c69c817f1ba112867b784a0861b094c186828c800b046c96e8a4913ea001448444dd868a334a18bc6c309c20c5a1c1c12f024a0e0a268cce91c963d9466c44cd87ae0fcc12c44cb9b4e060468444c3996a37f46b68e151c06382a0a0c1411aa204ec66e44bb8bf64cc2227c44f182e05dc67e444f831205d461a44298852301c0bb8cf0885306240ba8c288817102c6d04335866a10a2213c4271c621144714442788aa113c715430da1da15ec0eb42f7884e386a055c30d05ee02aa259c1451991108670d84211bad12c68d98e56895f35140bf8ddc88f7493423d84a2892f29fc56e924714a11256786828c88b32ff422c8cb2892311542668faf0595123e52c8b151602481c56b448b8a6a14cc94644878c2617aa22dce171ba605d469d44598312324a22bca250c922c5456b8b01072e2a1a21fc3bd150d10d66eb8c7102fa34fa217d069267a3c4a214cdf11c31109e9418dd682cb05ac0b244038956100a210c17718e1107e6378dd502ee386220ccccd1b1e380c730440d9baa34f40be8c6e880f342c6b48e290ea638c42038780881705fc68144078eea1f4a1f5c18318850f9e0bc818f18650e5e2378396879710344d843c78ffa167a1ccc1d701ba49ec84d801f098a085a1b2c52f088d0cd619a8179031633ea19acdab02fe342a0b2c16d02c90c761b38a588633398c75b82a1199d0c5e03d83af02e50c566a48da485df2b2c1b38a4e8597115429642c989d24832152c065253900de17c8036853f037c1b291b084e705f46a0426f8b2e44dc639817d1bb109a60a88b46848b018c7e342019a4a31640be8dbe83e3054482e41cfa32a055c602419f8cf23a420b0c479120e2f1205cc05725f102960be8d52807f4b7c1419262806f13648a040118dc24c22004c037017200fc0048011014a28845698fa71e0e0ffc1fb85b907ae278c0cf8af282533e748a740a58b8a02e401f800900222b4c57f812915f61c5c8058af702c244540528ac10b22170a052c9a30db61c0c336846b097e3bcc32d880d1142205c43387250962091414f83df014a278c33c82c723e24b7a0b0d00b15ee1b6c78383b914422a0c1eb8459216e278a094c03f0e662bfa05cc03f001200440948af315a62be405c8041020a420488a810b1582460c4d140b9801200fc05c8afb15f20044569812915e6288438485c502c2015413f89e3033e268c17382cd1e0e1c5c8cc85f707ad067e88a8f0715060ee40cbc2f305dd058601f8c68817302e402085ad007e2be43988afe825316e401f8c690b46010205cc03f0e7a2be2046c5c90ba231140cb8d0c807f00dc046800902c200fc0cf8a2308de079c427884d10a6207442f87d51f3202e413f89c50ce204a451484c7006212bc37d842508560d8c513867b1f36496430383df07ee28441008a150dca0be41a8412984fe27148059255144e4c6450840b994561cf45148fa707ee285492a8f0704fe28441dc9276807f058401b808d00121c240cf812904fe3c1c1dc81cf07ee44547d38f9b233207c4382846f03ce213440180b913c22bac4d08ae90caa00fa0f8c2e7160a2b9408a80310a36041c69641cf84fe073c13481e7109a)) (q (ReplayFast.packedGroup 6 0x10fa04bc0090b52011c0598053012d02ce0ad90bb0719025e00283d7001200141de85a90b7e0cd408b8d5d0ba60bda029c20f0709001600485bd0b5216cc2df804709fa099c04b8035034e06cc0da80b3024a00143849115103e3c1c91f8563009234c437b801700de1654244805305061a7422384631e820d94343829505b240b40b585a508ad05ae5fd816b047a1d4c64b8d69183608bc6b34053801216cc00291150166207c2d485bf0b7a025c02380351e0e01242ca84890dee34c403781b3034e0504384923f0c8e049437381b5036e099c27e8c1f051a17a430e848706ca1a1c14a830d067e06b4029845901521db43b587830ec2048404a8c2280a7175c7f280531086112c74641ad828205ac11e8121192e3594054876b1ad613b422891a082d7300c1e38c8880a7175c421805306d1001609280090166025c0da81b3036e069c02380350b5216cc2df816512c20f6402483a7041e05b412b8597013e3ce463a8f63000a0a0c83480590d8a411c9878494800b307c6978587000905962cb8d14824b002404b85b3024a1c2488a81298ff2452a092c097016606d40db8047001216a42d985bf024a083c09484cf0b2e027c63a90031ec642c459d812d93de27c439789e68253083c122916b04ae05ac03d81b3036e16a42d991ed062e10bc02c903102ca165c25041258166025c0da81b7034e011c01a80090b5216cc2df914b07b20f2407e8c751f7a3d8c2cb809f0a9e38746dc8f2d0bae3af2002ca49000a0d3c48440b3812e06d40db8047001216f42d485b30b7e0e1410780b307720bbc11b40b3801216fc2d480999e0e1d5204bc0090b5216cc2df8047024a083c04b81af036202648ca91630172037405987091e0e207c0f880490b2a04b4025812906124ccc84c8f6f080a128a094c6c3208e07647bd40b381ba0f6494c920318e9026604b8047001216a496740978012049410785a90b660ef4096843f0e1204a4783881f077201242b186f70b2a11f404b844f013201742318c150946174c7b787a50d3209548c2828312a5026600481290b52049410783bd087e3c1c0248709103e16fc2d9847d012e113c2ca85630772011c04c805709ea06b40de80b31b72303a0d6c12f037e012c1ab835524b606b4823409980121bdc023837d06f63c642459332812f00242d985a90b2a012437b85630772011c1be837b0b7a16fc14482810132127404b864f1e324ccc274848b808e0df41bd8009041e16a42d985bf205a122c68f44e980ba186c82389530d0d11f600485b3024a083c1de843f0252207c2d48f070092165437b804706fa0dec31284e908fa010c663928d1fe622e42f4828c88fb002409485a9024a083c1de843f1e0e0124274844f0dee18942d9881f0ac60ee4023837d06f613d423e928d0e92038a27ac5d3182913a60948009024a04bc10783bd087e16a478380490dee18942d9881f0b7e16542b183b9008e0df41bd875f013206fc816848b87be11f446e890111c6156c46a447d91ae2324482896d121504a60048125041e0ef421f85bd0b5216cc2df8f07077208dc85b8128887f00242d483d90be10ef69008046877700242d485f6824b00242d48047039e00242de85a90b6616fc0238125222a48041c28f07103e01242b185950776113c60a85d308ad0eee24f82890bdd0dde4868384824b00240238377024a14341c291f90ded0dde00485bd0b5216fc023920118ea0ddc2f885d10a5a0f621bbc047070a00247de83df240216f42d485b30b7e17c4060809f07b201241cf86c509a62fac247431fa442244218ecd3318ce05f46e642118a3a07da0cbc5310df5011e02380090b7e16cc2d485bd0352065c0d781b1046e08441078f0707720f5c177cf630251084602380090b7e16a42d981a9032e013c0d881ab035e069c2de82ef063e084427a854c85df445418f4211a592013c07091e50f9e0b942a1867912de0b1c34f86c30ef2145a0d4c6fb00923c1a0cbc1970422002410780470b7e16a411b85bd0b6606a409482db1e6106a60d4843e825304a48ad41a985de1ccc0d442ef94560ef4546421185de00242de85a90b6616fc8ad81f70a3a48641648971162228ac5838a5f15da0844178810704e2175c5da42ef808e00242df85b30b5216f418f9115046e065c8ad81f706ee11f47ec848b0c1e0c7439983bb1456093417784bf1829122e384919886ef47bc79e8017049a0dda18fc58b091506a69138a90832f00242df85a9046e13a41dc85bd0b66456c0d4820f07ae42dc094c1291b720ba458589f1145e065c54842e98e662a341f289ec835300242df85bd0b52456c11b831f09d216cc0fb81a9036e06d4174854706ed0ba61dc83d7061a0a2c09441a9801216fc2de85a922b607dc11b831f0b6606a4245837712b23e020d4c1a905d1162e2b1881e863f00242de85a90b6616fc0238237063e083c88a86050a8e15360fb915b06ef0eec1bb454787e6151a1ddc66d0a3a1ccc1cb8a5f077627b22a3c25d1f4911f600485bf0b7a16a48ad820f03ee19b428e82370b660f7c1f987251152229c42f87d5072e2c445128a5913ce0bc43768742872f22944258733160e4c4c576431f801216fc2d4823709d20ee42d9847d063e04bc1cb81bf22f61efa1cbc0090b7a16a42d985bf07be0fe4094d15b02522c4454389e7162a) (q (ReplayFast.packedGroup 6 0x34d2062c001023600540df82f707a208dc38b85951aba16cc2a9853b06120c340508e270146485c880801f0d4e01940e78679021a100492d80c4861b040c19486c48613149c6ae41038a76040c6ae4307860e0c7a17bc3db07ee1d52177c785264d087e29d821e859701641a042978a76040c6fc4251846a303a117c53b046e357433b92170207149c227408d8a260ae200ac001002a0cbc19480f1011a06dc2df85bd0b661efc11783d1020608dc33c854c845f17dc046c01500020ca492b8041011a16e411783d1038e1b12117c20517d505560aa8bea84173e6c105873915be2c2457e806d16350236000801501e21d541e88cff0aae170c0818677046d00560008015011a16fc117820507a20b2a117c08d002a155c00082050a760f440e381b7036a06cc2e08041238e3e6c11783f10d261cf447a8b07151a2c641288adc845f0f444138f9b0886071c36c8f9b238e4af43e3932125b6149c8658459031238c46fd8d6b1c5e0d3c2558a50811b00542ab80010eaa0f44094808c81fb170c12b8236811b08dc00a855700021d541e886d9036606dc04685bd045e29b42a6867901fa3cb43e3823583ee25c44728a8c845f0bfc27c852b0cf208d2046c0150aae06d42e18677011a02be92684751efe12f43088f48811b00542ab8594802b046c00081b719fe06d42dc85bf0b820104046871707b60ea400a408d852e02ba00ac3db06023e6c06188990cea005411c808d03d641241728f0f058d0056061822f1e7234bc7d2829b002a277c4f289ed13c601b44f442d9984635ac0bb8d5885af1a7432742d39d5603142ec8570859716e43858128852f0a5c020427184aa183c3538c1504e217642bb842884e317f472e907c84df0bfc07d41478c961b12052c143028d014664380a51bd500560288014823700041ea811b050e09c4137429783d62faa08dc11b04de00041ea85b90b2d046e1378297023606c47d3827f2315046e00083d5079e09bc08d870b0b7e01041a48bea84172c1c57d8b1904162b7208dc5e3018619d46f1408d811a149c08d429784de00041ea8271a63e030a137c00107aa1d5207ec6c101fa040a131ce311bca05d46a642598cea4b1c35242578cee4b1c802424d8aa21a92122ce231bba05dc63c423d85ae3d0a0a3c139028e35aa11ac41506b508be4fa853f1a25089666d9118822f0cd475c81cf2642174c08b421f963e2be45878a330a4a44620b1c1631d7216c466d85d307d508060f685571a2904960928deb0af638da0f8c17d063a07c4310417d9bba31e40be8d4483ff32ac5fe817d192507c637792f683b330bc606818519ed073e2b99320835b06b42058179031633ca0d6ce011a4a05d46df416b896632fc6528e1282d331bc0bb8dd482cb003c01840039966000c715416388421f7c0c781791869056e6968dc702fa3182092c125186a06446d6412582f60614622411782fe36b2055c2d31d6d011e5eb8bb317ba2f3c7018bbe806b2b844f88b0b15e2058c548400985360a5c2974005869e1f0a000c047001216a4000820f070a02ac783804901561c5c0048001041e011c1c286f7000a09141218035121a0bb2083c4551f620b2a01ac00900a6011c01a8001041e16cc2d480050b2a158c0da81b70b7a16fc1bb8117020e09647b0867f14b22c5456b8a251602247c573410794b22c5456b8a2516022b9c17886df020e2edc1384117808e0024000820f048a014c00280af034e00d499085a1008e0024000820f048a16a402981a7006a4c840db87c7000a02bc0da8c1f070a02ac37b8f070e1e0e9c28881b30b7e13f471680bf022e089414d8125096217a46f981690806417a092cd7513d5045e6708458817f38242e98e06816744a42e98cb91c1102ae0298005001200041078047048a02bc0d380350b5216cc1ee81648003014c0d38047006a001400485a90b660f5c05580470166000437a8009000a0f5c02985a90b7e0dc47838a068003001408b83d700a606cc0db81a7008e00d400485bd0b5216cc00080ab9e0e0592000c3d70db2209c057837100f6452c0328057048a411c82d88071d7200049998417087a1a9c8898258812f34b42eb8d0280a700242d48047012e014c055820f240202fc0248124817f00240238053015648041078097000a16a42d981cf0bc61bdc8fc80590b2a02fc765824d20c102fe04b8009008e014c0559201041e16a42d981cf0bc616f437b8243070647e42ca8059089e4b4c122825502b606fc05f8c150d32174c58740bfa016093405f802104c610f42cf83b682b7025c004804700a602ac900820f0b5200140ad81cf089e243427a84cc82b7002402380ab2402083c04b85a9024b073c0f640ab80a6025c00280090b5216cc023836302b6012478380ab0249056e04b8005001216a42df8047077a0f5c08b81ed086a06c48b18d810402103434c85d31b72225c5874125813e09ba029c009008e014c059c0051e620eea04bc0090b52011c76b83bd001216a404b80b300923c1c2f840b38012025c1de80050c0a16f42d485b30b7e011c27e80b30e1e083c09282450dee3c44051824323f2007c7838717070604cc0ff8563093e06fc68883df073e0fcc11a902719321d6436284d3091e4c842b98427043e3e1c3c2875319ea35aa092c009077a00141ee85a90be102ce0028f31077a) (ReplayFast.packedGroup 6 0xe4c1af41eb81ce042c1318593128a24c40738263221640f449a82571236245c4a0836705e23c1c1dc81eb0b5224da0f5c8790a3e07ac426410b84c6042c105c94503bb24fc39889408217098c0738593222a042c107910b22121bdc84f80e70b1e1c240ee410b8b2624c48859115128a16a42d5820b17de1c1449a891b021624dc49989171f161b441788a7911ce3df449e426384c6020a132c6530cb626aa131c0012216039a11ac967124225740a6892c83ff0f6411a83da827708b416a8372825f1bec19087f081fb0f8c31a40e781fa08bc073858d1271039e2d680e681db10ac49e40e7845e250c1178263126a039c09784d70d9a158c0f8900b0b5624cc493893d20221b6c3a68635113e07fc8ab8915216e244a073c22f04c624d409780e70b56402c26b86cd0ac624f42f386db1266404431a813b109e213440e885f107216a423785e7071e135c2b18937085619f47ad80110a0e0d2c29080ed0fed098e117894484b32474136895084af1b4c36f892484a308e471d424d82ce0c2a122c943025e251211ac25305b638fc28741c9962e07244f5422f8b8a16a410e415382a60c9436242219eee245210fc92f07c624920afc15f1345084636986dd12cd082e330866d12ad07fe1f2892683e3039c4a241a987820c42005c137001500161108004832f065c0d441eb8d960c6a09dc6cd2025047e09d811e839f15ac760415b8aae004a0aac0011275014e8858052828f0f14546412f8e562502095c06705d9012629880488237332c49f410d917e23ca081c3f70b8503f62d1859a81cf24fc3968942818b442c00040838b8a16a4249404387820f4a013c0270086031400186750e1616fc02080830aa21dc495e8c5d17d503160008003018a0c0433a88990d4a0dc489882e122921202062c6750b7229dc8a5932922621a92059c28523ad02be2f98bf2814b006402c8110811b064c5e68bc3030e2f22013c003004e13448cf85b90085009e00180271e0e0812041d31f0087000c04c4027836e000c02185b90b8216fc020800300861c5c68a8155004d010e38d8754802b22b46478c6c8007046c00a80430b7e08dc000811b0006069c02185bf0b7a16cc041804f011a038417291bf015d023604180430b6616f42df88970a99020e00180430b7e06c40d781ab034e000410782ff1e5e3cb48d68ed722c6225c6fc806b01060ba457892b1164d020e0ad81ff0536020a035c6210ba605f2021c0030362013c15280010086023403583331f3618a42f6408d8006013c046811b00861f3c0d881af054a069c03585c1014a0374897927b0732426c010801f1bc210ec4008717093e0d62052c003054a013c08d87cf0362069c0008f9b0c52039c06183d10d2502360018043036206ac000806b1e5e465417f8361065a496425d85ec80d7010c2bf80408087000c0d88fa70236000400181a70086038402782e5237e3b3c79d815100d63f448c781b1046a07c2021c003235a4c7c03580030362069c08d804301ba44bc12b909b0b863fbc6f04043912e000400181a7036233fc0278fd10082463c0d7811b008640142e18553014a0f44293808c814b0f6c6f08301028d01ae92a800300d6458c00081b1034e046c7f98de10e2e401462085c2811b056c0be885501070ba44f8406b800606c40d58f2f0001010e2fe8e5d0425000e08d8003002b1c247e54003811a16cc2de8003037a16fc02180150236000404183d100d63cb4052832f0f7e02be6ae81f70422125c11a839722a102962df8d5d0c0a1622035c303060a0bfc035408d8a76010408d80030c0a06e40de80150002020c1e8808d0b720a5c1978f2f044a1f1c755852705b20d14525816714ad0236000811b002a000c04183d10a7618140dc81bd0612040c122832f1e5e08d2041c1bd0eaa17040618de10cea020c352403987b63784180896f1929000e00a8001000601140dd8039011a144c2df85bd0b6604ac09786c5060601ae194823719fe15342ca86791ede193c95c82508073000c9118fb300820054000803907a201ac7f780a50b8202bc12c821f0a4e1cf46c38262815f488c14b40a5802a03f4081406b800606ec7d992230072010400a811b00d616e47fc406b846e0c2408180a11c4e028c90b822f0042007c353889700ca1f1c0e78263087604346598e2f016612ac4ef4039808200543aa80c30a4e096422740278ace082a001c06b002a06fc08d800106260bdc1e88717004e13f42df82371aba00e424f824d0cf2100417f8f2d0a22089400183330bdd000e0e784070ba6000c82f403980d6046c00a81bf05ee009c2df8d5d0b7a000438b8fef07a20ee418980af065e0ca419980390a2230845fd8eab0b62089471680a5060e0f7c19f83f922e6418466a8035248225c447a40af8b7e357411b81bf000230542e9844f1e5a0bfc20080890cf21a7c352846501ca1264796850b0a12151499f82ca804f01ac08d8015037e0bdc00087171fde0f44020853b004e127407e83fd07fe1c9c8d89249053e339c1328fc90a4e077c169402780d6046c00a81bf05ee3fbc00083d1015e0ffc3938297065203cc36284e7081e0084013927e815f08dc2e18677015d01ae00a81bf0236000406285b90b8216fc1fe83ff0e4e010403583490b2a2faa035d217182a174c227816500d607ac82482e504e2))))) (q (q (q (ReplayFast.packedGroup 6 0x142142c6af09e509ee2ef821e84db24ec131c261128902ee92480ba84c31ccc4a04259809204ba126c575049908ce783861d207a3b9c37c804906fa14f210ec455234d07f685480491df507461ce80490f45073e2a281a5809214f20cfc3130001066e8758604820f174c083418f8002245a0c1c167039e02dc35986bb0e9a13bc31f86370e3105660b3856b2409026696f861d1fd6039c7de903d121a108c04c9029003614e4914908a820b1b8c082415588ea19dc802924904f647ba073c61d01cd04c613888b48167037c05940e78d4e191407384a501be04c437b81d10df104c6353864501ce12942f6805900b6017443940e7a102039a093c0490df9041633582070f7103de2ec8d6a800f08cc00340af8b7e09e2028c6e100a102ae309908f0a161bda051c5bd0b5202ac05185b30b7e2c0481b8b1102aa02bc49d816718ea1c5c783870920f6158c0cb83210d8a134c8af91f7114a43ea057c3df107e48b2055c5a90b7e2c52051c5bf0b5202c44b88b7a8143096410e40999fd61b1481e84090845021e0d28fda810b000c00a407785fe43c47f8901d024d014621585e70e0e1364237887d09b621ac40c86c70c5d013609c80f706dd011e8608f07078500ce83d83c2802b000413880150362069c0d781ab009a026405080330e1616e478386750b7e234c2cc8041231e4c7c1718f3b1f12054429380508067013c15280330146011c7978157010d011e0518963009e067c8608fd10516084c023807701ba3e2432391bc80ef01dc04281831b82355c6538e031b6d00ce01980a3a2c63cec0a881fd067900ce02782a5033e43044b180a302ae0e2c01982ff0662438a051cf2f04261062050c01504e202e204cc01504e202840ab804d009e0e2c92a809881430054897804d000206c40d390c1035e09c43448f070786028c0a88f3b0142166446980aa8147013400a81a704e207641398599014316e43aa408598b630745fb8e03189901de63381831b99013600a81ab035e069c0d8827100020a9402780b9009a01dc0428381010d021600a81b10002069c0d58271035e0134027807701720a94042833702a2021e0198ff3051d021600a81b11f4e00040d390c1035646ec13881af009a067c145804f00ee258c90a804701720a94361808502a200cc149408584e20054027800100ee06c40d381af035601348dd8963242a3e9c860819f08320a2c05c82a51e0e0214019904510aa2fc2042c1590df501de8f291630df5013602691e522c6187437e404da1823c1c1e1912f23763e9c026828b18da374c0c2859d1d6d013602786791f4a419c30a8b72800f17f40034015802a01dc4b5804d22021dc2026c01500ee028c030806300ca028403e801d003e00844b58f3d009a497413880271e0e00042cc85530e1a16dc2d985b9238a10ec0988601015e085c2464077800209c48638026809b000495282b4802b09c40138f07000200540428f75254a01342cc84d1036e06cc7d388ad237601dc1e683ca810b005413880271e0e0004043859911a60214268818f036e06cc63d8fa723760f0c94a850f1231021e00a8271004e3c1c2dc83c3252a143c2ce800109a206dc0d988ad23762462042c085002a09c40138f070002166446984d11a2a2f340db81b301e23e9c71291bb02e60f0c94a808724d22462042c271004e3c1c0008301014e3dd49528261009a166446984d1188e06dc0da81b31c4a32d48dd8d6d259637f41a782a112fa023c4e6404d84e23c1c0b8859d09a100561388f070b3a013413880271e0e00042688e1d036e06d40d98579002a3e9c8dd82850b6e16cc1318104809b09c4013800104da134468a81b7036a06cc8dd828503363e9c0788f0711a61b640b98be51d6e192404280871f4e0a2c33c9253058e0b5c16f82dd042e4abc5af804d0c010a1600091bb1f4e3c1c18083af04ba47b40b892cb11a60c647318eb71b220d3c4ea89d30e5e273a138c001045f020c885822e84db3c1c2cc819b8b463c1c2ce85a30b6601042ec819a84c7160c7e6425980021dec24941f593de07d4506872d13e1095e06484ab085908e67f982c0846b08e4172421f8bba01b2108c23106b907ae5859057159d039607286a483bb0f8c52941cb93822a1208cc0ef066d042e82382b880db01b4073858f04c624e207ecf07065a17ba036c5ad04c6039c2c98563021607742d481eb01fa24d426b85ab0422249c10f811912a2251c4a5851f00da18d4832894f07ca10947688914823308442d585c508da21e4427884d0e9a200c455871f122a0fe4499866d216e41ec4898119128224dc41583130a3e421c0e58a66843f084426b8259046a106c43c8635109a087c1f1880300da433c2d3892281fb07ac2d585a9126a03f4878826d0ded03f626b80fc83d716ac4aa8965207a25ec2d486c912b625a436b851f100a4194209842b23c625d20eec26303d6095c0ee425984b224a212bc1eb0216098c073859304ae43c437b89350b5209b626b87051262249c49b891710f21b44179884d221e184c49e4257926a16a412b40fd924e246c49986df01f9095e498893f124e246c49b83e3097107ae13189448217098c0738593021607ac88a8945207a24c410783ef221604661088935122e250449b88790da2147c4268805107220b4209909d0bde17ac08c91f10c12) (ReplayFast.packedGroup 6 0x2c8a09ac7090e1631d2097c4e3082102c62ea80b0824316a409740f982be2be2079c29d1611035e1f3816881ab062c22d40cf831a153a05dc3530175032e31d8a66814309ec10240938b5a02ba046c6c104dd020e120813105d901e634b8092809b14140268d1d068e3392026c3450686337a005c54902ed001e0ec8272800b06e40de80070c0a00047eb804d050e4b9c0d7808300061b9c00285bd0b7e01242f982950016377c5f48d9705b2391c74580f31d860cbc194822701f23aa2005c0070be6013400180490c0a06f42c28287050201e406b925d0016095c1c0832104aa032c28882bb0936119c0988c7480170c4c0038605009a0a1c5de832f0119001600081bd009a001c3028fd70106000c8dd81af000a1c2c3868be9223a0a2a002c1bd000e1814026800101423f5c04180030dce06bc18982870502099c25b85f3052a03cc0028d5b1ada360c0ba81c5038633ac167800a800b001c302804d0502497425b85f3052a06f400080d701423f5c0418003035e0a1c9738005065e09547848d11019e089c6da8df502ea345a067c445007a181413380cf026e07e2067c445007a099c68781351c6603548ff4005800e18140268281096e17cc0de800101423f5c04180030dce06bc189828725ce1e7c0028dc9019e39d2002c0070c0a013414392e70f3e0a541408267000a04e451e82cf038a36ba002c03d052a1814133925d1c2a390c09b81c5005e00148ff8e5f088a0aec8d5849b1e5210e475640f38626001c302804d050e06f41338e251b2e0b647458137038a0cbc1678ea8819707cc15f809d0c861b12046cbc717b22f0451e8be2809b032c02680070c0a06f417a81af037236bc7128e1d1ada0e44090808d057637f41a78a4a811b181492e800105ea048411481af0ee2023407982928197000402680070c0a06f417a925d00f207040c987710196020c09081d10d06066c23b822901e600a2114c963055e07ca0e8c0070c0a07043b881930b0a1d541a4814388621bea090cd550515032e6ef81791d6d01360dc80070c0a06f417a80010b0a46ec0d78083004e030a005c32f1b19001e0de804d035e36bc126800109a20cbc6e88143066636d41148c3701960c4c6ef812106da1f8c3f08799039a17140dc80031ab646ec003917f0016148c0478deb149e07442534121868a06e46ad400786260d8c09c81210f0e1f9478f836d04ee37241178dbb055e001a117c223045208b46dd8db509f63722026c1bd009903e6075813909fa04743c4884701f214442d4834513ee3afa0bbce690a92365c1a38ea881f30c4c07580f90dce08bc001404d809a31ec0bb81af1c490136000824d035e1344197804d04cb16a4001825780921bea026c24d035e06e4268832f069a0c4c05085c500061b9c0ca85d91ada03ac1a2804c849b06bc2f141458f0a034e2248256816305140698529016212420d4c5b304f1029612080a4831b42fc0c681991c2d062e16a8179031633e2039c073071e00ca039c31100e6093413286650cc206a433189f102be16ec4ef4265862201cc12689eb0cde19c477685c115b501ce2ba846d02ce299c13289ab00e625fa188cb43127d0c3618683110d1207c2188c30d0b5a4d22186c30d1aee16b49a1430d8e2e0c3413d893a861b24cc2e28ccb0b8a3c1c0b286f70c12184c49e885d26a101fe143909b0c1a409c33c807e8617139401440ed81da24ca089c70908ea19dc8028113201a0f5a080c10100510b4633b82d120090c263829234860f159444040198032335c2e78cb285ef09ec38b42f187d22682175c00112690ba675d8a8a85c7367c09842e1859601a415a42dd85ba16b41ff85c11f362a242dc80af150a3f4c53f42dd8b7e2a0a16cd16f1f22132a16acda702fe3422169c4eb000104be7838049025e3fe2149c03721d5004e00982928217004c08542cb80261bc2163c01306550ad60098bfe84ab004c465423d80262cca0a4c0130291056e00992fc8263004c96b410d80263f8a07bc0130f65031600989808173004c1a040a580263dc204ec013208d01760098fc080b7004c442405780263b4a022c0131e5500de0098f6e8053004c014401b80264a3200cc5cb0b8e32c200bc0170bae33d200bc0f71b31004e04e88b5000204c400c8057002e016c00981b700360bac022870b058e13ac7888037047a0954001832f00b30d2437d401b802604c41ff801a80270294098805900ae016c02e8fd9002616e400d40a5916a0004098801922160b1a04ec13101710116098801a806f0064086401b856a23cc00cc0190e22006c09882ca803724047d383df24aa16b400c88b5015e0fdc2dc85bf0b06235447088cd11c60f1401b401991f2031445a805900ae005c02d805d00321c5c2c785910172027405285b3008239ac0ad858880331c5c02b805900b6031445a805d00260004384801900360b4c138802705aa3c1c0228e6b09ce050637d810786421b12022c8b500ae005c000804504e2009c78383d51e22029424486e70d12016402d805d09fa01240a0844f08a6041c60a42d5916a09c42ca42d380b2015c97840c5818a22d2165c8f90e5e23aa163cc4911e50ad6480873511d508e633c823885431b8c2fc429f89922b3a0a3c941028e2c9214dca4b078a246a14bc73914bd008e0118e4e85270d043624051849e)) (q (ReplayFast.packedGroup 6 0x4ac00889ab15162b247798aeb101e203426a851b03f220e44508501162e1c7c21281c9211d04e6169811d002224fa029c11d002224fc0b88052824300442db8adb023b023c39a812a81d70044047871d01d90046095808f0e3a0bdc78380eb007e023c0c784eb1e0e0ee47f7811d0b6e0bdc80581210022267c1198ad90cce29441fd85151dc6322a008c08f025600fc7f7818f0242402c275811d027224c455f8ac1133a2b1c26a851b1e06004430488371fe21fa473c8a4e827300fc095808f1fde1c5c0c78121201613ac2b1811d0e0612fc235819b0dba04e449a89a115d23bc4125865b2541066e235866d0e0624dc57b89a31de2179c125865b10dd04e609584bf05ee023c01f8717031e402c2758f070772158c08e81f9127a26a41198ef10496296c8b4880c823b04ac04785b70e6600fc08e8fef142a29fc5468a8114fa04848058a8315121b740fc411da216063a047c2f7011e02bc08e412b85ee06a208ec2f7011e2c5208dcefb0255023e04785b91289041619086fa811f3fbc2dc8acf0b6e00045788105164616cc5708aff21ea146c779808f101e203440a820b1072205c3da907b00224bcc1048b1d084a4cbc4f8410595e216dc5708acf0002041457f851b05a626c4779880f107240240088b1c820b048494081f681f71cd427589aa81d7000c13140c785ee046a03ac14f01f501460e58b0a80371ce403a8051018e16fc2e0801b1fee1fbc3a6894115ba2bec0f382908037014400d8296818f014439c92a880a301d4410805080eb1cbc1c78711252a0a541c7801b05161cbc47f88fb14c6014439d8739049e3fdc3f687bb10be01d458e866b040e1b8c15482a320360a8415382bd045a11340638139228d01d680581f680a31cec3978b23006b006c39d8a5d0b820f8456d8035145243e43f7874d0b7e16e457c8b050ad2435a01ac73b0036436c2e08adb0ce2297401a85bf0b722be458286e50ad20794212908e806b0c4c39d801b21b60a542e08adb0ce229741f082f9049e1c0458b81b90dc600d430486f906c60d4415487d70e261eec42f9179054e12b4150403587c20be439c824f0cd61f6c7cb8559020a081c80d8139045a0dd4075885b10c61f743f4874f0ed21dfc3c58ff7054e04741e280c7229a405403a401b80361cec2e2871118ea00d451486cf05e60efc0cd8b050b820ff492c85bf15b63e6c32e8af900a22c5a0cdc01b0e2217142dc8c74806b006c86d90f10e22171463a91c70a120ff403b401ba4aa006c0cf872f0e2217143aa8295071e2bc47de8711252a25142cb81eb0002066c03b83df0069067e39787110b8a1d547de8945000205368e2850921e1006e39785c5052a1c4492a87550e1a2514000928105fe0de47f890f12052189430a83491df6006c19c90330421044e2f38669061103b617b8236807f0534189826f0626000417b80ed1fde24c40cf8945127624d401f893304e624fc783900b127a1b6c0fc8221126d00fe17b80ed033e251449d83130e1211fc39a893f1e0e19dc32792df24c600fc0ed843281db0bdc7fc92ed01da24cc1898f0704ee402c089427785ee067c08d40ed9272067c4a280ed126e0bdc0cf894512761cd449f8f070443012481e40ed8cda12a417b893b0e6a1b7449f81e5201603b20cfc22104ee1c5c2b1819f124e24e417985c104fe24cc48a824f20f60a044278853103a217c7cc839507be3e6c2df893d0cfa24da140c5c126a624ca13bc14d062609bc00085b51fde09cc410893e84df00044a0422186260bdc00080af07ee16e42e0893912663e9c2df8221127e3e6c49b8665098e03b411f893c829b0c4c000814d04ee24fa136c5c11265053613687af062609bc189800105ee24ec189826d05d600040a6891b07fa3e9c39e893e84db0c4c00086e705ee09b213bc6e70415039633c80e484e70c34498426f8002249a121c243209109363708d888483131c11fc6e103ca172499d420b8d12082c39e815f05ee08fa105c689049a08dc120823f0416000438b84eb2102158c2c789ad15962bb458386550982023c26b8844849b08fc2d689410493000c783424184921a2411b85ab048109262e08adc84832a645b3423f8d12030c2d684dc84770b744eb422f865a42c40f1422986024b12113d24924f506e68288a5c8233045477687bd01f10316301818281770f04124408d811a0462059c6850175029e0538ff30451029e0628301014e0ed43238fba814f02cc180822722e201842a180a6818b03141808227014e0c043878f2d0a82150a062c7af037208ba059c0b30cea0c041fa8899018a08ec1d68fa6818b0c0419b82271fb641847dd838a81670c0419d910b018a0ed4323825d01663eec0f68244818b0c0419d8337044e442c11f8fd7096a257c83082e50c8e01947dd9009071608c40628e7d03721d5211fc3ad045108ee1fb84b4845f442c3aa42298602029a081c5c302063e9a113c23f07d9081619b833b0476095482441c3928a070c48d41f989aa3fa4215851b103507661ba87e1115d03ce0798b0a83a309ec01341c5853e2b320e1c3e3124d055e0dc81d30372055c15a41c182621a9a01ec03d193d06e603685e4833705548414019803232da0c9cfbd02a9063639d893e83171ce44a041778e5e24ea0b4ce231ac613fc70f415f815e08da09bca8b0d2a) (q (ReplayFast.packedGroup 6 0x2cc2e140178e12044c783811b00761bec08384d30022041400781fb247e0ee42de87f902e60204037812909fa158c017815d017a2fec0d981b70a2202ac00b87c70d0e014414a854b10a61e4c02193210ea61e143b780a91962175c6af4043807e176400b819d0ba6417c3a9814508b100ee00e811a805f046c08982f7007e0044020801d0df643c438b8709233e041c26985bd0e2e158c00882f70c92123a00ec71700220bdc024919e801f3c1c38b800f005e02d400e82f70076012413c403b80fe023c05e82f705ce044c01f80110e120414128804104ae014c196859509c2137c044802904b6078c07e82b10932193a017c2f7007e000c00e808f017a0bdc00780eb1d96069403f8589007d00760898709065e016417b8003007d003e01d801d022600fc105800f005e010c02f86fb1e0e0cbc04b8175017d017e01f82f70e1205941a481ac808736842eb8dc70b7e00c2017c03b001e1cd400e803f00222c2c5488167005d003e38b85630076007401f808f00220bdc4d38a871602195412580430782059c0658da11b7e2b9c26b805f162a198476e804108de13f40078dc70162371202fc2f7015d00ee00e80bd007e004417b8a33161e00be6d085d91b89007602f801d011e00fc0898717017a004417b803b005e269c4ca80fb02ce26c41128165233d00be047805f003a00ec34886990d16181462882cd005e048201dc0bd011e004417b80f6805f00fc1e0824b04161b9c04787170ac618140458167019629346d58ca9005e1fb43f787b117b61e4413a847308de0684056813d0eda1da43f0879509e2373c37a8225039900be01d803f0782059c065824b01160e6c35d82fd05f63b74239846f08e202b42a5876d109e1d143d8802f04e90076047803f022602f400882f7151628cc4d58b05161e092c1e082251e0e2bac0fe800309ee3c440248853004200747cc84e7106a42e452e405f82563c1c01f805f017614640638c1881ef0454580827f01ed04c604789b12556298a063c20b239a044a05dc20b022600fc05d91cd089d02ee34c87170ac600fc047801105ee059400782790e6a26c458580bb10ae176c063815480bf0ee408987170ac60c4c05e803f011e004417b8709146626ac5828b0f11e2092c57584d719b604c46be8139064e0cb4307822d02aa309c67680cd027e30540018f2d0a961b9c57c884d10a60dd44018f990fc60e6c02f828482ab00fc2ec8c148273023c05e89ab002200fc519813904d636740c48cee827302f417b8b0f002200fc5198c271802176478d4131822600fc2278c35066609ac6d94073817a023c008811500e63212095c0bd011e265454582cd0243275c05e82f715162a1c39a827f1521031e01f80bd011e004417b8eed15fe05644298f9920b20f7c911911c816b02f417b815e8107023c38481ee80ff02f404787091d96037c0418f0700fe1bfc0cb80b4817b02f4373811a817b00fc17b8249018e02f4090812b02624af2095c08f04fe4182090c709011e031c05e867503de015408982e11e0e00447d38e0d2016048418986890d42189c098813304fe495410c8138817b0bdc00881131e0e031c08e80bd1afd047602482e0817b044c063801105ee170c047811d017a4182032c06100ca0f7c0c740c782aa01840898f0707a20bdc0fe90f1020a04ac0638f3b11f9031e03082f71e0e07f4032900b018e06dc3e3818f851619e411e8be682570bdc0aa81211629031e03180610e2e0bdc00885951e0e07f403280c724464ad412b86ff0b8604ac80240c78e2e00fc00882f70b12064c2e180c700a505560308f07007e004417b87090cea01547d385bf015e383477d91730d4a4b1c2c44139807e1c4438483490dea183c214873f04460762090c11b1e0e1c7400882f7024208842e1412b847a39345f94121a016023c33b85bd017a048480291e705a1048638b801105ee165208ecfb904aa04c437c40bd8e2e023c00882f70e1202f409080611d9e0472090cfb9047a0b8c807411d8b2a08ac6908f7e823700fc17b82488227000401f40c7807e023c38485130b12181424e81bf01ca100201fc113007e3c1c49b8049207a16fc063411385ee24ec131803f26a103de39a8b0a814b0f7c38e8af901ee04da01fc2f7002224e405283df127613f438b856302263e6c49e86e1007e25042928d8904d900fe01f891707be442c4938fa704fe24fc9a3803121e1044e17b803f122e0294885893b128a070c39a8261131224fa075c08f1d99029600880a5127102d604782f70235029617b893b01d6044c08e8fa7128a02dc41e82f7128a1b7449d8ffd1262023c38487170ac624d444090d71df211a449984250cee055492690051efe12f481d9061016a029208ec2f712761d3405b8fa71289044e0758113011e244c01f89170496091c4939341122a0f448314113811e0bdc489893f0caa03ac49d8ccb1f3624f449a85c1022624ca075c93505ee24ec08e80eb016e1d3441e86dd0aca3be47d68307084a24cc2348121127e06f48da412185ee3304075411d802224e2075c0111272251401f89172216023c26c89270b820ffc1fe8933122a246c38b85631f46214c7cc80331fed023e01f82d309d6245a029c7090d890046047812b0e6a014c00885b315f1014e008811d127e3fbc09c805302420474075808f0dba) (ReplayFast.packedGroup 6 0x6e01c8042801f003c2d682710185003e00d85bf001d006e02a827900ae003c13c805501a609fc00d40578b8a436c007805387ee00d2028c27101cd00d69598fa700a6014402b873b006a27aa02bc5bf0b5a017c02b8af480bf1ca434085ad15ad015e0288fa70b5a3e6c9598053161e1c1c32880f9161a093c1c3846f03d101462d680830b7e1ca4340805f00ae3e9c02884c700a901467cd806b0e52197403785b900a101be215823e80a716e407d85bf0e521a0432e92b31f4e3e6c2d6809300a601bc047910d036646ec00080ab00f901be035833f0dc60144058805f00ae2184045405381022a24029808900de10ac12040fb8b7e1ca4340865d1f4e3e6c04985b90e762c1456d8af9162e15a40d140f993d61cec4f340f78302351c0bf8dde8123402c220404d8f5e0042014c1710051002e005804d033215ba02dc5e101ee02442df80f90a66016c353800e81f3038c04840f78dea06c407b82031f3608da07bc6f503623e9c00840318062027200dc01b13d500262ba800880cf3bec033408d8296023203bc3df05164a0403b40f381d606c401340eb81d624ea033c06705c9039e03480c301ce0314034c06900fe0634049406981ce2504049873900fd018603480610a6a0b2a073c92701ce245404c893b003601fa076cfbd029a00b2073c07f013224ec397827f128901760ab86f506fe14dc02e86a68133039c7de8feb25be187481e84610df2026484b832281d7062c03f4087810e3f5a071c5bf0021036e386830b002500366668d8f1d6a3ac40068eb28117017c045808f2632015a004c0090389034e00482e8819b00240ff40cb801207d2064c0091f51031e0048146818b002412240c3801207c201cc009007103060048c08817b00240b040bb801204b205bc009018502d600480c08167002415940b1801232f2050c009014102b60048ca0815700249a440a980123782052c0090af1028e0048e96813f0024469409d801231f204dc00923b1025e00483da811f0024530408b801227ba044c009153d020e0048b1281030024554407f8012250a03ec00912ed01ce004859680df0024556406b80122c6a02fc00915bd015e0048afc80ab0024590405380122ada028c0091611010e00483dc807f00242ce403b80121662014c05725920b1c1db8483090a0c3c014400d89fe0032017c00901360a1c03e8de0805b1a24133802d06f243dc0178289050600ec099803f00d20bfc091901d07f20d7411886730c02043c13e403f80120de4373833f0e1a165c04f8be317b22ec4066813a807743c40178379005a43dc14180db0a7900b601690f0805f43c41bc82ff067200b67de834880433fcc03e92b6801b034c00682ee803f007c5e181851759007e0bd81911755007600480f2802f002454183c515f900460048754801f31d4004c113221600240d88113002e007405e803f05ee0024027808f0f9e003c2df80ed2376069c008801f026e28cc6e0401f805a007405e803f05ee0024027808f0f9e003c2df801f0b7a069c008802115c22c2c26381671b890086016801d0226005c05e803f05ee0024027808f0f9e003c2df80ed2376007c2de801100423a1c0c19160805b02f400785bf003e2a2c39a8a90803f003c17b80bd003d007600782f7017a007400fc0a3150d007608980170012003c17b803f023646ec0d781a7017a013c04787cf0e1200b400e81d70076085c0f0801f1e5a49ec8d6806a803b00b4007803f0b7e16f405e808f00223bb408a856b030602dc4eb874d003a014c2698fa314fd007608980170012003c17b803f023646ec0d781a7009e0a94361830304260074165802f01ba215201dc00f00120bdc08d81af002e02f4027808f0f9e044c38481d7041a131412f809d002610dc00e8516805b00fc00785bf0226005c08d91bb002201442b587091e0e41ec0cb810709a600b454881670a96214c7cc8130805b003c27e8113017a1cd40524021817a1cd409b401783560022007c00905ee0a944cb800f00121c248d6400f8226002417b81ab023606c48dd80550022170c0d781a7017a013c04787cf054a1c2400b912f24f6037484d800f0042007c059919522563d1414585af005a00fc17b800904f2023c05e80f90a36004408a811b00aa3bb401d80c5154900b66e08d7b1a4e39446628e851d0e39c401682231c92032408f403b817a023c178851b01f1005e00482f7007e06c40d38279002e00ec2e986208077044c00482f70356046c0d891bb00aa09e401d851b15020774578403b95fe29541f18a82802f044c00482f7007e06ac08d81b12376015400885c3035e069c05e804f011e1f3c0be828b03ae0e248f98dca801f03740414009817a0bdc008800f002e1c5c2b185c1036e16fc7cd8f07001214640b28af915b62c141268b168013044c0078011007e06cc08d81b72376005c13f86d91f36086c78387090ff205cc040808f017a0bdc173812901c602bc37d86f70f8e0e04925815b088e00ec0848c85001201cc11d403b802e170417b80bd0629005e38b80171e0d00be38481530df5005e007801701e248ec08d924b0df5005e008800f0e1204a400b800f0ac6044c02190b9007600ba021c011038d00ee00780110e121fe401d8172805f00bc007815d017a00fc047801105ce0a2c2008119262100ee00882f70e12)))) (q (q (ReplayFast.packedGroup 6 0x1b200fc03500a2191c01884010556021200dc0310742100412980968013002400bc03502120042004c00504f6014c16c803500a21934323864b0b46074c6738903094a0022002c00504f6005a00cc01f00cd005e0128099000a00fc01280350b72001400c81590002006c01880250b6603bc00280190052003401a85b3008215542dc870d02b200f409e80cb0aa232bc03b89c3002e0e8404b403d806a056404580d300b216e4018803d138601842008081225202fc2eb809b1abd018601a808b01a6051402cc0350062086409592da807b00d42dc8031037a00ac6b880c502460862015c031011e1cbc5314029800a00d400c86ff02b1008e01882190046086a012c0730009007e01a80fa80330014039870d23590016002801904e24baa002c271003200d4018801f004a03bc0148005037e00ac2e18155006a009400f8005006203bc00c8029037e00ac2e180b7002a389c016c035010900ae015870d1dd21afc0a1402b8002006401a803122024a9409f8400800b006492e8005004a00d413c85830afa0b242db80bd0be500a601a8026804b00d40138001006a03ec0309172803f00d400c8001004e00d4058870b006a007c06f8084803f00d41a4814c8033000400f84d1065e09c400c8059005900661388001003e13441978019210600942e18ee902be000a012c25701c5007e1388019006a464409b401984e20094268801900520004197801f014a00c40018059244606fc20083cf20c245ca00cc09d04e2009400084d1065e0d341d8822d014a0ccc018807f04f203bc01e802b02d60062015c01f069100660928c1f032a01f400c8455043a175401580710eae1da44468daf0ec6453425f809480ff009400084d1065e0992012c271004900a6000803500fd00960a88029006a015c00a811100020cbc0d58035004a03d405a85bd0092049c28b80d3016502d601a81b10212054479d85c3006a03f2014c151000200d42d18f3b03620054014833301fe1eac04b40a5800a027604e85a300dd027613880a480a7060407b8187033233e201ac271006a082a00fc01f152900d604e803525ea014c057816500be2faa01ac727006902ce22e843d08be1bf204dc2991cd901de20f80d71c71014e03b8053026a10c204cc70d086101de04e805300b31c2c02c4053813a014c02fc5b900e5014e04e80530e1616e402f81b10069017e3b881291a2900c6138807700be0004001837921e2095c01840919dae02b203bc077041e0fbc000805f0e1e000c1bc836b22123cfc448810e80ef017c000809701da019a02fc00100ee4444138805f000201dc888820a80ef09c4000807700ce43c409a834880ef01dc07d806680ef019c000834921e100b6105802c80cf082c02fc011005b02c402f8728802f00041e78115080202d4016400d80d2003404c80690002005c00685b9013a006e2a9870d238a11e4048801b014e16cc2db8efb00ce01d44e180e50801019e03484790e1a04cc156847b0f46080200dc0490122154c38691c50aae11e42db801b01ca10049528066803707f4024806908f21c3401784a308c21e8c0e78c0f029e270c00d82ad1f6a01da048c5530e1a47142ab806901fa021436280bb06020d2403b840101aa303c02485f300ea270a00bc069001a026438680010aa6050400b407fa37e033200bc5b304f200342ab82250b7201a42db80990122154c000870d238a3ae40b1811702f2488c03f80a70042048c00b8077080205a204cc20b02b102462db85b30b7241cc04e80908127048c090812c801b16e404e81ab036216dc2a981af034e024c2d982a5132e01a400082790b720264041815b027204bc8c98011001a0ecc1e7809a801b01a42dc870d00ee02cc0a0800c8167174c2574099854a265c8b186fb0021024e0a88f3b0b72004404e811a80ff131c059404588f20112034c07f00d205dc07380930131039e4a0872b00d325140348093028e2512049c09301cd031615b81df042901460a38050817f346405f40c38162378a049c053018500760b0800101d603142e280928013002400e4161810e0f3c10580a682bf1afc37d415d8002039a007c48d001d014e34480528133026400740918122003a026c04d001d056e351800e81db03b4007405d80ba003a02bc057001d00b6016800e80cb019400740218042003a08ec11d001d040e081800e814f029c007415983a2003a0abc1c1001d05560c9800e826b1a2409a41538ac2003a0a6c2e1001d051e3d7800e819b033400740e581ca003a0a2c239001d005600a800e827f42dc00740c38d12030a09ec2d7001d04ee8fd800e804f009c00740bd817a003a09ccff3001d04de134800e826715b40074131a61e003a097c897001d04b65b9800e825730940074123a146003a090c23d001d047e98f800e823723f40074119a0de003a08ad269001d044e162800e821f3fac00741099f4e003a07ed005001d03ee7de800e81f33d8c00740f38c3a003a069c615001d034616f800e81971a7400740bb8cf2003a05bc677001d02c633a800e815719cc007408b8c4e003a044c2db001d0216352800e81071a9c00740818106171404087af0175020e48a827113cd020602980ca80fb0344643406f8b022fd2029c0530416003a02fc0f3016d015e1388084805f133c01740558dea090a01cc483025d) (ReplayFast.packedGroup 5 0x7600d8003003200d400781130012019c00f82570b85006e00880070012000c14780dd2312019c8ca86fa802300248b191e50df6019a007c03f001e002401a8011013e007c00380090002021c00580050062100414589028023003c00380090002021c0058005006216e4200828b00de240a007c009006a03748c491950df6015a005c009000600d405d8007011206bc0d882c28013003c0048001000e00147ed800b0b7201cc3b880c90bc5002e0038005006a00c409d801b051600bc06a4009806a009c0078007000a00c407e800900023f6c145840101aa0b64005825900e5003e01a813f000d002e0208009000e3f6c018801b051610042f981bf006a03ec01880750f8d002601a811e800f00140048271000e00742f14007800e000c0054009800e000c004800b836202a2004c00b000e00d40048147012d002e0008007000a037c064830112de08d2004c009000e003c12b800b002200040038097001e0ae426985b3000602a41ef827125ca00c42de848e801f002c1388041001e004601a803117d60154041400f84e201040008007001e025c180800301520a5400580050c0a00c419c85fd000a353c2e685d90376130a007c001000e025c8df8080801700140038009001600d413880010c0a000c04b8301028e25bc0408073007e16cc006888f008202ac011800f2252037c11a400f800a03a40158207163a1cbc035400b806a44bc24f810e8013001c04b8009006a051a004c2710021001e1388067000a001c0f687710c0a000c00090c904e200d4018800b06fe0e0407d80090106055c02a80d3022e313c057800f00ca100406a40098aa21074870400784e200d4003800901ba46248ca80f30df9002601a801f000600048648009006a02ec0038271009e000400180050062054c02d9163232a04c406c8c4f0581007e05892f4800f09c40018001219200cc002803500620044962870b0b7202c41828303044e001c32780370075000e01a8021000600142f1821f003b01cc01f800d1829006e002803108020a2c6074009800a00c420080330a05000e0018001006a002400591630271002e01a8152801300d402e85e10df5000e32686470c96001401a80310036002400f8025003a04540ae828b00a216e491b804f0b7e01e453d8003011a01cc003800b018e0a6c0514003806a01440014025803e191c01a802501c20212012c005004a010c04b83a504ba08d4323802c804b007c012801b000a00f40148006807b011c060402984e2017c008402581ba426a00fc0350042001401a81590bc5006e0338005006a00c4028801b003e0eac00090ad04524b647e48771040a)) (q (ReplayFast.packedGroup 4 0xc00280f100160442002c009000600d401881a7036e00340078005002202ec14581291569004691f8002800b00d407d8004801f001401a80fb0062002400181b7036a00d404b80f9051600340d3812901423ce2006c00904e2000c0d981b5036e069c0ae800d001600d4018870d02de15744e1855f001e01540838013019e005459b80930515003e13885b30082000c0d381b7036606d44e18bea801b003437d8004801b000c0d3800d0006002c0ae800f00f602b48bd86c30172043459b81ce801f003c001855700e5003e0068097000600d401881b7036a3ce407c828a801b000c006800f034e3452007c15d066e0c14361800b000601ec8a581490abe2cdc2d9853c801b0284001400b800a057401a838102a5002600180350185001e0d38002800b09c4033400384e2004403980110006006401a800f0226001c0048001009e0a940058005006216cc44784790156086422081f3001a42cc01c81d5029606bc2a9804b002d0036018800700120004043800b0b720a2c2008011001e0034002849f0c41005e05c81008023003c00480010016001c01a8011008a3ba405581af0d86138c011804b03e6036a008c0110002001c001801b002e0a34196801c802f006c008800700120004043800b000a00d4018811f0122100400b91890209) (q (ReplayFast.packedGroup 1 0x9c40268005000605b41808007006a00c405383a907460024085811d04ae01240318131045e02ec0688bd48013001401a8271000605c408c8102800b) (ReplayFast.packedGroup 0 0x1a40008005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32170 : (runProg 6 (evenMask 217) (s32170,get4 s32170 0) p32170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h114 h118 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32170 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,Z5290,Z917,Z917⟩,⟨(R Z1601 u96 96),Z6732,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7424,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1110,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R Z6869 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2846 117),Z7648,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z436,(R (R Z4468 u32 32) u96 96),Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),Z7069,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z659,Z5069,Z659,Z659⟩,⟨Z1436,(R Z5787 u106 106),Z1436,Z1436⟩,⟨Z2363,Z7233,Z2363,Z2363⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z5343 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u114 Z1750 114),(R Z6758 u104 104),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2706 114),(R Z7455 u104 104),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3880,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1146,Z5541,Z1146,Z1146⟩,⟨(R (R Z1971 u104 104) u118 118),Z6917,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2907 u118 118) u128 128),Z7688,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4804 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1315,(R (R Z5648 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2246,Z7103,Z2246,Z2246⟩,(R u64 Z3218 64)⟩,⟨⟨Z677,(R (R (R Z5117 u32 32) u96 96) u106 106),Z677,Z677⟩,⟨Z1475,Z5848,Z1475,Z1475⟩,⟨(R u111 Z2429 111),Z7295,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z5396,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,Z6784,Z1816,Z1816⟩,⟨(R u53 Z2736 53),Z7510,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z4252,Z334,Z334⟩,⟨Z1178,(R (R Z5589 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2033,Z6967,Z2033,Z2033⟩,⟨(R u121 Z2941 121),(R Z7782 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1344,Z5684,Z1344,Z1344⟩,⟨(R Z2292 u106 106),Z7133,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨Z758,Z5174,Z758,Z758⟩,⟨Z1508,Z6220,Z1508,Z1508⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7334,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z5441 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z6824,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),Z7588,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4436 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1221,(R (R Z5607 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z7041,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z606,(R (R Z4861 u78 78) u106 106),Z606,Z606⟩,⟨(R Z1393 u123 123),Z5745,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2346,Z7191,Z2346,Z2346⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,Z6515,Z1564,Z1564⟩,⟨(R u111 Z2487 111),(R Z7371 u104 104),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z5297,Z938,Z938⟩,⟨(R u65 Z1694 65),Z6736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7429,Z2666,Z2666⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨Z1119,(R (R Z5516 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1924,Z6886,Z1924,Z1924⟩,⟨Z2859,Z7655,Z2859,Z2859⟩⟩,⟨⟨Z461,(R Z4588 u106 106),Z461,Z461⟩,⟨(R u121 Z1276 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2216 111),Z7073,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z663,Z5081,Z663,Z663⟩,⟨Z1444,Z5798,Z1444,Z1444⟩,⟨Z2367,(R Z7242 u104 104),Z2367,Z2367⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R (R Z5348 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1776,Z6766,Z1776,Z1776⟩,⟨Z2717,(R Z7462 u104 104),Z2717,Z2717⟩⟩,⟨⟨(R Z302 u15 15),Z3884,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,Z5557,Z1156,Z1156⟩,⟨Z1977,(R Z6926 u104 104),Z1977,Z1977⟩,⟨(R u57 Z2914 57),Z7701,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4814 u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1320,(R (R Z5652 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2264,Z7111,Z2264,Z2264⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u79 Z736 79),(R (R Z5122 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1481,Z5957,Z1481,Z1481⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7300,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),Z5416,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1825 4),Z6801,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z7546 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4288,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z5594 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2040,Z6977,Z2040,Z2040⟩,⟨(R u57 Z2949 57),(R Z7838 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4839 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1351,(R Z5708 u106 106),Z1351,Z1351⟩,⟨(R Z2316 u47 47),(R Z7146 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3327⟩,⟨⟨(R Z780 u15 15),Z5207,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1518,Z6312,Z1518,Z1518⟩,⟨(R u64 Z2466 64),Z7339,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,Z5457,Z1082,Z1082⟩,⟨Z1871,(R Z6833 u104 104),Z1871,Z1871⟩,⟨(R u53 Z2818 53),Z7601,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4443 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2140,Z7048,Z2140,Z2140⟩,Z3062⟩,⟨⟨(R Z621 u15 15),(R Z4875 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1409,Z5752,Z1409,Z1409⟩,⟨Z2351,(R Z7196 u104 104),Z2351,Z2351⟩,Z3382⟩,⟨⟨Z875,(R (R Z5242 u32 32) u96 96),Z875,Z875⟩,⟨(R (R Z1574 u15 15) u32 32),Z6588,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u114 Z2602 114),(R Z7386 u104 104),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5314 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1706 u113 113),Z6740,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2693 114),(R Z7438 u104 104),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨(R Z1127 u118 118),(R (R Z5520 u32 32) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1946,(R Z6895 u104 104),Z1946,Z1946⟩,⟨(R u64 Z2874 64),Z7662,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4672,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1282,(R (R Z5635 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u111 Z2226 111),Z7087,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3158⟩,⟨⟨Z667,Z5098,Z667,Z667⟩,⟨Z1450,Z5810,Z1450,Z1450⟩,⟨Z2382,Z7253,Z2382,Z2382⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5355,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z6770,Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z7474 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z310,Z3890,Z310,Z310⟩,⟨Z1162,Z5568,Z1162,Z1162⟩,⟨(R Z2001 u47 47),(R Z6940 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2920 57),Z7734,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z543,(R (R (R Z4826 u32 32) u78 78) u96 96),Z543,Z543⟩,⟨Z1328,(R Z5664 u106 106),Z1328,Z1328⟩,⟨Z2274,Z7116,Z2274,Z2274⟩,(R u64 Z3269 64)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z5126 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1496,Z6016,Z1496,Z1496⟩,⟨(R u111 Z2439 111),(R Z7314 u104 104),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R (R Z5432 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R Z6812 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z7569,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4364,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1204 u32 32),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2056,Z7004,Z2056,Z2056⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z583 68),(R Z4846 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,Z5722,Z1363,Z1363⟩,⟨(R Z2321 u47 47),(R Z7161 u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3341⟩,⟨⟨(R u79 Z791 79),Z5218,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1533,Z6453,Z1533,Z1533⟩,⟨(R u64 Z2470 64),Z7349,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1098,Z5476,Z1098,Z1098⟩,⟨(R u53 Z1888 53),Z6843,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),Z7634,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4455 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z7055,Z2154,Z2154⟩,Z3072⟩,⟨⟨(R u79 Z641 79),(R Z4894 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1418,(R Z5765 u106 106),Z1418,Z1418⟩,⟨Z2355,Z7210,Z2355,Z2355⟩,Z3390⟩,⟨⟨(R u114 Z894 114),(R (R Z5246 u32 32) u96 96),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1592,Z6716,Z1592,Z1592⟩,⟨Z2613,Z7400,Z2613,Z2613⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5339,Z968,Z968⟩,⟨(R Z1735 u50 50),Z6744,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2699,(R Z7447 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1135,Z5535,Z1135,Z1135⟩,⟨Z1955,Z6904,Z1955,Z1955⟩,⟨(R u64 Z2879 64),(R Z7673 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z493,(R (R Z4789 u78 78) u106 106),Z493,Z493⟩,⟨Z1308,(R (R Z5644 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2242,Z7095,Z2242,Z2242⟩,(R (R (R Z3206 u118 118) u122 122) u128 128)⟩,⟨⟨Z671,Z5113,Z671,Z671⟩,⟨Z1471,Z5834,Z1471,Z1471⟩,⟨(R Z2398 u78 78),(R Z7278 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5381 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,Z6780,Z1808,Z1808⟩,⟨(R u53 Z2729 53),Z7496,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4048 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1172,Z5583,Z1172,Z1172⟩,⟨(R u111 Z2021 111),Z6959,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2927 57),(R Z7754 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1338 u122 122),(R Z5671 u106 106),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2287,Z7124,Z2287,Z2287⟩,(R u64 Z3276 64)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5156 u106 106),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1500,Z6125,Z1500,Z1500⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z7326 u104 104),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z5436 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z6819,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),Z7574,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4428 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,(R (R Z5603 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R Z7023 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z590 68),(R Z4856 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1389 u123 123),Z5733,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2326,Z7183,Z2326,Z2326⟩,Z3355⟩,⟨⟨(R u65 Z840 65),Z5228,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6480,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u64 Z2474 64),Z7358,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3830,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1104,Z5493,Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z6851,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2836 117),Z7644,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4464 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5621 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,Z7059,Z2161,Z2161⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z655,(R Z4900 u78 78),Z655,Z655⟩,⟨Z1424,(R Z5772 u106 106),Z1424,Z1424⟩,⟨Z2359,Z7228,Z2359,Z2359⟩,Z3417⟩,⟨⟨(R u114 Z903 114),Z5267,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u79 Z1596 79),Z6724,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2639,(R Z7417 u104 104),Z2639,Z2639⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,Z5291,Z922,Z922⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7425,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R (R Z5512 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z6870 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2847 117),Z7650,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,Z4552,Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),Z7070,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z660,Z5072,Z660,Z660⟩,⟨(R Z1441 u96 96),Z5793,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2364,Z7234,Z2364,Z2364⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z5344 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),Z6759,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2707 114),Z7456,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3881,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1151,(R Z5544 u106 106),Z1151,Z1151⟩,⟨(R (R Z1973 u104 104) u118 118),Z6919,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z2908 u104 104) u118 118),Z7693,(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4808 u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1316,(R (R Z5649 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2247,Z7107,Z2247,Z2247⟩,(R u64 Z3220 64)⟩,⟨⟨Z678,(R (R Z5118 u32 32) u96 96),Z678,Z678⟩,⟨Z1476,Z5849,Z1476,Z1476⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7296,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z5399,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R Z6787 u104 104),Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z7518,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4261 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R (R Z5590 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2034,Z6972,Z2034,Z2034⟩,⟨(R u121 Z2944 121),Z7787,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,Z5685,Z1346,Z1346⟩,⟨Z2293,(R Z7139 u104 104),Z2293,Z2293⟩,Z3319⟩,⟨⟨Z771,Z5183,Z771,Z771⟩,⟨Z1509,Z6236,Z1509,Z1509⟩,⟨(R u111 Z2448 111),Z7336,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3792,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z5442 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),Z6825,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z7593,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4440 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1224,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z7042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z607,(R (R Z4866 u78 78) u106 106),Z607,Z607⟩,⟨Z1394,Z5746,Z1394,Z1394⟩,⟨Z2348,Z7193,Z2348,Z2348⟩,Z3375⟩,⟨⟨(R Z859 u113 113),(R (R Z5238 u32 32) u96 96),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1566,Z6520,Z1566,Z1566⟩,⟨Z2493,(R Z7377 u104 104),Z2493,Z2493⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,Z5306,Z954,Z954⟩,⟨(R u65 Z1698 65),Z6737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z7430,Z2673,Z2673⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨(R Z1124 u118 118),(R (R Z5517 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,⟨(R u64 Z2868 64),Z7656,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z462,Z4624,Z462,Z462⟩,⟨(R u121 Z1277 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2220 111),(R Z7076 u104 104),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z664,Z5086,Z664,Z664⟩,⟨(R Z1445 u96 96),Z5800,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2368,Z7243,Z2368,Z2368⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5349 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z6767,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z7463,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3885,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1157,Z5558,Z1157,Z1157⟩,⟨Z1984,Z6927,Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z7718 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4815 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1322,Z5659,Z1322,Z1322⟩,⟨Z2266,(R Z7112 u104 104),Z2266,Z2266⟩,(R u64 Z3265 64)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5123 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1484,Z5968,Z1484,Z1484⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z7301 u104 104),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3735,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R (R Z5418 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),Z6806,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z7547,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1185,(R (R Z5595 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z577 68),(R Z4840 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1352,(R Z5709 u106 106),Z1352,Z1352⟩,⟨(R Z2318 u47 47),(R Z7152 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3331⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5209 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1519,Z6329,Z1519,Z1519⟩,⟨Z2467,Z7341,Z2467,Z2467⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3805,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,Z5463,Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z6835,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R Z7612 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4444 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2149,Z7049,Z2149,Z2149⟩,(R u64 Z3069 64)⟩,⟨⟨(R u79 Z637 79),(R Z4876 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1410,(R Z5753 u106 106),Z1410,Z1410⟩,⟨Z2352,Z7197,Z2352,Z2352⟩,Z3384⟩,⟨⟨Z885,(R (R Z5243 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6668 u104 104),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7388,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z5319,Z964,Z964⟩,⟨Z1712,Z6741,Z1712,Z1712⟩,⟨(R u114 Z2694 114),Z7439,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨(R Z1128 u118 118),Z5521,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1948,Z6896,Z1948,Z1948⟩,⟨(R u64 Z2876 64),Z7665,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1288,(R (R Z5636 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u111 Z2228 111),(R Z7089 u104 104),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u64 Z3173 64)⟩,⟨⟨Z668,Z5101,Z668,Z668⟩,⟨Z1459,Z5815,Z1459,Z1459⟩,⟨Z2388,(R Z7259 u104 104),Z2388,Z2388⟩,Z3458⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3715,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5356,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,(R Z6773 u104 104),Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R Z7475 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3892,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1164,Z5570,Z1164,Z1164⟩,⟨(R Z2003 u47 47),Z6941,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7735 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R (R (R Z4827 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1331,(R Z5665 u106 106),Z1331,Z1331⟩,⟨Z2276,Z7119,Z2276,Z2276⟩,(R u64 Z3270 64)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5131,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1497,Z6068,Z1497,Z1497⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7315,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z6813,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z7571,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4368,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z7005,Z2083,Z2083⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z586 68),(R Z4847 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,Z5724,Z1367,Z1367⟩,⟨(R u111 Z2322 111),Z7163,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3351⟩,⟨⟨(R u79 Z793 79),Z5220,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1535,Z6455,Z1535,Z1535⟩,⟨(R u64 Z2471 64),Z7353,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1100,Z5480,Z1100,Z1100⟩,⟨(R u53 Z1891 53),Z6844,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2833 117),(R Z7637 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4456 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5617 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,Z7056,Z2157,Z2157⟩,Z3076⟩,⟨⟨(R Z650 u78 78),(R Z4896 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1419 u32 32),(R Z5766 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2356,Z7217,Z2356,Z2356⟩,Z3412⟩,⟨⟨Z895,Z5257,Z895,Z895⟩,⟨(R u79 Z1593 79),Z6718,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2623,(R Z7405 u104 104),Z2623,Z2623⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5340 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1736 u50 50),Z6749,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2700,Z7448,Z2700,Z2700⟩⟩,⟨⟨(R Z275 u78 78),Z3876,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,Z5538,Z1137,Z1137⟩,⟨Z1957,Z6905,Z1957,Z1957⟩,⟨Z2882,(R Z7674 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4800 u32 32) u78 78) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1310,(R (R Z5645 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2243,Z7096,Z2243,Z2243⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z672,Z5114,Z672,Z672⟩,⟨Z1472,Z5837,Z1472,Z1472⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7281 u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z5389,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,Z6781,Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z7502,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,(R (R Z4137 u32 32) u96 96),Z323,Z323⟩,⟨Z1174,Z5585,Z1174,Z1174⟩,⟨(R u111 Z2023 111),Z6961,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2928 57),(R Z7755 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1339 u122 122),Z5680,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2289 u106 106),Z7128,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5164,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1505,Z6149,Z1505,Z1505⟩,⟨(R u111 Z2444 111),Z7328,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z5438 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z6820,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),Z7578,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,(R (R Z5604 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u57 Z2102 57),Z7027,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z592 68),(R Z4858 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1390 u123 123),Z5734,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2328,Z7184,Z2328,Z2328⟩,Z3357⟩,⟨⟨(R u65 Z843 65),Z5234,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6497,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2476 u47 47),(R Z7364 u104 104),(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3833,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,Z5501,Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z6852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),Z7645,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4465 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R (R Z5622 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2162,(R Z7062 u104 104),Z2162,Z2162⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z656,(R Z4902 u78 78),Z656,Z656⟩,⟨Z1429,(R Z5773 u106 106),Z1429,Z1429⟩,⟨Z2360,Z7229,Z2360,Z2360⟩,Z3418⟩,⟨⟨(R u114 Z905 114),(R Z5276 u106 106),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1597,(R Z6725 u104 104),Z1597,Z1597⟩,⟨Z2646,Z7418,Z2646,Z2646⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5293,Z926,Z926⟩,⟨(R u65 Z1689 65),Z6734,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7427,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1114,(R (R Z5513 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R Z6872 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2848 117),Z7653,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z453,(R Z4564 u106 106),Z453,Z453⟩,⟨(R u121 Z1271 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z7071,Z2213,Z2213⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z661,Z5074,Z661,Z661⟩,⟨(R Z1442 u96 96),Z5794,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2365,Z7236,Z2365,Z2365⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R Z5345 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z6760,Z1765,Z1765⟩,⟨Z2709,Z7457,Z2709,Z2709⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1153,(R Z5547 u106 106),Z1153,Z1153⟩,⟨(R (R Z1974 u104 104) u118 118),Z6920,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R Z2909 u104 104) u118 118) u128 128),(R Z7699 u104 104),(R (R (R Z2909 u104 104) u118 118) u128 128),(R (R (R Z2909 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4810 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1317,(R (R Z5650 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2248,Z7108,Z2248,Z2248⟩,(R Z3237 u47 47)⟩,⟨⟨(R u79 Z734 79),(R (R Z5119 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1478,Z5852,Z1478,Z1478⟩,⟨(R u111 Z2432 111),Z7297,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5411,Z1023,Z1023⟩,⟨Z1818,Z6788,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z7534,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4264 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,(R (R Z5591 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2036,Z6973,Z2036,Z2036⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z7799,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,Z5686,Z1347,Z1347⟩,⟨(R Z2294 u106 106),Z7140,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3321⟩,⟨⟨Z773,(R (R Z5195 u32 32) u96 96),Z773,Z773⟩,⟨Z1510,Z6256,Z1510,Z1510⟩,⟨Z2454,(R Z7337 u104 104),Z2454,Z2454⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1070,Z5446,Z1070,Z1070⟩,⟨(R u68 Z1864 68),Z6827,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),(R Z7599 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R (R Z4441 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1229 u96 96),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z7044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z608,(R (R Z4867 u78 78) u106 106),Z608,Z608⟩,⟨Z1396,Z5749,Z1396,Z1396⟩,⟨Z2349,Z7194,Z2349,Z2349⟩,Z3376⟩,⟨⟨Z864,(R (R Z5239 u32 32) u96 96),Z864,Z864⟩,⟨Z1568,Z6556,Z1568,Z1568⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7383 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z5309,Z956,Z956⟩,⟨(R u65 Z1700 65),Z6738,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u50 50),Z7432,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z242,Z3863,Z242,Z242⟩,⟨(R Z1125 u118 118),(R (R Z5518 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1940,Z6889,Z1940,Z1940⟩,⟨Z2869,Z7660,Z2869,Z2869⟩⟩,⟨⟨Z464,Z4648,Z464,Z464⟩,⟨(R u121 Z1279 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2222 111),Z7077,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z665,(R (R Z5089 u32 32) u96 96),Z665,Z665⟩,⟨(R Z1446 u96 96),Z5801,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2376,Z7244,Z2376,Z2376⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5350 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z6768,Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R Z7468 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1158,Z5564,Z1158,Z1158⟩,⟨Z1990,Z6933,Z1990,Z1990⟩,⟨(R u57 Z2917 57),(R Z7719 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,(R Z4817 u78 78),Z535,Z535⟩,⟨Z1325,Z5662,Z1325,Z1325⟩,⟨Z2267,Z7113,Z2267,Z2267⟩,(R u64 Z3266 64)⟩,⟨⟨(R u79 Z739 79),(R (R Z5124 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1487,Z5972,Z1487,Z1487⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7302,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),Z5424,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1828 4),Z6809,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z7552 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4320 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,(R (R Z5596 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2052,Z6992,Z2052,Z2052⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z580 68),(R Z4841 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1355,(R Z5716 u106 106),Z1355,Z1355⟩,⟨(R Z2319 u47 47),(R Z7158 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3337⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5210,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1520,Z6336,Z1520,Z1520⟩,⟨(R u64 Z2468 64),Z7344,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1095,(R Z5466 u106 106),Z1095,Z1095⟩,⟨(R u53 Z1879 53),Z6839,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R Z7618 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4452 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1234 u96 96),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2151,Z7053,Z2151,Z2151⟩,(R u64 Z3070 64)⟩,⟨⟨(R u79 Z639 79),(R Z4881 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),(R Z5760 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2353,Z7198,Z2353,Z2353⟩,Z3385⟩,⟨⟨(R Z887 u50 50),(R (R Z5244 u32 32) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1590,Z6713,Z1590,Z1590⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7398,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5327 u32 32) u96 96),Z966,Z966⟩,⟨Z1723,(R Z6742 u104 104),Z1723,Z1723⟩,⟨Z2697,Z7440,Z2697,Z2697⟩⟩,⟨⟨Z251,Z3873,Z251,Z251⟩,⟨Z1129,Z5525,Z1129,Z1129⟩,⟨Z1949,Z6897,Z1949,Z1949⟩,⟨(R u64 Z2877 64),(R Z7667 u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1296,(R (R Z5637 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u111 Z2233 111),Z7090,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3183⟩,⟨⟨Z669,(R (R Z5102 u32 32) u96 96),Z669,Z669⟩,⟨Z1469,Z5819,Z1469,Z1469⟩,⟨(R (R Z2396 u78 78) u106 106),Z7260,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z5364,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z6774,Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z7477 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1165,Z5571,Z1165,Z1165⟩,⟨(R u111 Z2014 111),Z6942,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2922 57),Z7736,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1336 u122 122),(R Z5669 u106 106),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2278,(R Z7122 u104 104),Z2278,Z2278⟩,(R u64 Z3272 64)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5141,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1498,Z6109,Z1498,Z1498⟩,⟨(R u111 Z2441 111),Z7316,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R Z5434 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z6814,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),(R Z7572 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4372 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1208 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),(R Z7016 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z587 68),(R Z4848 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1368,Z5729,Z1368,Z1368⟩,⟨(R u111 Z2323 111),Z7173,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3352⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5221,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1544,Z6456,Z1544,Z1544⟩,⟨Z2472,(R Z7356 u104 104),Z2472,Z2472⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3827,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,Z5490,Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z6849,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2834 117),Z7639,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4457 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R (R Z5618 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2159,Z7057,Z2159,Z2159⟩,Z3098⟩,⟨⟨Z653,(R Z4897 u78 78),Z653,Z653⟩,⟨(R Z1420 u32 32),(R Z5767 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2357,(R Z7221 u104 104),Z2357,Z2357⟩,Z3413⟩,⟨⟨(R u114 Z897 114),Z5261,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1594,Z6719,Z1594,Z1594⟩,⟨Z2634,Z7407,Z2634,Z2634⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5341 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1738 u50 50),Z6755,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 Z2703 114),Z7449,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3877,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1141,Z5539,Z1141,Z1141⟩,⟨Z1959,Z6910,Z1959,Z1959⟩,⟨Z2892,(R Z7676 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R Z515 u15 15),(R Z4801 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1311,(R (R Z5646 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2244,Z7098,Z2244,Z2244⟩,Z3211⟩,⟨⟨Z675,(R (R Z5115 u32 32) u96 96),Z675,Z675⟩,⟨Z1473,Z5843,Z1473,Z1473⟩,⟨(R (R Z2400 u78 78) u106 106),Z7293,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z5393,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,Z6782,Z1814,Z1814⟩,⟨(R u53 Z2732 53),(R Z7506 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4140 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1176,(R (R Z5587 u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z2026 u104 104),Z6964,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2929 57),Z7759,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1340 u122 122),Z5682,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2290 u106 106),(R Z7131 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5168,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1506,Z6156,Z1506,Z1506⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7332,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z5439 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),Z6822,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z7582 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R (R Z5605 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2121 121),Z7038,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z599,(R (R Z4859 u78 78) u106 106),Z599,Z599⟩,⟨(R Z1391 u123 123),Z5736,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u111 Z2334 111),Z7188,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3359⟩,⟨⟨(R u65 Z845 65),(R (R Z5235 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6500,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2481 111),Z7365,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3835,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1107,(R (R Z5509 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R Z6863 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),(R Z7646 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4466 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z5623 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z7063,Z2189,Z2189⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z657,Z5058,Z657,Z657⟩,⟨Z1430,(R Z5782 u106 106),Z1430,Z1430⟩,⟨Z2361,Z7231,Z2361,Z2361⟩,Z3420⟩,⟨⟨(R u114 Z908 114),Z5282,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u79 Z1598 79),Z6726,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2649,Z7419,Z2649,Z2649⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z5294,Z935,Z935⟩,⟨(R u65 Z1692 65),Z6735,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2665 u113 113) u123 123),(R Z7428 u104 104),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1116,(R (R Z5514 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1919,Z6874,Z1919,Z1919⟩,⟨Z2857,(R Z7654 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z459,(R Z4584 u106 106),Z459,Z459⟩,⟨(R u121 Z1274 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2215 u47 47),Z7072,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z662,(R (R Z5075 u32 32) u96 96),Z662,Z662⟩,⟨(R Z1443 u96 96),Z5795,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2366,Z7238,Z2366,Z2366⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R (R Z5347 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,Z6764,Z1770,Z1770⟩,⟨Z2710,Z7461,Z2710,Z2710⟩⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1155,(R Z5550 u106 106),Z1155,Z1155⟩,⟨(R (R Z1976 u104 104) u118 118),Z6923,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z2911 u104 104) u118 118) u128 128),Z7700,(R (R (R Z2911 u104 104) u118 118) u128 128),(R (R (R Z2911 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z529,(R (R (R Z4813 u32 32) u78 78) u96 96),Z529,Z529⟩,⟨Z1319,(R (R Z5651 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2254,Z7109,Z2254,Z2254⟩,(R u111 Z3257 111)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5120 u32 32) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1479,Z5865,Z1479,Z1479⟩,⟨(R u111 Z2433 111),Z7298,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z5414,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),Z6789,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7535,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4284,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R (R Z5593 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2038,(R Z6976 u104 104),Z2038,Z2038⟩,⟨(R u57 Z2947 57),(R Z7833 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4838 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,Z5691,Z1349,Z1349⟩,⟨Z2295,Z7141,Z2295,Z2295⟩,Z3323⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5205,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1517,Z6280,Z1517,Z1517⟩,⟨Z2465,Z7338,Z2465,Z2465⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,Z5447,Z1076,Z1076⟩,⟨(R Z1865 u104 104),Z6830,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2817 53),Z7600,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4442 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2131 u106 106),(R Z7047 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3052⟩,⟨⟨Z609,(R Z4873 u78 78),Z609,Z609⟩,⟨Z1398,Z5751,Z1398,Z1398⟩,⟨Z2350,Z7195,Z2350,Z2350⟩,Z3380⟩,⟨⟨Z869,(R (R Z5240 u32 32) u96 96),Z869,Z869⟩,⟨Z1571,Z6581,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7384 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z5311,Z958,Z958⟩,⟨(R u65 Z1703 65),Z6739,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u50 50),Z7435,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z248,Z3864,Z248,Z248⟩,⟨(R Z1126 u118 118),(R (R Z5519 u32 32) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1945,Z6892,Z1945,Z1945⟩,⟨Z2871,(R Z7661 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z487 u78 78),Z4665,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5634 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z7078,Z2224,Z2224⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z666,Z5094,Z666,Z666⟩,⟨Z1447,Z5809,Z1447,Z1447⟩,⟨Z2377,Z7248,Z2377,Z2377⟩,Z3455⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5351 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,Z6769,Z1788,Z1788⟩,⟨(R u53 Z2723 53),Z7469,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3889,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1161,Z5565,Z1161,Z1161⟩,⟨(R Z1998 u47 47),Z6934,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),Z7723,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4823 u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1326,(R Z5663 u106 106),Z1326,Z1326⟩,⟨Z2268,Z7114,Z2268,Z2268⟩,(R u64 Z3267 64)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z5125 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1495,Z6009,Z1495,Z1495⟩,⟨(R u111 Z2438 111),Z7303,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R Z5431 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z6811,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u118 118),Z7568,(R (R u117 (R Z2752 u113 113) 117) u118 118),(R (R u117 (R Z2752 u113 113) 117) u118 118)⟩⟩,⟨⟨(R u4 Z347 4),Z4344,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z5597 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,Z6997,Z2055,Z2055⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z581 68),(R Z4844 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,Z5717,Z1358,Z1358⟩,⟨Z2320,(R Z7159 u104 104),Z2320,Z2320⟩,Z3339⟩,⟨⟨(R Z784 u32 32),Z5215,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1531,Z6416,Z1531,Z1531⟩,⟨Z2469,(R Z7347 u104 104),Z2469,Z2469⟩,Z3569⟩⟩,⟨⟨⟨Z175,Z3808,Z175,Z175⟩,⟨Z1097,(R Z5472 u106 106),Z1097,Z1097⟩,⟨(R u53 Z1885 53),(R Z6842 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),Z7633,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4453 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2152,Z7054,Z2152,Z2152⟩,(R u64 Z3071 64)⟩,⟨⟨(R u79 Z640 79),(R Z4887 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1417 u32 32),(R Z5761 u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2354,(R Z7209 u104 104),Z2354,Z2354⟩,Z3386⟩,⟨⟨(R Z888 u50 50),(R (R Z5245 u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u79 Z1591 79),Z6714,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7399,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z5338,Z967,Z967⟩,⟨Z1734,Z6743,Z1734,Z1734⟩,⟨Z2698,Z7444,Z2698,Z2698⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨Z1134,Z5531,Z1134,Z1134⟩,⟨Z1950,Z6902,Z1950,Z1950⟩,⟨Z2878,Z7668,Z2878,Z2878⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1302,(R (R Z5643 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2239 u123 123),Z7091,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R (R Z3205 u118 118) u122 122) u128 128)⟩,⟨⟨Z670,Z5111,Z670,Z670⟩,⟨Z1470,Z5821,Z1470,Z1470⟩,⟨(R (R Z2397 u78 78) u106 106),Z7261,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z5372,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,Z6775,Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z7479,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z317,(R Z4024 u78 78),Z317,Z317⟩,⟨Z1167,Z5582,Z1167,Z1167⟩,⟨(R u111 Z2018 111),Z6954,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2926 57),Z7737,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1337 u122 122),(R Z5670 u106 106),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2285,Z7123,Z2285,Z2285⟩,(R u64 Z3275 64)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5147,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1499,Z6121,Z1499,Z1499⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7323,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z5435 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z6818,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z7573,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4396,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1209,(R (R Z5601 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R Z7022 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z589 68),(R Z4855 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1372,Z5731,Z1372,Z1372⟩,⟨(R u111 Z2325 111),Z7179,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3353⟩,⟨⟨(R u1 Z814 1),(R (R Z5222 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6460,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u64 Z2473 64),Z7357,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3829,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1102,Z5492,Z1102,Z1102⟩,⟨(R u117 Z1903 117),(R Z6850 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2835 117),Z7643,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4460 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5620 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2160,Z7058,Z2160,Z2160⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z654,(R Z4899 u78 78),Z654,Z654⟩,⟨Z1423,(R Z5770 u106 106),Z1423,Z1423⟩,⟨Z2358,Z7223,Z2358,Z2358⟩,Z3415⟩,⟨⟨(R u114 Z899 114),Z5266,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u79 Z1595 79),Z6722,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2635,Z7411,Z2635,Z2635⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u114 Z1744 114),Z6757,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2704 114),Z7454,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨Z1143,Z5540,Z1143,Z1143⟩,⟨Z1968,Z6913,Z1968,Z1968⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),Z7683,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z517,(R Z4802 u78 78),Z517,Z517⟩,⟨Z1313,(R (R Z5647 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2245,(R Z7101 u104 104),Z2245,Z2245⟩,(R u64 Z3216 64)⟩,⟨⟨Z676,(R (R Z5116 u32 32) u96 96),Z676,Z676⟩,⟨Z1474,Z5845,Z1474,Z1474⟩,⟨(R u111 Z2428 111),Z7294,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z5394,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z6783,Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z7508,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z330,(R (R Z4204 u32 32) u96 96),Z330,Z330⟩,⟨Z1177,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨Z2032,Z6966,Z2032,Z2032⟩,⟨(R u121 Z2940 121),Z7778,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1341,Z5683,Z1341,Z1341⟩,⟨(R Z2291 u106 106),Z7132,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R u79 Z752 79),Z5169,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1507,Z6200,Z1507,Z1507⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7333,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z5440 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z6823 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),Z7584,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,(R (R Z5606 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u121 Z2123 121),Z7040,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57)⟩,⟨⟨Z605,(R (R Z4860 u78 78) u106 106),Z605,Z605⟩,⟨(R Z1392 u123 123),Z5737,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u111 Z2336 111),Z7190,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R (R Z5236 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z6513,Z1553,Z1553⟩,⟨(R u111 Z2484 111),Z7366,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3837,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,(R (R Z5510 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z6864,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2845 117),Z7647,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4467 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z7064,Z2198,Z2198⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z658,(R (R Z5060 u32 32) u96 96),Z658,Z658⟩,⟨Z1435,(R Z5785 u106 106),Z1435,Z1435⟩,⟨Z2362,(R Z7232 u104 104),Z2362,Z2362⟩,Z3422⟩,⟨⟨Z911,Z5284,Z911,Z911⟩,⟨(R u79 Z1599 79),Z6727,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2658,Z7423,Z2658,Z2658⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32170 ok32170)
